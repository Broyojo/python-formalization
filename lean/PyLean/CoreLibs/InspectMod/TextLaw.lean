import PyLean.CoreLibs.InspectMod.SigRows
import PyLean.CoreLibs.InspectMod.ParamRows
import PyLean.CoreLibs.InspectMod.CallLaws

/-! Lib/inspect.py, CPython 3.15.2: the text of a signature after `def f` is the header of a function with that signature. -/

namespace PyLean.CoreLibs.InspectMod

open PyLean PyLean.CoreLibs.Cli

/-- What stands between two commas of a header: `/`, `*`, or a parameter with 0, 1 or 2 stars, a name, and the texts of the annotation and the default. -/
inductive Piece where
  | slash | star | par (stars : Nat) (name : PStr) (ann dflt : Option PStr)
  deriving DecidableEq, Repr
def Piece.text : Piece → PStr
  | .slash => cs "/"
  | .star => cs "*"
  | .par n name ann d => List.replicate n 42 ++ (name ++ (match ann with | none => [] | some a => cs ": " ++ a) ++ match d with | none => [] | some d => (if ann.isSome then cs " = " else cs "=") ++ d)
/-- Grammar/python.gram:338-350, behind `*`: parameters with or without a default, and `**name` without one as the last. -/
def readKw (acc : List (Param PStr)) : List Piece → Option (List (Param PStr))
  | [] => some acc
  | .par 0 n a d :: l => readKw (acc ++ [{ name := n, kind := .kwOnly, ann := a, dflt := d }]) l
  | [.par 2 n a none] => some (acc ++ [{ name := n, kind := .varKw, ann := a }])
  | _ => none
/-- Grammar/python.gram:318-346: `slash` says that a `/` may still come, which makes all before it positional-only and needs one of them; `had` that a default came, so that each positional parameter needs one; a bare `*` needs a plain parameter behind it. -/
def readPos (slash had : Bool) (acc : List (Param PStr)) : List Piece → Option (List (Param PStr))
  | [] => some acc
  | .slash :: l => if slash = true ∧ acc ≠ [] then readPos false had (acc.map fun p => { p with kind := .posOnly }) l else none
  | .par 0 n a d :: l => if had = true ∧ d = none then none else readPos slash (had || d.isSome) (acc ++ [{ name := n, kind := .posKw, ann := a, dflt := d }]) l
  | .par 1 n a none :: l => readKw (acc ++ [{ name := n, kind := .varPos, ann := a }]) l
  | .star :: .par 0 n a d :: l => readKw acc (.par 0 n a d :: l)
  | [.par 2 n a none] => readKw acc [.par 2 n a none]
  | _ => none
/-- The parameters of the header: each name is a NAME (Grammar/python.gram:377), and none comes twice, else it is a SyntaxError. -/
def readHeader (isName : PStr → Bool) (l : List Piece) : Option (List (Param PStr)) := match readPos true false [] l with
  | none => none
  | some ps => if (ps.all fun p => isName p.name) = true ∧ (ps.map (·.name)).Nodup then some ps else none
/-- The value of an expression, if there is one there. -/
def evalO {U : Type} (ev : PStr → Option U) : Option PStr → Option (Option U)
  | none => some none
  | some t => (ev t).map some
def evalParam {U : Type} (ev : PStr → Option U) (p : Param PStr) : Option (Param U) :=
  (evalO ev p.ann).bind fun a => (evalO ev p.dflt).map fun d => { name := p.name, kind := p.kind, ann := a, dflt := d }
def evalAll {U : Type} (ev : PStr → Option U) : List (Param PStr) → Option (List (Param U))
  | [] => some []
  | p :: ps => (evalParam ev p).bind fun q => (evalAll ev ps).map (q :: ·)

section
variable {ω U : Type} (W : World ω U)

/-- The rule of the constructor for defaults, :3030-3041: behind a positional parameter with a default each positional one has one. -/
def Dflts (ps : List (Param U)) : Prop := ps.Pairwise fun p q => p.dflt.isSome = true → q.kind = .posOnly ∨ q.kind = .posKw → p.kind = .posOnly ∨ p.kind = .posKw → q.dflt.isSome = true
/-- `str(s)`, for a signature that the constructor lets pass with names that are NAMEs, where the texts of the annotations and defaults do not change the state and are expressions that evaluate to the same value: the text is a header of `def` as the grammar has it, in which the pieces are read as
the parameters of `s`, with their kinds, annotations and defaults, and a return annotation, if there is one, that gives that of `s`. The identity of the Parameter objects is not in the text. -/
def TextLaw : Prop := ∀ (ω U : Type) (W : World ω U) (annT dfltT : U → PStr) (ev : PStr → Option U) (isName : PStr → Bool) (s : Sig U),
  (∀ a st, W.fmtAnn true a st = (.ok (annT a), st)) → (∀ d st, W.repr d st = (.ok (dfltT d), st)) →
  (∀ p ∈ s.params, isName p.name = true ∧ (∀ a, p.ann = some a → ev (annT a) = some a) ∧ ∀ d, p.dflt = some d → ev (dfltT d) = some d) → (∀ a, s.ret = some a → ev (annT a) = some a) →
  Valid s.params → Dflts s.params → ∀ st, ∃ (l : List Piece) (r : Option PStr),
    sStr W s st = (.ok (cs "(" ++ join (cs ", ") (l.map Piece.text) ++ cs ")" ++ match r with | none => [] | some t => cs " -> " ++ t), st) ∧
    (readHeader isName l).bind (evalAll ev) = some (s.params.map fun p => { p with id := 0 }) ∧ evalO ev r = some s.ret

variable (annT dfltT : U → PStr)
def Kind.stars : Kind → Nat | .varPos => 1 | .varKw => 2 | _ => 0
def txt (p : Param U) : Param PStr := { name := p.name, kind := p.kind, ann := p.ann.map annT, dflt := p.dflt.map dfltT }
def piece (p : Param U) : Piece := .par p.kind.stars p.name (p.ann.map annT) (p.dflt.map dfltT)
def sepsP (pre : List (Param U)) (p : Param U) : List Piece :=
  (if pre.getLast?.map (·.kind) = some .posOnly ∧ p.kind ≠ .posOnly then [.slash] else []) ++ if p.kind = .kwOnly ∧ ¬ ∃ q ∈ pre, q.kind = .kwOnly ∨ q.kind = .varPos then [.star] else []
def pieces (pre : List (Param U)) : List (Param U) → List Piece
  | [] => if pre.getLast?.map (·.kind) = some .posOnly then [.slash] else []
  | p :: l => sepsP pre p ++ piece annT dfltT p :: pieces (pre ++ [p]) l
theorem layout_pieces : ∀ (ps pre : List (Param U)), layout pre (ps.zip (ps.map fun p => (piece annT dfltT p).text)) = (pieces annT dfltT pre ps).map Piece.text
  | [], pre => by unfold pieces; simp only [List.zip_nil_left, layout]; split <;> rfl
  | p :: ps, pre => by
    simp only [List.map_cons, List.zip_cons_cons, layout, pieces, layout_pieces ps, List.map_append]
    congr 1; unfold seps sepsP; rw [List.map_append]; congr 1 <;> split <;> rfl
/-- Behind `*args` or a keyword-only parameter. -/
theorem readKw_pieces : ∀ (ps pre : List (Param U)) (acc : List (Param PStr)), (∃ q ∈ pre, q.kind = .kwOnly ∨ q.kind = .varPos) → pre.getLast?.map (·.kind) ≠ some .posOnly → Valid ps → (∀ p ∈ ps, p.kind = .kwOnly ∨ p.kind = .varKw) →
    readKw acc (pieces annT dfltT pre ps) = some (acc ++ ps.map (txt annT dfltT))
  | [], pre, acc, _, h2, _, _ => by unfold pieces; rw [if_neg h2]; simp [readKw]
  | p :: ps, pre, acc, h1, h2, hv, hk => by
    have hs : sepsP pre p = [] := by unfold sepsP; rw [if_neg (fun h => h2 h.1), if_neg (fun h => h.2 h1)]; rfl
    unfold pieces; rw [hs, List.nil_append]
    rcases hk p (by simp) with h | h
    · unfold piece; simp only [h, Kind.stars, readKw]
      rw [readKw_pieces ps (pre ++ [p]) _ ⟨p, by simp, .inl h⟩ (by simp [h]) (valid_tail hv) (fun q hq => hk q (by simp [hq]))]
      simp [txt, h]
    · have : ps = [] := by
        cases ps with
        | nil => rfl
        | cons q ps =>
          have h3 := (List.pairwise_cons.1 hv.sorted).1 q (by simp)
          rcases hk q (by simp) with h4 | h4
          · rw [h, h4] at h3; exact absurd h3.1 (by decide)
          · exact absurd h (h3.2 (h.trans h4.symm)).2
      subst this
      have hd := hv.plain p (by simp) (.inr h)
      unfold piece pieces; rw [if_neg (by simp [h])]
      simp [h, Kind.stars, hd, readKw, txt]
/-- Behind the `/`, or without one. -/
theorem readPos_pieces : ∀ (ps pre : List (Param U)) (slash had : Bool) (acc : List (Param PStr)), (¬ ∃ q ∈ pre, q.kind = .kwOnly ∨ q.kind = .varPos) → pre.getLast?.map (·.kind) ≠ some .posOnly → Valid ps → Dflts ps → (had = true → ∀ p ∈ ps, p.kind = .posKw → p.dflt.isSome = true) → (∀ p ∈ ps, p.kind ≠ .posOnly) →
    readPos slash had acc (pieces annT dfltT pre ps) = some (acc ++ ps.map (txt annT dfltT))
  | [], pre, slash, had, acc, _, h2, _, _, _, _ => by unfold pieces; rw [if_neg h2]; simp [readPos]
  | p :: ps, pre, slash, had, acc, h1, h2, hv, hd, hh, hk => by
    have hle := (List.pairwise_cons.1 hv.sorted).1
    have hd' := List.pairwise_cons.1 hd
    unfold pieces sepsP; rw [if_neg (fun h => h2 h.1), List.nil_append]
    cases h : p.kind with
    | posOnly => exact absurd h (hk p (by simp))
    | posKw =>
      rw [if_neg (by simp), List.nil_append]; unfold piece; simp only [h, Kind.stars, readPos]
      have : ¬ (had = true ∧ p.dflt.map dfltT = none) := fun ⟨h3, h4⟩ => by
        have := hh h3 p (by simp) h; rw [Option.map_eq_none_iff] at h4; rw [h4] at this; cases this
      rw [if_neg this, readPos_pieces ps (pre ++ [p]) slash _ _ (by simpa [h, or_imp, forall_and] using h1) (by simp [h]) (valid_tail hv) hd'.2 ?_ (fun q hq => hk q (by simp [hq]))]
      · simp [txt, h]
      · intro h3 q hq h4
        rw [Bool.or_eq_true, Option.isSome_map] at h3
        rcases h3 with h3 | h3
        · exact hh h3 q (by simp [hq]) h4
        · exact hd'.1 q hq h3 (.inr h4) (.inr h)
    | varPos =>
      rw [if_neg (by simp), List.nil_append]; unfold piece; simp only [h, Kind.stars, hv.plain p (by simp) (.inl h), Option.map_none, readPos]
      rw [readKw_pieces annT dfltT ps (pre ++ [p]) _ ⟨p, by simp, .inr h⟩ (by simp [h]) (valid_tail hv) (fun q hq => ?_)]
      · simp [txt, h, hv.plain p (by simp) (.inl h)]
      · have := hle q hq; rw [h] at this; cases h5 : q.kind <;> rw [h5] at this <;> first | (exact absurd this.1 (by decide)) | (exact absurd rfl (this.2 rfl).1) | simp
    | kwOnly =>
      rw [if_pos (by simpa using h1), List.cons_append, List.nil_append]; unfold piece; simp only [h, Kind.stars, readPos, readKw]
      rw [readKw_pieces annT dfltT ps (pre ++ [p]) _ ⟨p, by simp, .inl h⟩ (by simp [h]) (valid_tail hv) (fun q hq => ?_)]
      · simp [txt, h]
      · have := (hle q hq).1; rw [h] at this; cases h5 : q.kind <;> rw [h5] at this <;> first | (exact absurd this (by decide)) | simp
    | varKw =>
      have : ps = [] := by
        cases ps with
        | nil => rfl
        | cons q ps => have h3 := hle q (by simp); rw [h] at h3; cases h5 : q.kind <;> rw [h5] at h3 <;> first | (exact absurd h3.1 (by decide)) | (exact absurd rfl (h3.2 rfl).2)
      subst this
      rw [if_neg (by simp), List.nil_append]; unfold piece pieces; rw [if_neg (by simp [h])]
      simp [h, Kind.stars, hv.plain p (by simp) (.inr h), readPos, readKw, txt]
/-- While all parameters are positional-only, they are read as if they were not, up to the `/`. -/
theorem readPos_front : ∀ (ps pre : List (Param U)) (had : Bool), (∀ q ∈ pre, q.kind = .posOnly) → Valid ps → Dflts ps → (had = true → ∀ p ∈ ps, p.kind = .posOnly ∨ p.kind = .posKw → p.dflt.isSome = true) →
    readPos true had (pre.map fun p => { txt annT dfltT p with kind := .posKw }) (pieces annT dfltT pre ps) = some (pre.map (txt annT dfltT) ++ ps.map (txt annT dfltT)) := by
  have back : ∀ pre : List (Param U), (∀ q ∈ pre, q.kind = .posOnly) → ((pre.map fun p => { txt annT dfltT p with kind := .posKw }).map fun p => { p with kind := .posOnly }) = pre.map (txt annT dfltT) := fun pre h => by
    rw [List.map_map]; exact List.map_congr_left fun p hp => by simp [txt, h p hp]
  have lastP : ∀ pre : List (Param U), (∀ q ∈ pre, q.kind = .posOnly) → pre ≠ [] → pre.getLast?.map (·.kind) = some .posOnly := fun pre h hn => by
    rw [List.getLast?_eq_some_getLast hn]; simp [h _ (List.getLast_mem hn)]
  intro ps
  induction ps with
  | nil =>
    intro pre had h1 _ _ _
    unfold pieces
    by_cases hn : pre = []
    · subst hn; simp [readPos]
    · rw [if_pos (lastP pre h1 hn)]; rw [readPos, if_pos ⟨rfl, by simpa using hn⟩, back pre h1]; simp [readPos]
  | cons p ps ih =>
    intro pre had h1 hv hd hh
    have hd' := List.pairwise_cons.1 hd
    by_cases h : p.kind = .posOnly
    · have hs : sepsP pre p = [] := by unfold sepsP; simp [h]
      unfold pieces; rw [hs, List.nil_append]; unfold piece; simp only [h, Kind.stars, readPos]
      have : ¬ (had = true ∧ p.dflt.map dfltT = none) := fun ⟨h3, h4⟩ => by
        have := hh h3 p (by simp) (.inl h); rw [Option.map_eq_none_iff] at h4; rw [h4] at this; cases this
      rw [if_neg this]
      have := ih (pre ++ [p]) (had || (p.dflt.map dfltT).isSome) (by simpa [or_imp, forall_and, h] using h1) (valid_tail hv) hd'.2 (fun h3 q hq h4 => by
        rw [Bool.or_eq_true, Option.isSome_map] at h3
        rcases h3 with h3 | h3
        · exact hh h3 q (by simp [hq]) h4
        · exact hd'.1 q hq h3 h4 (.inl h))
      simpa [txt] using this
    · have hk := posOnly_first hv h
      have hall : ∀ q ∈ p :: ps, q.kind ≠ .posOnly := fun q hq => by rcases List.mem_cons.1 hq with rfl | hq <;> first | exact h | exact hk q hq
      have hh' : had = true → ∀ q ∈ p :: ps, q.kind = .posKw → q.dflt.isSome = true := fun h3 q hq h4 => hh h3 q hq (.inr h4)
      by_cases hn : pre = []
      · subst hn; exact readPos_pieces annT dfltT (p :: ps) [] true had [] (by simp) (by simp) hv hd hh' hall
      · have e : pieces annT dfltT pre (p :: ps) = .slash :: pieces annT dfltT [] (p :: ps) := by
          have n1 : ¬ ∃ q ∈ pre, q.kind = .kwOnly ∨ q.kind = .varPos := fun ⟨q, hq, h3⟩ => by rw [h1 q hq] at h3; simp at h3
          have gen : ∀ (l a b : List (Param U)), a.getLast?.map (·.kind) = b.getLast?.map (·.kind) → ((∃ q ∈ a, q.kind = .kwOnly ∨ q.kind = .varPos) ↔ ∃ q ∈ b, q.kind = .kwOnly ∨ q.kind = .varPos) → pieces annT dfltT a l = pieces annT dfltT b l := by
            intro l; induction l with
            | nil => intro a b h3 _; unfold pieces; rw [h3]
            | cons q l ih => intro a b h3 h4; unfold pieces sepsP; rw [h3, ih (a ++ [q]) (b ++ [q]) (by simp) (by simp only [List.mem_append, or_and_right, exists_or, h4])]; simp only [h4]
          conv => lhs; unfold pieces sepsP
          conv => rhs; unfold pieces sepsP
          rw [if_pos ⟨lastP pre h1 hn, h⟩, gen ps (pre ++ [p]) ([] ++ [p]) (by simp) (by simp only [List.mem_append, or_and_right, exists_or, n1]; simp)]
          simp [n1]
        rw [e]; rw [readPos, if_pos ⟨rfl, by simpa using hn⟩, back pre h1]
        exact readPos_pieces annT dfltT (p :: ps) [] false had _ (by simp) (by simp) hv hd hh' hall
theorem format_text {β : Type} (hA : ∀ a st, W.fmtAnn true a st = (.ok (annT a), st)) (hD : ∀ d st, W.repr d st = (.ok (dfltT d), st)) (p : Param U) (s : ω) (R : Out (Exc U) ω β) (k : PStr → ω → Prop) : FormatIs W (p.slots, true) s R k ↔ k (piece annT dfltT p).text s := by
  have e1 : cs "*" = [42] := by decide
  have e2 : cs "**" = [42, 42] := by decide
  unfold FormatIs piece Param.slots; simp only [SlotIs, Piece.text]
  cases p.ann <;> cases p.dflt <;> cases p.kind <;> simp [Then, hA, hD, Kind.stars, e1, e2, List.replicate]
theorem texts_text {β : Type} (hA : ∀ a st, W.fmtAnn true a st = (.ok (annT a), st)) (hD : ∀ d st, W.repr d st = (.ok (dfltT d), st)) (R : Out (Exc U) ω β) : ∀ (ps : List (Param U)) (k : List PStr → ω → Prop) (s : ω), TextsIs W true R ps k s ↔ k (ps.map fun p => (piece annT dfltT p).text) s
  | [], _, _ => Iff.rfl
  | p :: ps, k, s => by unfold TextsIs; rw [format_text W annT dfltT hA hD, texts_text hA hD R ps]; rfl
theorem evalAll_txt (ev : PStr → Option U) : ∀ ps : List (Param U), (∀ p ∈ ps, (∀ a, p.ann = some a → ev (annT a) = some a) ∧ ∀ d, p.dflt = some d → ev (dfltT d) = some d) → evalAll ev (ps.map (txt annT dfltT)) = some (ps.map fun p => { p with id := 0 })
  | [], _ => rfl
  | p :: ps, h => by
    have ho : ∀ (T : U → PStr) (o : Option U), (∀ a, o = some a → ev (T a) = some a) → evalO ev (o.map T) = some o := fun T o h => by cases o with
      | none => rfl
      | some a => simp [evalO, h a rfl]
    rw [List.map_cons, evalAll, evalAll_txt ev ps (fun q hq => h q (by simp [hq])), evalParam]
    simp only [txt, ho _ _ (h p (by simp)).1, ho _ _ (h p (by simp)).2]; rfl
theorem textLaw_proven : TextLaw := by
  intro ω U W annT dfltT ev isName s hA hD hp hr hv hd st
  refine ⟨pieces annT dfltT [] s.params, s.ret.map annT, ?_, ?_, ?_⟩
  · refine Eq.symm ((sStrE W s st _).1 ?_)
    unfold SFormatIs; dsimp only
    rw [texts_text W annT dfltT hA hD]
    rw [layout_pieces, if_neg (by simp)]
    cases s.ret with
    | none => simp
    | some a => simp [Then, hA]
  · have h1 := readPos_front annT dfltT s.params [] false (by simp) hv hd (by simp)
    simp only [List.map_nil, List.nil_append] at h1
    unfold readHeader; rw [h1]; dsimp only
    have h2 : (s.params.map (txt annT dfltT)).map (·.name) = s.params.map (·.name) := by rw [List.map_map]; rfl
    rw [if_pos ⟨by simpa [txt] using fun p h => (hp p h).1, h2 ▸ hv.names⟩]
    exact evalAll_txt annT dfltT ev s.params fun p h => (hp p h).2
  · cases h : s.ret with
    | none => rfl
    | some a => simp [evalO, hr a h]
end
end PyLean.CoreLibs.InspectMod
