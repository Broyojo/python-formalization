import PyLean.CoreLibs.AnnotLib.Conv
import PyLean.CoreLibs.TypingMod.Rows12

/-! What the registry names for Lib/annotationlib.py, first part: templates as trees, and the conversion of values to trees. -/

namespace PyLean.CoreLibs.AnnotLib

open PyLean.CoreLibs.Cli (PStr cs)
open PyLean.CoreLibs.InspectMod (OnlyP notOnlyP)
open PyLean.CoreLibs.TypingMod (Each forall2_map iteE viaE)

variable (E : Env)

/-! ### Loops -/

/-- `f` for the items of `l` from left to right, each with the state that the one before left, gives the values `bs` and the state `s'`. -/
inductive Run {σ α β : Type} (f : α → M σ β) : List α → σ → List β → σ → Prop
  | nil (s) : Run f [] s [] s
  | cons {a l s b s1 bs s2} (h : f a s = (.ok b, s1)) (t : Run f l s1 bs s2) : Run f (a :: l) s (b :: bs) s2
/-- If `f` gives a value for each item of `l`, `k` holds of the values and the last state; and the first exception is the outcome, with the state at that point. -/
def Loop {σ α β γ : Type} (f : α → M σ β) (l : List α) (s : σ) (r : R γ × σ) (k : List β → σ → Prop) : Prop :=
  (∀ bs s', Run f l s bs s' → k bs s') ∧ ∀ u a w bs s1 e s2, l = u ++ a :: w → Run f u s bs s1 → f a s1 = (.error e, s2) → r = (.error e, s2)
theorem run_seq {σ α β : Type} (f : α → M σ β) : ∀ l s bs s', Run f l s bs s' ↔ seqM f l s = (.ok bs, s')
  | [], s, bs, s' => ⟨fun h => by cases h; rfl, fun h => by cases h; exact .nil _⟩
  | a :: l, s, bs, s' => by
    unfold seqM
    constructor
    · intro h; cases h with | cons h t => rw [bind_ok h, bind_ok ((run_seq f l _ _ _).1 t)]; rfl
    · intro h; rcases h1 : f a s with ⟨e | x, s1⟩
      · rw [bind_err h1] at h; cases h
      · rw [bind_ok h1] at h; rcases h2 : seqM f l s1 with ⟨e | x, s2⟩
        · rw [bind_err h2] at h; cases h
        · rw [bind_ok h2] at h; cases h; exact .cons h1 ((run_seq f l _ _ _).2 h2)
theorem seq_err {σ α β : Type} (f : α → M σ β) : ∀ l s e s2, seqM f l s = (.error e, s2) ↔ ∃ u a w bs s1, l = u ++ a :: w ∧ Run f u s bs s1 ∧ f a s1 = (.error e, s2)
  | [], s, e, s2 => ⟨fun h => (by cases h), fun ⟨u, a, w, _, _, h, _⟩ => by cases u <;> cases h⟩
  | a :: l, s, e, s2 => by
    unfold seqM
    rcases h1 : f a s with ⟨e1 | x, s1⟩
    · rw [bind_err h1]; constructor
      · intro h; cases h; exact ⟨[], a, l, [], s, rfl, .nil _, h1⟩
      · rintro ⟨u, a', w, bs, s3, h, hr, h2⟩
        cases hr with
        | nil => cases h; rw [h1] at h2; cases h2; rfl
        | cons h3 t => cases h; rw [h1] at h3; cases h3
    · rw [bind_ok h1]; constructor
      · intro h; rcases h2 : seqM f l s1 with ⟨e2 | y, s4⟩
        · rw [bind_err h2] at h; cases h
          obtain ⟨u, a', w, bs, s3, h, hr, h4⟩ := (seq_err f l _ _ _).1 h2
          exact ⟨a :: u, a', w, x :: bs, s3, by rw [h]; rfl, .cons h1 hr, h4⟩
        · rw [bind_ok h2] at h; cases h
      · rintro ⟨u, a', w, bs, s3, h, hr, h2⟩
        cases hr with
        | nil => cases h; rw [h1] at h2; cases h2
        | cons h3 t =>
          cases h; rw [h1] at h3; cases h3
          exact bind_err (f := fun r => pure (x :: r)) ((seq_err f _ _ e s2).2 ⟨_, a', w, _, s3, rfl, t, h2⟩)
theorem loop_iff {σ α β γ : Type} (f : α → M σ β) (g : List β → M σ γ) (l : List α) (s : σ) (r : R γ × σ) : Loop f l s r (fun bs s' => r = g bs s') ↔ r = (seqM f l >>= g) s := by
  unfold Loop; rcases h : seqM f l s with ⟨e | bs, s'⟩
  · rw [bind_err h]; obtain ⟨u, a, w, bs, s1, h1, h2, h3⟩ := (seq_err f l s e s').1 h
    refine ⟨fun k => k.2 u a w bs s1 e s' h1 h2 h3, fun k => ⟨fun bs s3 h4 => ?_, fun u' a' w' bs' s1' e' s2' h1' h2' h3' => ?_⟩⟩
    · rw [(run_seq f l _ _ _).1 h4] at h; cases h
    · have := (seq_err f l s e' s2').2 ⟨u', a', w', bs', s1', h1', h2', h3'⟩; rw [h] at this; cases this; exact k
  · rw [bind_ok h]; refine ⟨fun k => k.1 bs s' ((run_seq f l _ _ _).2 h), fun k => ⟨fun bs' s3 h4 => ?_, fun u' a' w' bs' s1' e' s2' h1' h2' h3' => ?_⟩⟩
    · rw [(run_seq f l _ _ _).1 h4] at h; cases h; exact k
    · have := (seq_err f l s e' s2').2 ⟨u', a', w', bs', s1', h1', h2', h3'⟩; rw [h] at this; cases this
theorem loop_congr {σ α β γ : Type} {f : α → M σ β} {l : List α} {s : σ} {r : R γ × σ} {k k' : List β → σ → Prop} (h : ∀ a s, k a s ↔ k' a s) : Loop f l s r k ↔ Loop f l s r k' := and_congr_left fun _ => forall_congr' fun a => forall_congr' fun s => imp_congr_right fun _ => h a s

/-! ### Templates -/

/-- The item of the tree for one part, in the form that is no literal: a text is a constant, and an interpolation the call `Interpolation(value, expression, conversion, format_spec)`. -/
def CtorPart (p : V) (a : A) : Prop := (∀ v e c sp, p = .itp v e c sp → ∃ cv, (c = none → cv = .k .none) ∧ (∀ x, c = some x → cv = .k (.str [x])) ∧ a = aCall (aName (cs "Interpolation")) [aConst v, aStr e, aConst cv, aStr sp] []) ∧ ((∀ v e c sp, p ≠ .itp v e c sp) → a = aConst p)
/-- `Template(part, ...)` with all parts in their order. -/
def CtorIs (l : List V) (r : A) : Prop := ∃ m, Each CtorPart l m ∧ r = aCall (aName (cs "Template")) m []
theorem ctorPartE (p : V) (a : A) : CtorPart p a ↔ a = (match p with | .itp v e c sp => aCall (aName (cs "Interpolation")) [aConst v, aStr e, aConst (convV c), aStr sp] [] | part => aConst part) := by
  unfold CtorPart; cases p with
  | itp v e c sp =>
    constructor
    · intro h; obtain ⟨cv, h1, h2, rfl⟩ := h.1 _ _ _ _ rfl; cases c with
      | none => rw [h1 rfl]; rfl
      | some x => rw [h2 x rfl]; rfl
    · rintro rfl; exact ⟨fun v' e' c' sp' h => by cases h; exact ⟨convV c, fun h => by rw [h]; rfl, fun x h => by rw [h]; rfl, rfl⟩, fun h => absurd rfl (h _ _ _ _)⟩
  | _ => simp
theorem ctorE : OnlyP CtorIs tmplCtor := fun l r => by
  unfold CtorIs tmplCtor
  constructor
  · rintro ⟨m, h, rfl⟩; exact congrArg (fun m => aCall (aName (cs "Template")) m []) ((forall2_map _ _ ctorPartE l m).1 h)
  · rintro rfl; exact ⟨_, (forall2_map _ _ ctorPartE l _).2 rfl, rfl⟩
/-- The number of interpolations before the item `i`. -/
def before (l : List V) (i : Nat) : Nat := (exprs (l.take i)).length
/-- For enough trees, the literal: a text is a constant; the interpolation number n has the tree number n, its expression as the text `str`, the code of its conversion or -1, and its format as a constant, or None for an empty one. With too few trees an IndexError. -/
def LitIs (i : List V × List A) (r : R A) : Prop := ((exprs i.1).length ≤ i.2.length → ∃ m, r = .ok (.node "TemplateStr" [.seq m]) ∧ m.length = i.1.length ∧
    ∀ n p, i.1[n]? = some p → (∀ (v : V) (e : PStr) (c : Option Nat) (sp : PStr), p = .itp v e c sp → ∃ (t : A) (cv : Int) (f : A), i.2[before i.1 n]? = some t ∧ (c = none → cv = -1) ∧ (∀ x, c = some x → cv = (x : Int)) ∧ (sp = [] → f = .nul) ∧ (sp ≠ [] → f = aStr sp) ∧ m[n]? = some (.node "Interpolation" [t, .lit (.k (.str e)), .int cv, f])) ∧
      ((∀ v e c sp, p ≠ .itp v e c sp) → m[n]? = some (aConst p))) ∧
  (i.2.length < (exprs i.1).length → r = .error ("IndexError", cs "tuple index out of range"))
theorem lit_len : ∀ l ts, (ts.length < (exprs l).length → litLoop l ts = .error ("IndexError", cs "tuple index out of range")) ∧ ((exprs l).length ≤ ts.length → ∃ m, litLoop l ts = .ok m ∧ m.length = l.length ∧
    ∀ n p, l[n]? = some p → (∀ v e c sp, p = .itp v e c sp → ∃ t, ts[before l n]? = some t ∧ m[n]? = some (.node "Interpolation" [t, .lit (.k (.str e)), .int (convI c), if sp ≠ [] then aStr sp else .nul])) ∧ ((∀ v e c sp, p ≠ .itp v e c sp) → m[n]? = some (aConst p)))
  | [], ts => ⟨fun h => absurd h (Nat.not_lt_zero _), fun _ => ⟨[], by unfold litLoop; rfl, rfl, fun n p h => by simp at h⟩⟩
  | p :: l, ts => by
    by_cases hp : ∃ v e c sp, p = .itp v e c sp
    · obtain ⟨v, e, c, sp, rfl⟩ := hp
      cases ts with
      | nil => exact ⟨fun _ => by unfold litLoop; rfl, fun h => by simp [exprs] at h⟩
      | cons t ts =>
        obtain ⟨h1, h2⟩ := lit_len l ts
        refine ⟨fun h => ?_, fun h => ?_⟩
        · unfold litLoop; dsimp only; rw [h1 (by simpa [exprs] using h)]; rfl
        · obtain ⟨m, h3, h4, h5⟩ := h2 (by simpa [exprs] using h)
          refine ⟨_ :: m, by unfold litLoop; dsimp only; rw [h3]; rfl, by simp [h4], fun n p hn => ?_⟩
          cases n with
          | zero => cases hn; exact ⟨fun v' e' c' sp' h => by cases h; exact ⟨t, rfl, rfl⟩, fun h => absurd rfl (h _ _ _ _)⟩
          | succ n => exact ⟨fun v' e' c' sp' h => by obtain ⟨t', h6, h7⟩ := (h5 n p hn).1 _ _ _ _ h; exact ⟨t', by simpa [before, exprs] using h6, h7⟩, fun h => (h5 n p hn).2 h⟩
    · have hp' : ∀ v e c sp, p ≠ .itp v e c sp := fun v e c sp h => hp ⟨v, e, c, sp, h⟩
      have he : ∀ l, exprs (p :: l) = exprs l := fun l => by unfold exprs; rw [List.filterMap_cons]; cases p <;> first | rfl | exact absurd rfl (hp' _ _ _ _)
      have hl : litLoop (p :: l) ts = (do let m ← litLoop l ts; pure (aConst p :: m)) := by
        conv => lhs; unfold litLoop
        cases p <;> first | rfl | exact absurd rfl (hp' _ _ _ _)
      obtain ⟨h1, h2⟩ := lit_len l ts; rw [he, hl]
      refine ⟨fun h => by rw [h1 h]; rfl, fun h => ?_⟩
      obtain ⟨m, h3, h4, h5⟩ := h2 h
      refine ⟨aConst p :: m, by rw [h3]; rfl, by simp [h4], fun n q hn => ?_⟩
      cases n with
      | zero => cases hn; exact ⟨fun v e c sp h => absurd h (hp' _ _ _ _), fun _ => rfl⟩
      | succ n => exact ⟨fun v' e' c' sp' h => by obtain ⟨t', h6, h7⟩ := (h5 n q hn).1 _ _ _ _ h; exact ⟨t', by unfold before at *; rw [List.take_succ_cons, he]; exact h6, h7⟩, fun h => (h5 n q hn).2 h⟩
theorem litE : OnlyP LitIs (fun i => tmplLit i.1 i.2) := by
  rintro ⟨l, ts⟩ r; unfold LitIs tmplLit; dsimp only; obtain ⟨h1, h2⟩ := lit_len l ts
  by_cases h : ts.length < (exprs l).length
  · rw [h1 h]; exact ⟨fun k => k.2 h, fun k => ⟨fun h' => absurd h (by omega), fun _ => k⟩⟩
  · obtain ⟨m, h3, h4, h5⟩ := h2 (by omega); rw [h3]
    constructor
    · intro k; obtain ⟨m', rfl, h6, h7⟩ := k.1 (by omega)
      have : m' = m := by
        apply List.ext_getElem? ; intro n
        by_cases hn : n < l.length
        · obtain ⟨a1, a2⟩ := h5 n _ (List.getElem?_eq_getElem hn); obtain ⟨b1, b2⟩ := h7 n _ (List.getElem?_eq_getElem hn)
          by_cases hp : ∃ v e c sp, l[n] = .itp v e c sp
          · obtain ⟨v, e, c, sp, hp⟩ := hp
            obtain ⟨t, c1, c2⟩ := a1 _ _ _ _ hp; obtain ⟨t', cv, f, d1, d2, d3, d4, d5, d6⟩ := b1 _ _ _ _ hp
            rw [c1] at d1; cases d1; rw [c2, d6]
            have e1 : cv = convI c := by cases c with | none => exact d2 rfl | some x => exact d3 x rfl
            have e2 : f = if sp ≠ [] then aStr sp else .nul := by by_cases hs : sp = []; rw [d4 hs, if_neg (by simp [hs])]; rw [d5 hs, if_pos hs]
            rw [e1, e2]
          · have hp' : ∀ v e c sp, l[n] ≠ .itp v e c sp := fun v e c sp h => hp ⟨v, e, c, sp, h⟩
            rw [a2 hp', b2 hp']
        · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
      rw [this]; rfl
    · rintro rfl; refine ⟨fun _ => ⟨m, rfl, h4, fun n p hn => ⟨fun v e c sp hp => ?_, (h5 n p hn).2⟩⟩, fun h' => absurd h' h⟩
      obtain ⟨t, c1, c2⟩ := (h5 n p hn).1 _ _ _ _ hp
      exact ⟨t, _, _, c1, fun h => by rw [h]; rfl, fun x h => by rw [h]; rfl, fun h => if_neg (by simp [h]), fun h => if_pos h, c2⟩
/-- With an expression that is empty or only white space, the form that is no literal, and nothing is parsed. Or else the expressions are parsed in their order, each in parentheses: with all trees the literal; the first SyntaxError (or a subclass) gives the other form; and another exception passes. -/
def TmplIs (l : List V) (r : R A) : Prop := (∀ e ∈ exprs l, e.all isSpace = true → ∀ a, CtorIs l a → r = .ok a) ∧ ((∀ e ∈ exprs l, e.all isSpace = false) →
  (∀ ts, Each (fun e t => E.parse e = .ok t) (exprs l) ts → LitIs (l, ts) r) ∧
  ∀ u e w ts x, exprs l = u ++ e :: w → Each (fun e t => E.parse e = .ok t) u ts → E.parse e = .error x → (x.1 ∈ ["SyntaxError", "IndentationError", "TabError"] → ∀ a, CtorIs l a → r = .ok a) ∧ (x.1 ∉ ["SyntaxError", "IndentationError", "TabError"] → r = .error x))
theorem mapM_each {α β : Type} (f : α → R β) : ∀ (l : List α) (bs : List β), Each (fun e t => f e = .ok t) l bs ↔ l.mapM f = .ok bs
  | [], bs => ⟨fun h => by have := h.1; cases bs with | nil => rfl | cons => (cases this), fun h => by cases h; exact ⟨rfl, fun i a b h => by simp at h⟩⟩
  | a :: l, bs => by
    rw [List.mapM_cons]; constructor
    · rintro ⟨h1, h2⟩; cases bs with
      | nil => cases h1
      | cons b bs =>
        rw [h2 0 a b rfl rfl, okB, (mapM_each f l bs).1 ⟨by simpa using h1, fun i a b h h' => h2 (i + 1) a b h h'⟩]; rfl
    · intro h; cases h1 : f a with
      | error e => rw [h1] at h; cases h
      | ok b => rw [h1, okB] at h; cases h2 : l.mapM f with
        | error e => rw [h2] at h; cases h
        | ok bs' =>
          rw [h2] at h; cases h; obtain ⟨h3, h4⟩ := (mapM_each f l bs').2 h2
          refine ⟨by simp [h3], fun i a' b' h h' => ?_⟩; cases i with
          | zero => cases h; cases h'; exact h1
          | succ i => exact h4 i a' b' h h'
theorem mapM_err {α β : Type} (f : α → R β) : ∀ (l : List α) (x : Er), l.mapM f = .error x ↔ ∃ u e w ts, l = u ++ e :: w ∧ Each (fun e t => f e = .ok t) u ts ∧ f e = .error x
  | [], x => ⟨fun h => (by cases h), fun ⟨u, _, _, _, h, _⟩ => by cases u <;> cases h⟩
  | a :: l, x => by
    rw [List.mapM_cons]; cases h1 : f a with
    | error e =>
      constructor
      · intro h; cases h; exact ⟨[], a, l, [], rfl, ⟨rfl, fun i a b h => by simp at h⟩, h1⟩
      · rintro ⟨u, e', w, ts, h, h2, h3⟩; cases u with
        | nil => cases h; rw [h1] at h3; cases h3; rfl
        | cons b u => cases h; cases ts with
          | nil => cases h2.1
          | cons t ts => have := h2.2 0 _ _ rfl rfl; dsimp only at this; rw [h1] at this; cases this
    | ok b =>
      rw [okB]; constructor
      · intro h; cases h2 : l.mapM f with
        | ok bs => rw [h2] at h; cases h
        | error e =>
          rw [h2] at h; cases h; obtain ⟨u, e', w, ts, h3, h4, h5⟩ := (mapM_err f l x).1 h2
          refine ⟨a :: u, e', w, b :: ts, by rw [h3]; rfl, ⟨by simp [h4.1], fun i a' b' h h' => ?_⟩, h5⟩; cases i with
          | zero => cases h; cases h'; exact h1
          | succ i => exact h4.2 i a' b' h h'
      · rintro ⟨u, e', w, ts, h, h2, h3⟩; cases u with
        | nil => cases h; rw [h1] at h3; cases h3
        | cons b' u => cases h; cases ts with
          | nil => cases h2.1
          | cons t ts =>
            show ((u ++ e' :: w).mapM f >>= fun r => pure (b :: r)) = _
            rw [(mapM_err f _ x).2 ⟨u, e', w, ts, rfl, ⟨by simpa using h2.1, fun i a b h h' => h2.2 (i + 1) a b h h'⟩, h3⟩]; rfl
theorem tmplE : OnlyP (TmplIs E) (tmplAst E) := fun l r => by
  unfold TmplIs tmplAst
  have hc : ∀ r : R A, (∀ a, CtorIs l a → r = .ok a) ↔ r = .ok (tmplCtor l) := fun r => viaE ctorE l fun a => r = .ok a
  simp only [hc]
  have ha : (exprs l).any (fun e => e.all isSpace) = true ↔ ∃ e ∈ exprs l, e.all isSpace = true := by simp only [List.any_eq_true]
  by_cases hb : ∃ e ∈ exprs l, e.all isSpace = true
  · rw [if_pos (ha.2 hb)]; obtain ⟨e, he, hs⟩ := hb
    exact ⟨fun k => k.1 e he hs, fun k => ⟨fun _ _ _ => k, fun h => absurd hs (by rw [h e he]; decide)⟩⟩
  · rw [if_neg fun h => hb (ha.1 h)]
    have hn : ∀ e ∈ exprs l, e.all isSpace = false := fun e he => by cases h : e.all isSpace with | false => rfl | true => exact absurd ⟨e, he, h⟩ hb
    rw [show (∀ e ∈ exprs l, e.all isSpace = true → r = .ok (tmplCtor l)) ↔ True from iff_true_intro fun e he h => absurd h (by rw [hn e he]; decide), true_and]
    cases hm : (exprs l).mapM E.parse with
    | ok ts =>
      dsimp only
      constructor
      · intro k; exact (litE (l, ts) r).1 ((k hn).1 ts ((mapM_each _ _ _).2 hm))
      · intro k _; refine ⟨fun ts' h => ?_, fun u e w ts' x h1 h2 h3 => ?_⟩
        · have := (mapM_each _ _ _).1 h; rw [hm] at this; cases this; exact (litE (l, ts) r).2 k
        · have := (mapM_err E.parse _ x).2 ⟨u, e, w, ts', h1, h2, h3⟩; rw [hm] at this; cases this
    | error x =>
      dsimp only
      have hs : isSyntax x = true ↔ x.1 ∈ ["SyntaxError", "IndentationError", "TabError"] := by unfold isSyntax; simp [or_assoc]
      rw [← iteE (isSyntax x = true), hs]
      constructor
      · intro k; obtain ⟨u, e, w, ts, h1, h2, h3⟩ := (mapM_err _ _ _).1 hm; exact (k hn).2 u e w ts x h1 h2 h3
      · intro k _; refine ⟨fun ts' h => ?_, fun u e w ts' x' h1 h2 h3 => ?_⟩
        · have := (mapM_each _ _ _).1 h; rw [hm] at this; cases this
        · have := (mapM_err E.parse _ x').2 ⟨u, e, w, ts', h1, h2, h3⟩; rw [hm] at this; cases this; exact k
/-- An outside for the wrong functions: "a" parses to a name, "(" does not parse, and "m" has another exception. -/
def E0 : Env where
  parse e := if e = cs "(" then .error ("SyntaxError", cs "x") else if e = cs "m" then .error ("MemoryError", []) else .ok (aName e)
  unparse _ a := match a with | .node c _ => .ok (cs c) | _ => .error ("ValueError", [])
  repr _ v := match v with | .st n => .ok (cs "st" ++ [n]) | .obj n => .ok (cs "ob" ++ [n]) | _ => .ok (cs "r")
def itp (e : String) (c : Option Nat := none) (sp : String := "") : V := .itp (.obj 1) (cs e) c (cs sp)
def txt (s : String) : V := .k (.str (cs s))
/-- Wrong for the calls: the texts are left out; the expression is not given; the conversion is left out; the reverse order. For the literal: each interpolation has the first tree; the format stays an empty constant; None as a conversion is 0. For the choice: an empty expression is parsed; a text that does not parse is an error; every exception gives the call; always the call. -/
theorem tmplWrong : (¬ OnlyP CtorIs (fun l => tmplCtor (l.filter fun p => !(exprs [p]).isEmpty)) ∧ ¬ OnlyP CtorIs (fun l => tmplCtor (l.map fun p => match p with | .itp v _ c s => .itp v [] c s | p => p)) ∧ ¬ OnlyP CtorIs (fun l => tmplCtor (l.map fun p => match p with | .itp v e _ s => .itp v e none s | p => p)) ∧ ¬ OnlyP CtorIs (fun l => tmplCtor l.reverse)) ∧
    (¬ OnlyP LitIs (fun i => tmplLit i.1 (i.2.map fun _ => i.2.headD .nul)) ∧ ¬ OnlyP LitIs (fun i => tmplLit (i.1.map fun p => match p with | .itp v e c s => .itp v e c (s ++ cs " ") | p => p) i.2) ∧ ¬ OnlyP LitIs (fun i => tmplLit (i.1.map fun p => match p with | .itp v e c s => .itp v e (some (c.getD 0)) s | p => p) i.2)) ∧
    (let S := TmplIs E0; ¬ OnlyP S (fun l => do tmplLit l (← (exprs l).mapM E0.parse)) ∧ ¬ OnlyP S (fun l => if (exprs l).any (fun e => e.all isSpace) then .ok (tmplCtor l) else do tmplLit l (← (exprs l).mapM E0.parse)) ∧ ¬ OnlyP S (fun l => match tmplAst E0 l with | .error _ => .ok (tmplCtor l) | r => r) ∧ ¬ OnlyP S (fun l => .ok (tmplCtor l))) :=
  ⟨⟨notOnlyP ctorE [txt "x"] (by decide +kernel), notOnlyP ctorE [itp "a"] (by decide +kernel), notOnlyP ctorE [itp "a" (some 114)] (by decide +kernel), notOnlyP ctorE [txt "x", itp "a"] (by decide +kernel)⟩,
   ⟨notOnlyP litE ([itp "a", itp "b"], [aName (cs "a"), aName (cs "b")]) (by decide +kernel), notOnlyP litE ([itp "a"], [.nul]) (by decide +kernel), notOnlyP litE ([itp "a"], [.nul]) (by decide +kernel)⟩,
   notOnlyP (tmplE E0) [itp " "] (by decide +kernel), notOnlyP (tmplE E0) [itp "("] (by decide +kernel), notOnlyP (tmplE E0) [itp "m"] (by decide +kernel), notOnlyP (tmplE E0) [itp "a"] (by decide +kernel)⟩
def TmplRow : Prop := (OnlyP CtorIs tmplCtor ∧ OnlyP LitIs (fun i => tmplLit i.1 i.2) ∧ ∀ E, OnlyP (TmplIs E) (tmplAst E)) ∧ (type_of% tmplWrong)
theorem tmplRow_proven : TmplRow := ⟨⟨ctorE, litE, tmplE⟩, tmplWrong⟩
end PyLean.CoreLibs.AnnotLib
