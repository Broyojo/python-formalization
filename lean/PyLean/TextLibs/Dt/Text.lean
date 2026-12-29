import PyLean.TextLibs.Pdb.AttachLaw

/-! Lib/doctest.py: the functions on texts and flags, and their laws -/

namespace PyLean.TextLibs.Pdb.Out.Dt

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-! ### register_optionflag (:152-154) -/
abbrev Flags := List (T × Nat)
/-- The flag, and OPTIONFLAGS_BY_NAME behind the call -/
def registerFlag (name : T) (flags : Flags) : Nat × Flags := match flags.lookup name with
  | some f => (f, flags)
  | none => (1 <<< flags.length, flags ++ [(name, 1 <<< flags.length)])
def RegisterLaw (p : T → Flags → Nat × Flags) : Prop := ∀ name flags,
  (∀ f, flags.lookup name = some f → p name flags = (f, flags)) ∧ (name ∉ flags.map (·.1) → p name flags = (2 ^ flags.length, flags ++ [(name, 2 ^ flags.length)]))
theorem lookup_none {β : Type} (n : T) (l : List (T × β)) (h : n ∉ l.map (·.1)) : l.lookup n = none := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    rw [List.lookup_cons, beq_false_of_ne h.1]; exact ih h.2
theorem register_proven : RegisterLaw registerFlag := fun name flags => by
  refine ⟨fun f h => by unfold registerFlag; rw [h], fun h => ?_⟩
  unfold registerFlag; rw [lookup_none _ _ h, Nat.one_shiftLeft]

/-! ### _extract_future_flags (:203-213) -/
/-- `__future__`: for each of all_feature_names, in order, the feature and its compiler_flag -/
abbrev Features := List (T × V × Nat)
/-- globs is a dict; `feature is getattr(__future__, fname)` -/
def futureFlags (features : Features) (globs : List (T × V)) : Nat := features.foldl (fun flags f => if (globs.lookup f.1).getD .none = f.2.1 then flags ||| f.2.2 else flags) 0
/-- A bit is in the answer when a feature has it that stands in globs under its own name. -/
def FutureLaw (p : Features → List (T × V) → Nat) : Prop := ∀ features globs, (∀ f ∈ features, f.2.1 ≠ .none) → ∀ bit, (p features globs).testBit bit = true ↔ ∃ f ∈ features, globs.lookup f.1 = some f.2.1 ∧ f.2.2.testBit bit = true
theorem future_from (globs : List (T × V)) (bit) : ∀ (features : Features) (a : Nat), (∀ f ∈ features, f.2.1 ≠ .none) →
    ((features.foldl (fun flags f => if (globs.lookup f.1).getD .none = f.2.1 then flags ||| f.2.2 else flags) a).testBit bit = true ↔ a.testBit bit = true ∨ ∃ f ∈ features, globs.lookup f.1 = some f.2.1 ∧ f.2.2.testBit bit = true)
  | [], a, _ => by simp
  | f :: l, a, h => by
    rw [List.foldl_cons, future_from globs bit l _ fun g hg => h g (List.mem_cons_of_mem _ hg)]
    have hf := h f List.mem_cons_self
    have k : (globs.lookup f.1).getD .none = f.2.1 ↔ globs.lookup f.1 = some f.2.1 := by
      cases globs.lookup f.1 with
      | none => exact ⟨fun q => absurd q.symm hf, fun q => by cases q⟩
      | some v => simp
    by_cases c : globs.lookup f.1 = some f.2.1
    · rw [if_pos (k.2 c), Nat.testBit_or]; simp [c, or_assoc]
    · rw [if_neg fun q => c (k.1 q)]; simp [c]
theorem future_proven : FutureLaw futureFlags := fun features globs h bit => (future_from globs bit features 0 h).trans ⟨fun q => q.resolve_left (by simp), .inr⟩

/-! ### _indent (:257-263) -/
/-- `re.sub('(?m)^(?!$)', pad, s)`: at the start and behind each line end, unless a line end or the end follows -/
def indentGo (pad : T) : Bool → T → T
  | _, [] => []
  | b, c :: r => (if b = true ∧ c ≠ 10 then pad else []) ++ c :: indentGo pad (c == 10) r
def indentT (s : T) (indent : Int) : T := indentGo (List.replicate indent.toNat 32) true s
/-! `s.split(c)` -/
def splitC (c : Nat) : T → List T
  | [] => [[]]
  | x :: r => if x = c then [] :: splitC c r else match splitC c r with | l :: ls => (x :: l) :: ls | [] => [[x]]
def joinC (c : Nat) : List T → T | [] => [] | [l] => l | l :: r => l ++ c :: joinC c r
/-- `s.split(c)` -/
def Parts (c : Nat) (s : T) (ls : List T) : Prop := ls ≠ [] ∧ (∀ l ∈ ls, c ∉ l) ∧ s = joinC c ls
theorem splitC_ne (c) : ∀ s, splitC c s ≠ []
  | [] => by simp [splitC]
  | x :: r => by unfold splitC; split <;> (try split) <;> simp
theorem parts_iff {c s ls} : Parts c s ls ↔ ls = splitC c s := by
  constructor
  · rintro ⟨h1, h2, rfl⟩
    induction ls with
    | nil => exact absurd rfl h1
    | cons l ls ih =>
      have base : ∀ l : T, c ∉ l → splitC c l = [l] := fun l h => by
        induction l with
        | nil => rfl
        | cons x l ih => unfold splitC; rw [if_neg fun (q : x = c) => h (q ▸ List.mem_cons_self), ih fun q => h (List.mem_cons_of_mem _ q)]
      have step : ∀ (l r : T), c ∉ l → splitC c (l ++ c :: r) = l :: splitC c r := fun l r h => by
        induction l with
        | nil => show splitC c (c :: r) = _; rw [splitC, if_pos rfl]
        | cons x l ih => show splitC c (x :: (l ++ c :: r)) = _; rw [splitC, if_neg fun (q : x = c) => h (q ▸ List.mem_cons_self), ih fun q => h (List.mem_cons_of_mem _ q)]
      cases ls with
      | nil => exact (base l (h2 l List.mem_cons_self)).symm
      | cons m r => show _ = splitC c (l ++ c :: joinC c (m :: r)); rw [step _ _ (h2 l List.mem_cons_self), ← ih (by simp) fun x hx => h2 x (List.mem_cons_of_mem _ hx)]
  · rintro rfl
    induction s with
    | nil => exact ⟨by simp [splitC], by simp [splitC], rfl⟩
    | cons x r ih =>
      obtain ⟨h1, h2, h3⟩ := ih
      refine ⟨splitC_ne _ _, ?_, ?_⟩
      · unfold splitC; split
        · intro l hl; rcases List.mem_cons.1 hl with rfl | hl
          · exact List.not_mem_nil
          · exact h2 l hl
        · next hc =>
          split
          · next l ls e =>
            intro m hm; rw [e] at h2
            rcases List.mem_cons.1 hm with rfl | hm
            · intro q; rcases List.mem_cons.1 q with q | q
              · exact hc q.symm
              · exact h2 l List.mem_cons_self q
            · exact h2 m (List.mem_cons_of_mem _ hm)
          · next e => exact absurd e h1
      · unfold splitC; split
        · next hc => subst hc; cases e : splitC x r with
          | nil => exact absurd e h1
          | cons l ls => rw [e] at h3; show _ = [] ++ x :: joinC x (l :: ls); rw [← h3]; rfl
        · split
          · next l ls e => rw [e] at h3; cases ls <;> (conv => lhs; rw [h3]) <;> rfl
          · next e => exact absurd e h1
/-- Each line that is not empty gets as many blanks as indent says before it, none for a negative one. -/
def IndentLaw (p : T → Int → T) : Prop := ∀ s indent, ∃ ls, Parts 10 s ls ∧ p s indent = joinC 10 (ls.map fun l => if l = [] then [] else List.replicate indent.toNat 32 ++ l)
theorem indent_line (pad) : ∀ (l r : T) (b : Bool), 10 ∉ l → indentGo pad b (l ++ 10 :: r) = (if b = true ∧ l ≠ [] then pad else []) ++ l ++ 10 :: indentGo pad true r
  | [], r, b, _ => by simp [indentGo]
  | c :: l, r, b, h => by
    have hc : c ≠ 10 := fun q => h (q ▸ List.mem_cons_self)
    have := indent_line pad l r false fun q => h (List.mem_cons_of_mem _ q)
    simp only [List.cons_append, indentGo, beq_false_of_ne hc, this]; simp [hc]
theorem indent_last (pad) : ∀ (l : T) (b : Bool), 10 ∉ l → indentGo pad b l = (if b = true ∧ l ≠ [] then pad else []) ++ l
  | [], b, _ => by simp [indentGo]
  | c :: l, b, h => by
    have hc : c ≠ 10 := fun q => h (q ▸ List.mem_cons_self)
    have := indent_last pad l false fun q => h (List.mem_cons_of_mem _ q)
    simp only [indentGo, beq_false_of_ne hc, this]; simp [hc]
theorem indent_lined (pad) : ∀ ls : List T, (∀ l ∈ ls, 10 ∉ l) → indentGo pad true (joinC 10 ls) = joinC 10 (ls.map fun l => if l = [] then [] else pad ++ l)
  | [], _ => rfl
  | [l], h => by
    show indentGo pad true l = if l = [] then [] else pad ++ l
    rw [indent_last pad l true (h l List.mem_cons_self)]; by_cases e : l = [] <;> simp [e]
  | l :: m :: r, h => by
    show indentGo pad true (l ++ 10 :: joinC 10 (m :: r)) = _ ++ 10 :: joinC 10 ((m :: r).map _)
    rw [indent_line pad l _ true (h l List.mem_cons_self), indent_lined pad (m :: r) fun x hx => h x (List.mem_cons_of_mem _ hx)]
    by_cases e : l = [] <;> simp [e]
theorem indent_proven : IndentLaw indentT := fun s indent => ⟨splitC 10 s, parts_iff.2 rfl, by
  obtain ⟨_, h2, h3⟩ := parts_iff.2 (rfl : splitC 10 s = _)
  conv => lhs; rw [h3]
  exact indent_lined _ _ h2⟩

/-! ### _comment_line (:342-348) and _strip_exception_details (:350-374) -/
def commentLine (line : T) : T := let line := Pdb.rstrip line; if line ≠ [] then cs "# " ++ line else cs "#"
/-- The line without the blanks at its end -/
def Stripped (line r : T) : Prop := ∃ blanks, line = r ++ blanks ∧ (∀ c ∈ blanks, UnicodeObj.isSpace c = true) ∧ ∀ c, r.getLast? = some c → UnicodeObj.isSpace c = false
def CommentLaw (p : T → T) : Prop := ∀ line, ∃ r, Stripped line r ∧ (r = [] → p line = cs "#") ∧ (r ≠ [] → p line = cs "# " ++ r)
theorem rstrip_stripped (line : T) : Stripped line (Pdb.rstrip line) := by
  refine ⟨(line.reverse.takeWhile UnicodeObj.isSpace).reverse, ?_, ?_, ?_⟩
  · unfold Pdb.rstrip; rw [← List.reverse_append, List.takeWhile_append_dropWhile, List.reverse_reverse]
  · intro c hc; exact Pdb.mem_takeWhile (List.mem_reverse.1 hc)
  · intro c hc; unfold Pdb.rstrip at hc; rw [List.getLast?_reverse] at hc
    have := List.head?_dropWhile_not UnicodeObj.isSpace line.reverse
    rw [hc] at this; simpa using this
theorem comment_proven : CommentLaw commentLine := fun line => ⟨_, rstrip_stripped line, fun h => by unfold commentLine; simp [h], fun h => by unfold commentLine; simp [h]⟩
def stripDetails (msg : T) : T :=
  let line := msg.takeWhile (· != 10)
  let line := line.takeWhile (· != 58)
  (line.reverse.takeWhile (· != 46)).reverse
/-- The part before the first line end or colon, and of this what stands behind the last dot -/
def DetailsLaw (p : T → T) : Prop := ∀ msg, ∃ before rest, msg = before ++ p msg ++ rest ∧ 10 ∉ before ++ p msg ∧ 58 ∉ before ++ p msg ∧ (∀ c, rest.head? = some c → c = 10 ∨ c = 58) ∧ 46 ∉ p msg ∧ ∀ c, before.getLast? = some c → c = 46
theorem while_ne (a : Nat) (l : T) : a ∉ l.takeWhile (· != a) := fun h => by simpa using Pdb.mem_takeWhile h
theorem details_proven : DetailsLaw stripDetails := fun msg => by
  let a := msg.takeWhile (· != 10)
  let b := a.takeWhile (· != 58)
  have hb : (b.reverse.dropWhile (· != 46)).reverse ++ stripDetails msg = b := by
    show (b.reverse.dropWhile (· != 46)).reverse ++ (b.reverse.takeWhile (· != 46)).reverse = b
    rw [← List.reverse_append, List.takeWhile_append_dropWhile, List.reverse_reverse]
  have ha : b ++ a.dropWhile (· != 58) = a := List.takeWhile_append_dropWhile
  have hm : a ++ msg.dropWhile (· != 10) = msg := List.takeWhile_append_dropWhile
  refine ⟨(b.reverse.dropWhile (· != 46)).reverse, a.dropWhile (· != 58) ++ msg.dropWhile (· != 10), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hb, ← List.append_assoc, ha, hm]
  · rw [hb]; exact fun h => while_ne 10 msg ((List.takeWhile_prefix _).subset h)
  · rw [hb]; exact while_ne 58 a
  · intro c hc
    have h1 := List.head?_dropWhile_not (· != 58) a; have h2 := List.head?_dropWhile_not (· != 10) msg
    cases e : a.dropWhile (· != 58) with
    | nil => rw [e, List.nil_append] at hc; rw [hc] at h2; left; simpa using h2
    | cons x l => rw [e] at hc h1; simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hc h1; right; subst hc; simpa using h1
  · exact fun h => while_ne 46 b.reverse (List.mem_reverse.1 h)
  · intro c hc; rw [List.getLast?_reverse] at hc
    have := List.head?_dropWhile_not (· != 46) b.reverse
    rw [hc] at this; simpa using this

/-! ### _ellipsis_match (:293-340) -/
def dots : T := [46, 46, 46]
/-- `want.split('...')` -/
def splitDots : T → List T
  | 46 :: 46 :: 46 :: r => [] :: splitDots r
  | c :: r => match splitDots r with | w :: ws => (c :: w) :: ws | [] => [[c]]
  | [] => [[]]
/-- `t.find(w)`: what stands behind the first w in t -/
def behind (w : T) : T → Option T
  | [] => if w = [] then some [] else none
  | c :: r => if w.isPrefixOf (c :: r) = true then some ((c :: r).drop w.length) else behind w r
/-- The loop of :327-335; t is got between startpos and endpos. -/
def allFound : List T → T → Bool
  | [], _ => true
  | w :: ws, t => match behind w t with | some r => allFound ws r | none => false
def ellipsisMatch (want got : T) : Bool :=
  match splitDots want with
  | [] | [_] => decide (want = got)
  | ws@(w :: _) =>
    if w ≠ [] ∧ w.isPrefixOf got = false then false else
    let (startpos, ws) := if w ≠ [] then (w.length, ws.drop 1) else (0, ws)
    let w := ws.getLast?.getD []
    if w ≠ [] ∧ w.isSuffixOf got = false then false else
    let (endpos, ws) := if w ≠ [] then (got.length - w.length, ws.dropLast) else (got.length, ws)
    if startpos > endpos then false else allFound ws ((got.take endpos).drop startpos)
/-- Texts with '...' between each two of them -/
def dotted : List T → T | [] => [] | [l] => l | l :: r => l ++ dots ++ dotted r
/-- got is want, with any text in the place of each '...'. -/
def Fits : List T → T → Prop
  | [], got => got = []
  | [w], got => got = w
  | w :: ws, got => ∃ gap r, got = w ++ (gap ++ r) ∧ Fits ws r
/-- want is cut at each '...', from the left: no other one begins in a part or at its end. -/
def Cut (want : T) (ws : List T) : Prop := ws ≠ [] ∧ want = dotted ws ∧ (∀ w ∈ ws, ¬dots <:+: w) ∧ ∀ w ∈ ws.dropLast, ¬dots <:+: w ++ [46, 46]
def EllipsisLaw (p : T → T → Bool) : Prop := ∀ want got, ∃ ws, Cut want ws ∧ (p want got = true ↔ Fits ws got)

/-- got between the two ends: any text, a part, any text, and so on -/
def Loose : List T → T → Prop
  | [], _ => True
  | w :: ws, t => ∃ gap r, t = gap ++ (w ++ r) ∧ Loose ws r
theorem loose_more : ∀ (ws : List T) (a t : T), Loose ws t → Loose ws (a ++ t)
  | [], _, _, _ => trivial
  | _ :: _, a, _, ⟨g, r, h, k⟩ => ⟨a ++ g, r, by rw [h, List.append_assoc], k⟩
theorem behind_some (w : T) : ∀ (t r : T), behind w t = some r → ∃ gap, t = gap ++ (w ++ r)
  | [], r, h => by
    unfold behind at h; split at h
    · next e => cases h; exact ⟨[], by simp [e]⟩
    · cases h
  | c :: t, r, h => by
    unfold behind at h; split at h
    · next e => cases h; obtain ⟨x, hx⟩ := List.isPrefixOf_iff_prefix.1 e; exact ⟨[], by rw [← hx]; simp⟩
    · obtain ⟨g, hg⟩ := behind_some w t r h; exact ⟨c :: g, by rw [hg]; rfl⟩
/-- The first place leaves the most behind it. -/
theorem behind_first (w : T) : ∀ (t gap r : T), t = gap ++ (w ++ r) → ∃ a, behind w t = some (a ++ r)
  | [], g, r, h => by
    have h := h.symm; simp only [List.append_eq_nil_iff] at h; obtain ⟨_, rfl, rfl⟩ := h; exact ⟨[], by simp [behind]⟩
  | c :: t, g, r, h => by
    unfold behind; split
    · next e =>
      obtain ⟨x, hx⟩ := List.isPrefixOf_iff_prefix.1 e
      refine ⟨(x.take (x.length - r.length)), ?_⟩
      rw [← hx, List.drop_left]
      have hl : w.length + x.length = g.length + (w.length + r.length) := by have := congrArg List.length (hx.trans h); simpa using this
      have e2 : x = (w ++ x).drop w.length := by simp
      have : x.drop (x.length - r.length) = r := by
        have q : (w ++ x).drop (w.length + (x.length - r.length)) = r := by
          rw [hx.trans h, ← List.append_assoc, show w.length + (x.length - r.length) = (g ++ w).length by simp; omega, List.drop_left]
        rwa [← List.drop_drop, List.drop_left] at q
      conv => lhs; rw [← List.take_append_drop (x.length - r.length) x, this]
    · next e =>
      cases g with
      | nil => exact absurd (List.isPrefixOf_iff_prefix.2 ⟨r, h.symm⟩) e
      | cons d g => simp only [List.cons_append, List.cons.injEq] at h; exact behind_first w t g r h.2
theorem found_iff : ∀ (ws : List T) (t : T), allFound ws t = true ↔ Loose ws t
  | [], _ => ⟨fun _ => trivial, fun _ => rfl⟩
  | w :: ws, t => by
    unfold allFound; constructor
    · intro h; split at h
      · next r e => obtain ⟨g, hg⟩ := behind_some w t r e; exact ⟨g, r, hg, (found_iff ws r).1 h⟩
      · cases h
    · rintro ⟨g, r, h, k⟩; obtain ⟨a, ha⟩ := behind_first w t g r h
      rw [ha]; exact (found_iff ws _).2 (loose_more ws a r k)
theorem fits_ends : ∀ (mids : List T) (a b got : T), Fits (a :: (mids ++ [b])) got ↔ ∃ m, got = a ++ (m ++ b) ∧ Loose mids m
  | [], a, b, got => ⟨fun ⟨g, r, h, k⟩ => ⟨g, by rw [h, show r = b from k], trivial⟩, fun ⟨m, h, _⟩ => ⟨m, b, h, rfl⟩⟩
  | x :: xs, a, b, got => by
    constructor
    · rintro ⟨g, r, h, k⟩; obtain ⟨m, hm, l⟩ := (fits_ends xs x b r).1 k
      exact ⟨g ++ (x ++ m), by rw [h, hm]; simp, g, m, rfl, l⟩
    · rintro ⟨m, h, g, r, hm, l⟩
      exact ⟨g, x ++ (r ++ b), by rw [h, hm]; simp, (fits_ends xs x b _).2 ⟨r, rfl, l⟩⟩
theorem loose_nil (ws : List T) (t : T) : Loose ([] :: ws) t ↔ Loose ws t := ⟨fun ⟨g, r, h, k⟩ => by rw [h]; exact loose_more ws g _ (by simpa using k), fun h => ⟨[], t, rfl, h⟩⟩
theorem loose_end : ∀ (ws : List T) (t : T), Loose (ws ++ [[]]) t ↔ Loose ws t
  | [], t => ⟨fun _ => trivial, fun _ => ⟨t, [], by simp, trivial⟩⟩
  | w :: ws, t => ⟨fun ⟨g, r, h, k⟩ => ⟨g, r, h, (loose_end ws r).1 k⟩, fun ⟨g, r, h, k⟩ => ⟨g, r, h, (loose_end ws r).2 k⟩⟩
theorem split_ne : ∀ s, splitDots s ≠ [] := fun s => by fun_cases splitDots s <;> simp_all
theorem dotted_cons (w : T) {ws : List T} (h : ws ≠ []) : dotted (w :: ws) = w ++ dots ++ dotted ws := by cases ws with | nil => exact absurd rfl h | cons _ _ => rfl
theorem split_cut (want : T) : Cut want (splitDots want) := by
  fun_induction splitDots want with
  | case1 r ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    refine ⟨by simp, by rw [dotted_cons _ h1, ← h2]; rfl, fun w hw => ?_, fun w hw => ?_⟩
    · rcases List.mem_cons.1 hw with rfl | hw
      · simp [dots]
      · exact h3 w hw
    · rw [List.dropLast_cons_of_ne_nil h1] at hw
      rcases List.mem_cons.1 hw with rfl | hw
      · decide
      · exact h4 w hw
  | case2 c r hc w ws e ih =>
    rw [e] at ih
    obtain ⟨h1, h2, h3, h4⟩ := ih
    refine ⟨by simp, by rw [h2]; cases ws <;> rfl, fun v hv => ?_, fun v hv => ?_⟩
    · rcases List.mem_cons.1 hv with rfl | hv
      · intro q; rcases List.infix_cons_iff.1 q with ⟨x, q⟩ | q
        · simp only [dots, List.cons_append, List.cons.injEq, List.nil_append] at q
          obtain ⟨q1, q2⟩ := q
          have : r = 46 :: 46 :: (x ++ (if ws = [] then [] else dots ++ dotted ws)) := by
            rw [h2, ← q2]; cases ws <;> simp [dotted]
          exact hc _ q1.symm this
        · exact h3 w List.mem_cons_self q
      · exact h3 v (List.mem_cons_of_mem _ hv)
    · cases ws with
      | nil => simp at hv
      | cons u us =>
        rw [List.dropLast_cons_of_ne_nil (by simp)] at hv h4
        rcases List.mem_cons.1 hv with rfl | hv
        · intro q; rw [List.cons_append] at q
          rcases List.infix_cons_iff.1 q with ⟨x, q⟩ | q
          · simp only [dots, List.cons_append, List.cons.injEq, List.nil_append] at q
            obtain ⟨q1, q2⟩ := q
            rw [dotted_cons _ (by simp)] at h2
            match w, q2 with
            | [], _ => exact hc _ q1.symm (by rw [h2]; rfl)
            | [a], q2 => simp at q2; exact hc _ q1.symm (by rw [h2, ← q2.1]; rfl)
            | a :: b :: w, q2 => simp at q2; exact hc _ q1.symm (by rw [h2, ← q2.1, ← q2.2.1]; rfl)
          · exact h4 w List.mem_cons_self q
        · exact h4 v (List.mem_cons_of_mem _ hv)
  | case3 c r hc e ih => exact absurd e (split_ne r)
  | case4 => exact ⟨by simp, rfl, by simp [dots], by simp⟩
theorem middle_iff (a b got : T) (mids ws : List T) (h : ∀ t, Loose ws t ↔ Loose mids t) (ha : a <+: got) (hb : b <:+ got) :
    ((if a.length > got.length - b.length then false else allFound ws ((got.take (got.length - b.length)).drop a.length)) = true ↔ ∃ m, got = a ++ (m ++ b) ∧ Loose mids m) := by
  obtain ⟨x, hx⟩ := ha; obtain ⟨y, hy⟩ := hb
  have hl : got.length - b.length = y.length := by rw [← hy]; simp
  have ht : got.take y.length = y := by rw [← hy]; simp
  rw [hl, ht]
  split
  · next q => exact ⟨fun k => (by cases k), fun ⟨m, k, _⟩ => by have := congrArg List.length (hy.trans k); simp at this; omega⟩
  · next q =>
    have hd : ∀ m, got = a ++ (m ++ b) → y = a ++ m := fun m k => by rw [← hy, ← List.append_assoc] at k; exact List.append_cancel_right k
    have hm : y = a ++ y.drop a.length := by
      have : y.take a.length = a := by
        have k := congrArg (List.take a.length) (hx.trans hy.symm)
        rw [List.take_left, List.take_append_of_le_length (by omega)] at k; exact k.symm
      conv => lhs; rw [← List.take_append_drop a.length y, this]
    rw [found_iff, h]
    refine ⟨fun k => ⟨_, by rw [← List.append_assoc, ← hm, hy], k⟩, fun ⟨m, k, l⟩ => ?_⟩
    rw [hd m k, List.drop_left]; exact l
theorem last_of (l : List T) (b : T) : (([] : T) :: (l ++ [b])).getLast?.getD [] = b := by rw [← List.cons_append, List.getLast?_append]; rfl
theorem drop_of (l : List T) (b : T) : (([] : T) :: (l ++ [b])).dropLast = [] :: l := by rw [← List.cons_append, List.dropLast_concat]
theorem ellipsis_proven : EllipsisLaw ellipsisMatch := fun want got => ⟨splitDots want, split_cut want, by
  have hc := split_cut want
  have hne := split_ne want
  unfold ellipsisMatch
  generalize splitDots want = ws at hc hne
  match ws with
  | [] => exact absurd rfl hne
  | [w] => have : want = w := hc.2.1; subst this; simp [Fits, eq_comm]
  | a :: x :: l =>
    obtain ⟨mids, b, e⟩ : ∃ mids b, x :: l = mids ++ [b] := ⟨(x :: l).dropLast, (x :: l).getLast (by simp), (List.dropLast_concat_getLast (by simp)).symm⟩
    rw [e, fits_ends]
    have pre : a.isPrefixOf got = false → ¬∃ m, got = a ++ (m ++ b) ∧ Loose mids m := fun q ⟨m, k, _⟩ => by
      have := List.isPrefixOf_iff_prefix.2 (⟨_, k.symm⟩ : a <+: got); rw [q] at this; cases this
    have suf : b.isSuffixOf got = false → ¬∃ m, got = a ++ (m ++ b) ∧ Loose mids m := fun q ⟨m, k, _⟩ => by
      have := List.isSuffixOf_iff_suffix.2 (⟨a ++ m, by rw [k, List.append_assoc]⟩ : b <:+ got); rw [q] at this; cases this
    have M := middle_iff a b got mids
    have hl := last_of mids b; have hd := drop_of mids b
    by_cases ha : a = []
    · subst ha
      by_cases hb : b = []
      · subst hb
        have := M ([] :: (mids ++ [[]])) (fun t => (loose_nil _ t).trans (loose_end _ t)) ⟨got, rfl⟩ ⟨got, by simp⟩
        simpa [hl] using this
      · cases q : b.isSuffixOf got with
        | false => have := suf q; simp only [List.nil_append] at this; simp [hl, hb, q]; simpa using this
        | true =>
          have := M ([] :: mids) (fun t => loose_nil _ t) ⟨got, rfl⟩ (List.isSuffixOf_iff_suffix.1 q)
          simpa [hl, hd, hb, q, List.isSuffixOf_iff_suffix.1 q] using this
    · cases p : a.isPrefixOf got with
      | false =>
                 have np : ¬a <+: got := fun k => by have := List.isPrefixOf_iff_prefix.2 k; rw [p] at this; cases this
                 simp [ha, np]; simpa using pre p
      | true =>
        have hp := List.isPrefixOf_iff_prefix.1 p
        by_cases hb : b = []
        · subst hb
          have := M (mids ++ [[]]) (fun t => loose_end _ t) hp ⟨got, by simp⟩
          simpa [ha, hp] using this
        · cases q : b.isSuffixOf got with
          | false => have := suf q; simp [ha, hb, q]; simpa using this
          | true =>
            have hq := List.isSuffixOf_iff_suffix.1 q
            have := M mids (fun t => Iff.rfl) hp hq
            simpa [ha, hb, q, hp, hq] using this⟩

end PyLean.TextLibs.Pdb.Out.Dt
