import PyLean.TextLibs.Im.Answer

/-! Lib/imaplib.py: what the patterns of the module find at the start of bytes (`cre.match(s)`), as relations, and the functions that find it. `.` is each byte but a line feed. -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Os
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Xs

/-- The groups of a match by their names; none is a group that took no part. -/
abbrev Groups := List (String × Option T)
/-- a is the longest start of t whose bytes are all of the kind P, and r is what follows. -/
def Run (P : Nat → Prop) (t a r : T) : Prop := t = a ++ r ∧ (∀ c ∈ a, P c) ∧ ∀ c r', r = c :: r' → ¬P c
theorem run_law (P : Nat → Prop) [DecidablePred P] : ∀ t a r : T, Run P t a r ↔ a = t.takeWhile (decide <| P ·) ∧ r = t.dropWhile (decide <| P ·)
  | [], a, r => ⟨fun ⟨e, _, _⟩ => (by obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 e.symm; exact ⟨rfl, rfl⟩), fun ⟨e, e'⟩ => (by subst e e'; exact ⟨rfl, by simp, fun _ _ e => (by cases e)⟩)⟩
  | c :: t, a, r => by
    by_cases h : P c
    · rw [List.takeWhile_cons_of_pos (by simpa using h), List.dropWhile_cons_of_pos (by simpa using h)]
      constructor
      · rintro ⟨e, k, m⟩
        cases a with
        | nil => exact absurd h (m c t e.symm)
        | cons d a =>
          cases e
          have := (run_law P (a ++ r) a r).1 ⟨rfl, fun c q => k c (by simp [q]), m⟩
          exact ⟨congrArg (c :: ·) this.1, this.2⟩
      · rintro ⟨rfl, e⟩
        have := (run_law P t _ r).2 ⟨rfl, e⟩
        exact ⟨by rw [List.cons_append, ← this.1], fun d q => (by rcases List.mem_cons.1 q with rfl | q; exact h; exact this.2.1 d q), this.2.2⟩
    · rw [List.takeWhile_cons_of_neg (by simpa using h), List.dropWhile_cons_of_neg (by simpa using h)]
      constructor
      · rintro ⟨e, k, m⟩
        cases a with
        | nil => exact ⟨rfl, e.symm⟩
        | cons d a => cases e; exact absurd (k c (by simp)) h
      · rintro ⟨rfl, rfl⟩; exact ⟨rfl, by simp, fun _ _ e => (by cases e; exact h)⟩
def upTo (P : Nat → Prop) [DecidablePred P] (t : T) : T := t.takeWhile (decide <| P ·)
def beyond (P : Nat → Prop) [DecidablePred P] (t : T) : T := t.dropWhile (decide <| P ·)
theorem run_all {P : Nat → Prop} [DecidablePred P] {t : T} {K : T → T → Prop} : (∀ a r, Run P t a r → K a r) ↔ K (upTo P t) (beyond P t) :=
  ⟨fun h => h _ _ ((run_law P t _ _).2 ⟨rfl, rfl⟩), fun h a r q => by obtain ⟨rfl, rfl⟩ := (run_law P t a r).1 q; exact h⟩

/-- `[A-Z-]` -/
def TypeC (c : Nat) : Prop := (65 ≤ c ∧ c ≤ 90) ∨ c = 45
def Digit (c : Nat) : Prop := 48 ≤ c ∧ c ≤ 57
def Upper (c : Nat) : Prop := 65 ≤ c ∧ c ≤ 90
def Dot (c : Nat) : Prop := c ≠ 10
instance : DecidablePred TypeC := fun _ => inferInstanceAs (Decidable (_ ∨ _))
instance : DecidablePred Digit := fun _ => inferInstanceAs (Decidable (_ ∧ _))
instance : DecidablePred Upper := fun _ => inferInstanceAs (Decidable (_ ∧ _))
instance : DecidablePred Dot := fun _ => inferInstanceAs (Decidable (_ ≠ _))
/-- What stands behind the text l -/
def Behind {α : Type} (l t : T) (o : Option α) (K : T → Prop) : Prop := (∀ x, t = l ++ x → K x) ∧ ((∀ x, t ≠ l ++ x) → o = none)
def behind {α : Type} (l t : T) (k : T → Option α) : Option α := if l <+: t then k (t.drop l.length) else none
theorem behind_iff {α : Type} {l t : T} {o : Option α} {K : T → Prop} {k : T → Option α} (h : ∀ x, K x ↔ o = k x) : Behind l t o K ↔ o = behind l t k := by
  unfold behind
  by_cases q : l <+: t
  · obtain ⟨x, rfl⟩ := q
    rw [if_pos ⟨x, rfl⟩, List.drop_left]
    exact ⟨fun g => (h x).1 (g.1 x rfl), fun g => ⟨fun x' e => (by rw [← List.append_cancel_left e]; exact (h x).2 g), fun n => absurd rfl (n x)⟩⟩
  · rw [if_neg q]; exact ⟨fun g => g.2 fun x e => q ⟨x, e.symm⟩, fun g => ⟨fun x e => absurd ⟨x, e.symm⟩ q, fun _ => g⟩⟩
/-- The longest run of P, which is not empty, and what follows it -/
def Some1 {α : Type} (P : Nat → Prop) (t : T) (o : Option α) (K : T → T → Prop) : Prop := ∀ a r, Run P t a r → (a = [] → o = none) ∧ (a ≠ [] → K a r)
def some1 {α : Type} (P : Nat → Prop) [DecidablePred P] (t : T) (k : T → T → Option α) : Option α := if upTo P t = [] then none else k (upTo P t) (beyond P t)
theorem some1_iff {α : Type} {P : Nat → Prop} [DecidablePred P] {t : T} {o : Option α} {K : T → T → Prop} {k : T → T → Option α} (h : ∀ a r, K a r ↔ o = k a r) : Some1 P t o K ↔ o = some1 P t k := by
  unfold Some1 some1; rw [run_all (K := fun a r => (a = [] → o = none) ∧ (a ≠ [] → K a r))]
  by_cases e : upTo P t = []
  · simp [e]
  · simp [e, h]
/-- `( (?P<data>.*))?`: behind a blank the rest of the line, else nothing -/
def RestIs (r : T) (d : Option T) : Prop := Behind [32] r d fun x => ∀ a b, Run Dot x a b → d = some a
def restOf (r : T) : Option T := behind [32] r fun x => some (upTo Dot x)
theorem rest_iff {r d} : RestIs r d ↔ d = restOf r := behind_iff fun _ => run_all (K := fun a _ => d = some a)

/-- `\* (?P<type>[A-Z-]+)( (?P<data>.*))?` -/
def UntaggedIs (t : T) (o : Option Groups) : Prop := Behind (cs "* ") t o fun x => Some1 TypeC x o fun ty r => ∀ d, RestIs r d → o = some [("type", some ty), ("data", d)]
def untaggedR (t : T) : Option Groups := behind (cs "* ") t fun x => some1 TypeC x fun ty r => some [("type", some ty), ("data", restOf r)]
theorem untagged_is {t o} : UntaggedIs t o ↔ o = untaggedR t := behind_iff fun _ => some1_iff fun _ _ => by simp only [rest_iff, forall_eq]
/-- `\+( (?P<data>.*))?` -/
def GoOnIs (t : T) (o : Option Groups) : Prop := Behind (cs "+") t o fun r => ∀ d, RestIs r d → o = some [("data", d)]
def goOnR (t : T) : Option Groups := behind (cs "+") t fun r => some [("data", restOf r)]
theorem goOn_is {t o} : GoOnIs t o ↔ o = goOnR t := behind_iff fun _ => by simp only [rest_iff, forall_eq]
/-- What stands before the last `]` -/
def lastClose : T → Option T | [] => none | c :: r => match lastClose r with | some d => some (c :: d) | none => if c = 93 then some [] else none
theorem lastClose_law : ∀ t : T, (∃ u v, t = u ++ 93 :: v ∧ 93 ∉ v ∧ lastClose t = some u) ∨ (93 ∉ t ∧ lastClose t = none)
  | [] => .inr ⟨by simp, rfl⟩
  | c :: r => by
    unfold lastClose
    rcases lastClose_law r with ⟨u, v, rfl, n, e⟩ | ⟨n, e⟩
    · exact .inl ⟨c :: u, v, rfl, n, by rw [e]⟩
    · by_cases h : c = 93
      · subst h; exact .inl ⟨[], r, rfl, n, by rw [e]; rfl⟩
      · exact .inr ⟨by simp [n, Ne.symm h], by rw [e]; exact if_neg h⟩
def LastClose {α : Type} (t : T) (o : Option α) (K : T → Prop) : Prop := (∀ u v, t = u ++ 93 :: v → 93 ∉ v → K u) ∧ (93 ∉ t → o = none)
theorem close_iff {α : Type} {t : T} {o : Option α} {K : T → Prop} {k : T → Option α} (h : ∀ u, K u ↔ o = k u) : LastClose t o K ↔ o = (lastClose t).bind k := by
  have one : ∀ {u v u' v' : T}, u ++ 93 :: v = u' ++ 93 :: v' → 93 ∉ v → 93 ∉ v' → u = u' := by
    intro u
    induction u with
    | nil => intro v u' v' e n n'; cases u' with | nil => rfl | cons d u' => cases e; exact absurd (by simp) n
    | cons c u ih => intro v u' v' e n n'; cases u' with
      | nil => cases e; exact absurd (by simp) n'
      | cons d u' => injection e with e1 e2; rw [e1, ih e2 n n']
  rcases lastClose_law t with ⟨u, v, e, n, l⟩ | ⟨n, l⟩ <;> rw [l]
  · exact ⟨fun g => (h u).1 (g.1 u v e n), fun g => ⟨fun u' v' e' n' => (by rw [← one (e.symm.trans e') n n']; exact (h u).2 g), fun q => absurd (by rw [e]; simp) q⟩⟩
  · exact ⟨fun g => g.2 n, fun g => ⟨fun u v e _ => absurd (by rw [e]; simp) n, fun _ => g⟩⟩
/-- `\[(?P<type>[A-Z-]+)( (?P<data>.*))?\]`: behind the type stands the bracket, or a blank and data that go up to the last bracket of the line. -/
def CodeIs (t : T) (o : Option Groups) : Prop := Behind (cs "[") t o fun x => Some1 TypeC x o fun ty r =>
  (∀ q, r = 93 :: q → o = some [("type", some ty), ("data", none)]) ∧ ((∀ q, r ≠ 93 :: q) → Behind [32] r o fun q => ∀ a b, Run Dot q a b → LastClose a o fun u => o = some [("type", some ty), ("data", some u)])
def codeR (t : T) : Option Groups := behind (cs "[") t fun x => some1 TypeC x fun ty r =>
  if r.head? = some 93 then some [("type", some ty), ("data", none)] else behind [32] r fun q => (lastClose (upTo Dot q)).bind fun u => some [("type", some ty), ("data", some u)]
theorem code_is {t o} : CodeIs t o ↔ o = codeR t := behind_iff fun _ => some1_iff fun ty r => by
  have h : Behind [32] r o (fun q => ∀ a b, Run Dot q a b → LastClose a o fun u => o = some [("type", some ty), ("data", some u)]) ↔ o = behind [32] r fun q => (lastClose (upTo Dot q)).bind fun u => some [("type", some ty), ("data", some u)] :=
    behind_iff fun q => (run_all (K := fun a _ => LastClose a o fun u => o = some [("type", some ty), ("data", some u)])).trans (close_iff fun _ => Iff.rfl)
  rw [h]
  cases r with
  | nil => simp
  | cons c r => by_cases e : c = 93 <;> simp [e]
/-- `\* (?P<data>\d+) (?P<type>[A-Z-]+)( (?P<data2>.*))?` -/
def StatusIs (t : T) (o : Option Groups) : Prop := Behind (cs "* ") t o fun x => Some1 Digit x o fun n r => Behind [32] r o fun x => Some1 TypeC x o fun ty r => ∀ d, RestIs r d → o = some [("data", some n), ("type", some ty), ("data2", d)]
def statusR (t : T) : Option Groups := behind (cs "* ") t fun x => some1 Digit x fun n r => behind [32] r fun x => some1 TypeC x fun ty r => some [("data", some n), ("type", some ty), ("data2", restOf r)]
theorem status_is {t o} : StatusIs t o ↔ o = statusR t := behind_iff fun _ => some1_iff fun _ _ => behind_iff fun _ => some1_iff fun _ _ => by simp only [rest_iff, forall_eq]
/-- `(?P<tag>PRE\d+) (?P<type>[A-Z]+) (?P<data>.*)` for the letters pre of the connection -/
def TaggedIs (pre t : T) (o : Option Groups) : Prop := Behind pre t o fun x => Some1 Digit x o fun n r => Behind [32] r o fun x => Some1 Upper x o fun ty r => Behind [32] r o fun x => ∀ a b, Run Dot x a b → o = some [("tag", some (pre ++ n)), ("type", some ty), ("data", some a)]
def taggedR (pre t : T) : Option Groups := behind pre t fun x => some1 Digit x fun n r => behind [32] r fun x => some1 Upper x fun ty r => behind [32] r fun x => some [("tag", some (pre ++ n)), ("type", some ty), ("data", some (upTo Dot x))]
theorem tagged_is {pre t o} : TaggedIs pre t o ↔ o = taggedR pre t := behind_iff fun _ => some1_iff fun n _ => behind_iff fun _ => some1_iff fun ty _ => behind_iff fun _ => run_all (K := fun a _ => o = some [("tag", some (pre ++ n)), ("type", some ty), ("data", some a)])

/-- `{(\d+)}` and the end, before which one line feed may stand -/
def sizeAt (r : T) : Option T := some1 Digit r fun d e => if e = [125] ∨ e = [125, 10] then some d else none
def literalR : T → Option T
  | [] => none
  | c :: r => if c = 10 then none else match literalR r with | some d => some d | none => if c = 123 then sizeAt r else none
/-- `.*{(?P<size>\d+)}$`: the line ends with digits in braces. -/
def LiteralAt (t d : T) : Prop := ∃ a e, t = a ++ 123 :: (d ++ 125 :: e) ∧ 10 ∉ a ∧ d ≠ [] ∧ (∀ c ∈ d, Digit c) ∧ (e = [] ∨ e = [10])
theorem sizeAt_iff {r d} : sizeAt r = some d ↔ ∃ e, r = d ++ 125 :: e ∧ d ≠ [] ∧ (∀ c ∈ d, Digit c) ∧ (e = [] ∨ e = [10]) := by
  unfold sizeAt some1
  constructor
  · intro h
    have l := (run_law Digit r _ _).2 ⟨rfl, rfl⟩
    split at h
    · cases h
    · rename_i n
      dsimp only at h
      split at h
      · rename_i q; cases h
        rcases q with q | q
        · exact ⟨[], by rw [← q]; exact l.1, n, l.2.1, .inl rfl⟩
        · exact ⟨[10], by rw [← q]; exact l.1, n, l.2.1, .inr rfl⟩
      · cases h
  · rintro ⟨e, rfl, n, k, q⟩
    have l := (run_law Digit (d ++ 125 :: e) d (125 :: e)).1 ⟨rfl, k, fun c r' e => (by cases e; unfold Digit; omega)⟩
    rw [show upTo Digit (d ++ 125 :: e) = d from l.1.symm, show beyond Digit (d ++ 125 :: e) = 125 :: e from l.2.symm, if_neg n]
    exact if_pos (by rcases q with rfl | rfl <;> simp)
theorem literalR_iff : ∀ {t d}, literalR t = some d ↔ LiteralAt t d
  | [], d => ⟨fun h => (by cases h), fun ⟨a, e, q, _⟩ => (by cases a <;> cases q)⟩
  | c :: r, d => by
    unfold literalR
    by_cases h : c = 10
    · subst h; rw [if_pos rfl]
      refine ⟨fun h => (by cases h), fun ⟨a, e, q, n, _⟩ => ?_⟩
      cases a with
      | nil => cases q
      | cons b a => cases q; exact absurd (by simp) n
    · rw [if_neg h]
      have step : LiteralAt (c :: r) d ↔ LiteralAt r d ∨ (c = 123 ∧ sizeAt r = some d) := by
        rw [sizeAt_iff]
        constructor
        · rintro ⟨a, e, q, n, m⟩
          cases a with
          | nil => cases q; exact .inr ⟨rfl, e, rfl, m⟩
          | cons b a => cases q; exact .inl ⟨a, e, rfl, fun z => n (by simp [z]), m⟩
        · rintro (⟨a, e, rfl, n, m⟩ | ⟨rfl, e, rfl, m⟩)
          · exact ⟨c :: a, e, rfl, by simp [n, Ne.symm h], m⟩
          · exact ⟨[], e, rfl, by simp, m⟩
      rw [step, ← literalR_iff]
      cases e : literalR r with
      | none => by_cases h : c = 123 <;> simp [h]
      | some x =>
        refine ⟨fun h => .inl h, fun q => q.elim id fun ⟨_, q⟩ => ?_⟩
        obtain ⟨e', rfl, _, k, qq⟩ := sizeAt_iff.1 q
        obtain ⟨a, _, z, _⟩ := literalR_iff.1 e
        have : 123 ∈ d ++ 125 :: e' := by rw [z]; simp
        rcases List.mem_append.1 this with m | m
        · have := k _ m; unfold Digit at this; omega
        · rcases qq with rfl | rfl <;> simp at m
def LiteralIs (t : T) (o : Option Groups) : Prop := (∀ d, LiteralAt t d → o = some [("size", some d)]) ∧ ((∀ d, ¬LiteralAt t d) → o = none)
theorem literal_is {t o} : LiteralIs t o ↔ o = (literalR t).map fun d => [("size", some d)] := by
  unfold LiteralIs; simp only [← literalR_iff]
  cases literalR t with
  | none => simp
  | some d => simp
end PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im
