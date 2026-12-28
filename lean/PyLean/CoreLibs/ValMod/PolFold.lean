import PyLean.CoreLibs.ValMod.UqAuth

/-! # `EmailPolicy._fold` on actual values (`Lib/email/policy.py:211-230`) -/

namespace PyLean.CoreLibs.ValMod.Pf

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.Cli (cs)

/-- `refold_source`, `max_line_length`, `linesep`, `utf8`, and `self.header_factory(name, text).fold(policy=self)` -/
structure Pol where
  refoldSource : T
  maxLen : Option Nat
  linesep : T
  utf8 : Bool
  refold : T → T → Except V T
/-- A value: an object with a name, with the answer of its `fold(policy=self)`, or a text -/
inductive Value | header (fold : Except V T) | text (t : T)

def onHead (c : Nat) : List T → List T | [] => [[c]] | l :: r => (c :: l) :: r
/-- `linesep_splitter.split`, for `\n|\r\n?` (`:30`) -/
def splitL : T → List T
  | [] => [[]]
  | 10 :: r => [] :: splitL r
  | 13 :: 10 :: r => [] :: splitL r
  | 13 :: r => [] :: splitL r
  | c :: r => onHead c (splitL r)
def join (sep : T) : List T → T | [] => [] | [l] => l | l :: r => l ++ sep ++ join sep r
def surrogates (t : T) : Bool := t.any fun c => decide (0xD800 ≤ c ∧ c ≤ 0xDFFF)
def isAscii (t : T) : Bool := t.all fun c => decide (c < 128)

def fold (p : Pol) (name : T) (value : Value) (refoldBinary : Bool) : Except V T :=
  match value with
  | .header f => f
  | .text value =>
    let maxlen := match p.maxLen with | none => 2 ^ 63 - 1 | some n => if n = 0 then 2 ^ 63 - 1 else n
    let lines := splitL value
    let refold := decide (p.refoldSource = cs "all") || (decide (p.refoldSource = cs "long") &&
      ((!lines.isEmpty && decide ((lines.headD []).length + name.length + 2 > maxlen)) || (lines.drop 1).any fun x => decide (x.length > maxlen)))
    let refold := if !refold then (if !p.utf8 then !isAscii value else if refoldBinary then surrogates value else refold) else refold
    if refold then p.refold name lines.flatten
    else .ok (name ++ cs ": " ++ join p.linesep lines ++ p.linesep)

/-- The lines of a text: none has a CR or LF inside, and each but the last is ended by LF, by CR LF, or by a CR
with no LF behind it. -/
inductive Lines : T → List T → Prop
  | last {l : T} : (∀ c ∈ l, c ≠ 10 ∧ c ≠ 13) → Lines l [l]
  | more {l e r : T} {ls : List T} : (∀ c ∈ l, c ≠ 10 ∧ c ≠ 13) → (e = [10] ∨ e = [13, 10] ∨ (e = [13] ∧ ∀ r', r ≠ 10 :: r')) → Lines r ls → Lines (l ++ e ++ r) (l :: ls)
/-- The limit for a line: none or 0 is no limit, which is sys.maxsize -/
def limit : Option Nat → Nat | some (n + 1) => n + 1 | _ => 9223372036854775807
/-- When the text is folded anew -/
def Refold (p : Pol) (name value first : T) (others : List T) (binary : Bool) : Prop :=
  p.refoldSource = cs "all" ∨
  (p.refoldSource = cs "long" ∧ (limit p.maxLen < name.length + 2 + first.length ∨ ∃ l ∈ others, limit p.maxLen < l.length)) ∨
  (p.utf8 = false ∧ ∃ c ∈ value, 128 ≤ c) ∨ (p.utf8 = true ∧ binary = true ∧ ∃ c ∈ value, 0xD800 ≤ c ∧ c ≤ 0xDFFF)
/-- **`_fold(name, value, refold_binary)`**: every text has its lines in one way only. If it is to be folded anew, the
answer is that of the header made of the name and the lines without their ends; else the name, a colon and a
space, and each line with the linesep of the policy as its end. An object with a name folds itself. -/
def FoldSpec (F : Pol → T → Value → Bool → Except V T) : Prop :=
  (∀ p name r b, F p name (.header r) b = r) ∧
  ∀ p name v b, ∃ first others, Lines v (first :: others) ∧ (∀ ls, Lines v ls → ls = first :: others) ∧
    (Refold p name v first others b → F p name (.text v) b = p.refold name (first :: others).flatten) ∧
    (¬Refold p name v first others b → F p name (.text v) b = .ok (name ++ [58, 32] ++ (first :: others).flatMap (· ++ p.linesep)))

theorem split_ne (v : T) : splitL v ≠ [] := by
  fun_induction splitL v <;> simp
  rename_i c r _ _ _ _
  unfold onHead; split <;> simp
theorem split_lines (v : T) : Lines v (splitL v) := by
  fun_induction splitL v with
  | case1 => exact .last (by simp)
  | case2 r ih => exact .more (l := []) (e := [10]) (by simp) (.inl rfl) ih
  | case3 r ih => exact .more (l := []) (e := [13, 10]) (by simp) (.inr (.inl rfl)) ih
  | case4 r h ih => exact .more (l := []) (e := [13]) (by simp) (.inr (.inr ⟨rfl, fun r' e => h r' e⟩)) ih
  | case5 c r h1 h2 h3 ih =>
    have hc : c ≠ 10 ∧ c ≠ 13 := ⟨fun e => h1 e, fun e => h3 e⟩
    generalize splitL r = ls at ih
    cases ih with
    | last h => exact .last (by intro x hx; exact (List.mem_cons.1 hx).elim (fun e => e ▸ hc) (h x))
    | @more l e r ls h4 h5 h6 => exact .more (l := c :: l) (by intro x hx; exact (List.mem_cons.1 hx).elim (fun e => e ▸ hc) (h4 x)) h5 h6
theorem split_plain (l r : T) (h : ∀ c ∈ l, c ≠ 10 ∧ c ≠ 13) : splitL (l ++ r) = match splitL r with | [] => [] | x :: s => (l ++ x) :: s := by
  induction l with
  | nil => have := split_ne r; cases e : splitL r with | nil => exact absurd e this | cons x s => exact e
  | cons c l ih =>
    have hc := h c (by simp)
    rw [List.cons_append, splitL.eq_5 _ _ hc.1 (fun _ e _ => hc.2 e) hc.2, ih fun x hx => h x (by simp [hx])]
    have := split_ne r; cases e : splitL r with | nil => exact absurd e this | cons x s => rfl
theorem lines_split {v : T} {ls : List T} (h : Lines v ls) : ls = splitL v := by
  induction h with
  | @last l h => have := split_plain l [] h; rw [List.append_nil] at this; rw [this]; simp [splitL]
  | @more l e r ls h1 h2 _ ih =>
    rw [List.append_assoc, split_plain l _ h1]
    have : splitL (e ++ r) = [] :: splitL r := by
      rcases h2 with rfl | rfl | ⟨rfl, h⟩
      · rfl
      · rfl
      · exact splitL.eq_4 r fun r' e => h r' e
    rw [this, ← ih]; simp
theorem join_eq (sep : T) (l : List T) (h : l ≠ []) : join sep l ++ sep = l.flatMap (· ++ sep) := by
  induction l with
  | nil => exact absurd rfl h
  | cons a l ih =>
    cases l with
    | nil => simp [join]
    | cons b l => rw [List.flatMap_cons, ← ih (by simp)]; simp [join]

theorem fold_spec : FoldSpec fold := by
  refine ⟨fun _ _ _ _ => rfl, fun p name v b => ?_⟩
  obtain ⟨first, others, e⟩ := List.exists_cons_of_ne_nil (split_ne v)
  refine ⟨first, others, e ▸ split_lines v, fun ls h => (lines_split h).trans e, ?_⟩
  have hm : (match p.maxLen with | none => 2 ^ 63 - 1 | some n => if n = 0 then 2 ^ 63 - 1 else n) = limit p.maxLen := by
    cases p.maxLen with | none => rfl | some n => cases n <;> rfl
  have hr : ∀ x : Bool, x = (decide (p.refoldSource = cs "all") || (decide (p.refoldSource = cs "long") &&
      (decide (first.length + name.length + 2 > limit p.maxLen) || others.any fun x => decide (x.length > limit p.maxLen)))) →
      ((if !x then (if !p.utf8 then !isAscii v else if b then surrogates v else x) else x) = true ↔ Refold p name v first others b) := by
    intro x hx
    have h1 : x = true ↔ p.refoldSource = cs "all" ∨ (p.refoldSource = cs "long" ∧ (limit p.maxLen < name.length + 2 + first.length ∨ ∃ l ∈ others, limit p.maxLen < l.length)) := by
      rw [hx]; simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true]
      rw [show (limit p.maxLen < name.length + 2 + first.length) ↔ first.length + name.length + 2 > limit p.maxLen by omega]
    have h2 : (!isAscii v) = true ↔ ∃ c ∈ v, 128 ≤ c := by simp [isAscii]
    have h3 : surrogates v = true ↔ ∃ c ∈ v, 0xD800 ≤ c ∧ c ≤ 0xDFFF := by simp [surrogates]
    unfold Refold
    rw [← or_assoc, ← h1, ← h2, ← h3]
    cases x <;> cases p.utf8 <;> cases b <;> simp
  constructor
  · intro h; unfold fold; dsimp only; rw [e, hm]; exact if_pos ((hr _ rfl).2 h)
  · intro h; unfold fold; dsimp only; rw [e, hm]; refine (if_neg (fun h2 => h ((hr _ rfl).1 h2))).trans ?_; rw [List.append_assoc, join_eq _ _ (by simp)]; rfl

namespace Wrong

def p0 : Pol := ⟨cs "long", some 5, [13, 10], true, fun _ t => .ok (0 :: t)⟩
/-- The name is not counted for the first line. -/
def fName (p : Pol) (name : T) (v : Value) (b : Bool) : Except V T := match v with
  | .text t => if p.refoldSource = cs "long" ∧ (splitL t).all (fun l => decide (l.length ≤ limit p.maxLen)) = true then fold { p with maxLen := none } name v b else fold p name v b
  | v => fold p name v b
/-- The lines are joined again with a space when the text is folded anew. -/
def fJoin (p : Pol) (name : T) (v : Value) (b : Bool) : Except V T := match v with
  | .text t => fold { p with refold := fun n _ => p.refold n (join [32] (splitL t)) } name v b
  | v => fold p name v b
/-- A line that is as long as the limit is too long. -/
def fLimit (p : Pol) (name : T) (v : Value) (b : Bool) : Except V T := fold { p with maxLen := p.maxLen.map (· - 1) } name v b
/-- Other letters than ASCII are folded anew under utf8 too. -/
def fUtf8 (p : Pol) (name : T) (v : Value) (b : Bool) : Except V T := fold { p with utf8 := false } name v b
/-- CR LF is two ends of lines. -/
def fCrLf (p : Pol) (name : T) (v : Value) (b : Bool) : Except V T := match v with
  | .text t => fold p name (.text (t.flatMap fun c => if c = 13 then [10] else [c])) b
  | v => fold p name v b
theorem no (F : Pol → T → Value → Bool → Except V T) (p : Pol) (name v : T) (b : Bool) (h : (F p name (.text v) b).toOption ≠ (fold p name (.text v) b).toOption) : ¬FoldSpec F := fun hF => h (by
  obtain ⟨f, o, h1, _, h3, h4⟩ := hF.2 p name v b
  obtain ⟨f', o', _, k2, k3, k4⟩ := fold_spec.2 p name v b
  have := k2 _ h1
  injection this with e1 e2; subst e1 e2
  by_cases c : Refold p name v f o b
  · rw [h3 c, k3 c]
  · rw [h4 c, k4 c])
theorem not_fName : ¬FoldSpec fName := no _ p0 (cs "ab") (cs "cde") false (by decide +kernel)
theorem not_fJoin : ¬FoldSpec fJoin := no _ { p0 with refoldSource := cs "all" } (cs "a") [98, 10, 99] false (by decide +kernel)
theorem not_fLimit : ¬FoldSpec fLimit := no _ p0 (cs "a") (cs "bc") false (by decide +kernel)
theorem not_fUtf8 : ¬FoldSpec fUtf8 := no _ p0 (cs "a") [233] false (by decide +kernel)
theorem not_fCrLf : ¬FoldSpec fCrLf := no _ p0 (cs "a") [98, 13, 10, 99] false (by decide +kernel)

end Wrong

def PolicyFoldValues : Prop := FoldSpec fold
theorem policyFoldValues : PolicyFoldValues := fold_spec

end PyLean.CoreLibs.ValMod.Pf
