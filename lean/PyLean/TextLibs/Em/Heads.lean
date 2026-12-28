import PyLean.TextLibs.Tb.World
import PyLean.CoreLibs.Cli.Steps

/-! `FeedParser._parse_headers` (Lib/email/feedparser.py:472-529) on actual lines, with the `header_source_parse` of Compat32 and EmailPolicy -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace PyLean.TextLibs.Em.Hd

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Tb (T)

/-- What the call does to the message and to the input, in order: `set_raw(name, value)`, a defect with its text, `set_unixfrom`, `unreadline` -/
inductive Ev
  | raw (name value : T)
  | defect (cls : String) (line : T)
  | unix (line : T)
  | unread (line : T)
  deriving DecidableEq, Repr
/-- How it ends -/
inductive End | done | raised (cls : String) (line : T) | assertion | index
  deriving DecidableEq, Repr
abbrev R := List Ev × End
def isWs (c : Nat) : Bool := c = 32 ∨ c = 9 ∨ c = 13 ∨ c = 10
def isNl (c : Nat) : Bool := c = 13 ∨ c = 10
/-- `header_source_parse(lines)` (Lib/email/_policybase.py:310-320, policy.py:124-135) for a first line with a colon -/
def source (first : T) (more : List T) : Ev :=
  .raw (first.takeWhile (· ≠ 58)) ((((((first.dropWhile (· ≠ 58)).drop 1 ++ more.flatten).dropWhile isWs).reverse.dropWhile isNl).reverse))
/-- `line[:-len(mo.group(0))]` with `(\r\n|\r|\n)\z` -/
def chop (l : T) : T := match l.reverse with
  | 10 :: 13 :: r => r.reverse
  | 13 :: r => r.reverse
  | 10 :: r => r.reverse
  | _ => l
def noName : String × T := ("InvalidHeaderDefect", cs "Missing header name.")
/-- `if lastheader: self._cur.set_raw(...)` -/
def flush : Option (T × List T) → List Ev
  | none => []
  | some (l, m) => [source l m]
/-- The loop: i is lineno, n is `len(lines)`, last the header line with its other lines, raises is `policy.raise_on_defect` -/
def loop (raises : Bool) (n : Nat) : Nat → List T → Option (T × List T) → R
  | _, [], last => (flush last, .done)
  | i, line :: r, last =>
    let app (a : List Ev) (x : R) : R := (a ++ x.1, x.2)
    let bad (a : List Ev) (c : String) (t : T) : R := if raises = true then (a, .raised c t) else app (a ++ [.defect c t]) (loop raises n (i + 1) r none)
    match line with
    | [] => ([], .index)
    | c :: rest =>
      if c = 32 ∨ c = 9 then
        match last with
        | none => bad [] "FirstHeaderLineIsContinuationDefect" line
        | some (l, m) => loop raises n (i + 1) r (some (l, m ++ [line]))
      else
        if (cs "From ").isPrefixOf line = true then
          if i = 0 then app (flush last ++ [.unix (chop line)]) (loop raises n (i + 1) r none)
          else if i = n - 1 then (flush last ++ [.unread line], .done)
          else bad (flush last) "MisplacedEnvelopeHeaderDefect" line
        else if 58 ∉ line then (flush last, .assertion)
        else if c = 58 then bad (flush last) noName.1 noName.2
        else app (flush last) (loop raises n (i + 1) r (some (line, [])))
def parseHeaders (raises : Bool) (lines : List T) : R := loop raises lines.length 0 lines none

/-! ### What it does -/
def cont (l : T) : Bool := match l with | c :: _ => c = 32 ∨ c = 9 | [] => false
/-- The lines, cut before each line that does not begin with a blank or tab: the lines before the first of these, and each of these with the ones after it -/
def cut (ls : List T) : List T × List (T × List T) := ls.foldr (fun l x => if cont l = true then (l :: x.1, x.2) else ([], (l, x.1) :: x.2)) ([], [])
def stray (l : T) : Ev := .defect "FirstHeaderLineIsContinuationDefect" l
/-- What one of these says: its first line l is first in all, last in all, or neither -/
def block (first last : Bool) (l : T) (more : List T) : List Ev :=
  if (cs "From ").isPrefixOf l = true then
    (if first = true then .unix (chop l) else if last = true then .unread l else .defect "MisplacedEnvelopeHeaderDefect" l) :: more.map stray
  else if l.head? = some 58 then .defect noName.1 noName.2 :: more.map stray
  else [source l more]
/-- All of them; `first` holds for the first only if no line is before it. -/
def blocks : Bool → List (T × List T) → List Ev
  | _, [] => []
  | first, (l, m) :: r => block first (m = [] ∧ r = []) l m ++ blocks false r
def isDefect : Ev → Bool | .defect .. => true | _ => false
/-- With raise_on_defect: up to the first defect, which is raised -/
def upTo (raises : Bool) (l : List Ev) : R := if raises = true then
    (l.takeWhile fun e => !isDefect e, match l.find? isDefect with | some (.defect c t) => .raised c t | _ => .done) else (l, .done)
/-- What the caller promises (:236-248, headerRE): no line is empty, and each has a colon, or begins with a blank or tab, or with `From `. -/
def Promised (l : T) : Prop := l ≠ [] ∧ (58 ∈ l ∨ cont l = true ∨ (cs "From ").isPrefixOf l = true)
instance (l : T) : Decidable (Promised l) := by unfold Promised; infer_instance
abbrev Fn := Bool → List T → R
/-- `_parse_headers(lines)` for lines as the parser gives them. Each line that does not begin with a blank or tab, with the lines after it that do, is one header: the name is the text before the first colon, the value all text after it without blanks, tabs, CR and LF at the left and without CR and LF at the right. Exceptions: a line with `From ` is the unix-from line of the message, without its line end, if it is the first line; if it is the last, it goes back to the input; else it is a MisplacedEnvelopeHeaderDefect. A line that begins with a colon is an InvalidHeaderDefect. A line with a blank or tab after one of these, or before all, is a FirstHeaderLineIsContinuationDefect. All in the order of the lines. If the policy raises defects, the first is raised and what was before it is done. -/
def HeadersLaw (f : Fn) : Prop := ∀ raises lines, (∀ l ∈ lines, Promised l) →
  f raises lines = upTo raises ((cut lines).1.map stray ++ blocks ((cut lines).1 = []) (cut lines).2)

theorem upTo_app (raises : Bool) (a b : List Ev) (h : a.all (fun e => !isDefect e) = true) : upTo raises (a ++ b) = (a ++ (upTo raises b).1, (upTo raises b).2) := by
  unfold upTo; cases raises
  · rfl
  · have h' : ∀ e ∈ a, (!isDefect e) = true := by simpa using h
    have f : a.find? isDefect = none := List.find?_eq_none.2 fun e he => by simpa using h' e he
    simp only [if_true]; rw [List.takeWhile_append_of_pos h', List.find?_append, f]; rfl
theorem upTo_bad (raises : Bool) (c : String) (t : T) (b : List Ev) : upTo raises (.defect c t :: b) = if raises = true then ([], .raised c t) else (.defect c t :: b, .done) := by
  unfold upTo; cases raises
  · rfl
  · simp only [if_true, List.find?_cons, List.takeWhile_cons]; rfl
theorem flush_clean (last : Option (T × List T)) : (flush last).all (fun e => !isDefect e) = true := by cases last <;> rfl
/-- What the rest says while a header is open, or not -/
def restEv (first : Bool) (last : Option (T × List T)) (ls : List T) : List Ev := match last with
  | none => (cut ls).1.map stray ++ blocks (first = true ∧ (cut ls).1 = []) (cut ls).2
  | some (l, m) => source l (m ++ (cut ls).1) :: blocks false (cut ls).2
theorem cut_nil_iff (ls : List T) : ((cut ls).1 = [] ∧ (cut ls).2 = []) ↔ ls = [] := by
  cases ls with
  | nil => simp [cut]
  | cons l r => simp only [cut, List.foldr_cons]; split <;> simp
theorem loop_ok (raises : Bool) (n : Nat) : ∀ (ls : List T) (i : Nat) (last : Option (T × List T)), (∀ l ∈ ls, Promised l) → i + ls.length = n → (i = 0 → last = none) →
    loop raises n i ls last = upTo raises (restEv (i = 0) last ls)
  | [], i, last, _, _, _ => by
    cases last with
    | none => unfold loop restEv upTo; cases raises <;> rfl
    | some x => obtain ⟨l, m⟩ := x; unfold loop restEv upTo; cases raises <;> simp [flush, cut, blocks, isDefect, source]
  | line :: r, i, last, hp, hn, h0 => by
    have p := hp line (.head _)
    have pr : ∀ l ∈ r, Promised l := fun l hl => hp l (.tail _ hl)
    have ih := fun last (h : i + 1 = 0 → last = none) => loop_ok raises n r (i + 1) last pr (by simp only [List.length_cons] at hn; omega) h
    have i1 : decide (i + 1 = 0) = false := by simp
    cases line with
    | nil => exact absurd rfl p.1
    | cons c rest =>
      unfold loop; dsimp only
      by_cases hc : c = 32 ∨ c = 9
      · rw [if_pos hc]
        have cc : cont (c :: rest) = true := by simpa [cont] using hc
        have cu : cut ((c :: rest) :: r) = ((c :: rest) :: (cut r).1, (cut r).2) := by simp only [cut, List.foldr_cons]; rw [if_pos cc]
        cases last with
        | none =>
          have e : restEv (i = 0) none ((c :: rest) :: r) = stray (c :: rest) :: restEv (decide (i + 1 = 0)) none r := by unfold restEv; rw [cu, i1]; simp
          rw [e]; unfold stray; rw [upTo_bad, ih none fun _ => rfl]; dsimp only
          cases raises <;> simp [upTo]
        | some x =>
          obtain ⟨l, m⟩ := x
          dsimp only; rw [ih _ (by simp)]; unfold restEv; rw [cu]; simp [List.append_assoc]
      · rw [if_neg hc]
        have cc : cont (c :: rest) = false := by simpa [cont] using hc
        have cu : cut ((c :: rest) :: r) = ([], (c :: rest, (cut r).1) :: (cut r).2) := by simp only [cut, List.foldr_cons]; rw [if_neg (by rw [cc]; decide)]
        have lst : ((cut r).1 = [] ∧ (cut r).2 = []) ↔ i = n - 1 := by
          rw [cut_nil_iff]; simp only [List.length_cons] at hn
          constructor
          · intro h; subst h; simp only [List.length_nil] at hn; omega
          · intro h; exact List.length_eq_zero_iff.1 (by omega)
        -- an open header is written first
        have fl : restEv (i = 0) last ((c :: rest) :: r) = flush last ++ (block (i = 0) ((cut r).1 = [] ∧ (cut r).2 = []) (c :: rest) (cut r).1 ++ blocks false (cut r).2) := by
          unfold restEv; rw [cu]
          cases last with
          | none => simp [flush, blocks]
          | some x =>
            have : i ≠ 0 := fun h => by cases h0 h
            obtain ⟨l, m⟩ := x; simp [flush, blocks, this]
        rw [fl, upTo_app _ _ _ (flush_clean last)]
        have no : restEv (decide (i + 1 = 0)) none r = (cut r).1.map stray ++ blocks false (cut r).2 := by unfold restEv; rw [i1]; simp
        by_cases hf : (cs "From ").isPrefixOf (c :: rest) = true
        · rw [if_pos hf]; unfold block; rw [if_pos hf]
          by_cases hi : i = 0
          · rw [if_pos hi, ih none fun _ => rfl, no, if_pos (by simpa using hi)]
            have := upTo_app raises [.unix (chop (c :: rest))] ((cut r).1.map stray ++ blocks false (cut r).2) rfl
            rw [List.cons_append, ← List.singleton_append (l := _ ++ _), this]; simp
          · rw [if_neg hi, if_neg (show ¬ decide (i = 0) = true by simpa using hi)]
            by_cases hl : i = n - 1
            · have l' := lst.2 hl
              rw [if_pos hl, if_pos (by simpa using l'), l'.1, l'.2]
              have := upTo_app raises [.unread (c :: rest)] [] rfl
              simp only [List.map_nil, blocks, List.append_nil] at this ⊢; rw [this]; unfold upTo; cases raises <;> simp
            · rw [if_neg hl, if_neg (show ¬ decide ((cut r).1 = [] ∧ (cut r).2 = []) = true by simpa using fun a b => hl (lst.1 ⟨a, b⟩)), List.cons_append, upTo_bad, ih none fun _ => rfl, no]
              cases raises <;> simp [upTo]
        · rw [if_neg hf]; unfold block; rw [if_neg hf]
          have col : 58 ∈ c :: rest := by
            rcases p.2 with h | h | h
            · exact h
            · rw [cc] at h; cases h
            · exact absurd h hf
          rw [if_neg (not_not_intro col)]
          by_cases h5 : c = 58
          · rw [if_pos h5, if_pos (show (c :: rest).head? = some 58 by rw [h5]; rfl), List.cons_append, upTo_bad, ih none fun _ => rfl, no]
            cases raises <;> simp [upTo]
          · rw [if_neg h5, if_neg (show ¬ (c :: rest).head? = some 58 by simpa using h5), ih _ (by simp)]
            unfold restEv; simp
theorem headersLaw_proven : HeadersLaw parseHeaders := by
  intro raises lines h
  unfold parseHeaders; rw [loop_ok raises lines.length lines 0 none h (by simp) fun _ => rfl]; unfold restEv; simp

/-! ### Wrong functions -/
def hA : T := cs "a: 1\n"
/-- a line that goes on is joined to the header before a misplaced From line -/
theorem heads_wrong1 : ¬ HeadersLaw fun ra ls => parseHeaders ra (ls.filter fun l => !(cs "From ").isPrefixOf l) := fun H => by
  have := H false [cs "From x\n", hA] (by decide); revert this; decide
/-- blanks at the right of the value are taken off too -/
theorem heads_wrong2 : ¬ HeadersLaw fun ra ls => ((parseHeaders ra ls).1.map (fun e => match e with | .raw n v => .raw n ((v.reverse.dropWhile isWs).reverse) | e => e), (parseHeaders ra ls).2) := fun H => by
  have := H false [cs "a: 1 \n"] (by decide); revert this; decide
/-- a last line From is a defect and not given back -/
theorem heads_wrong3 : ¬ HeadersLaw fun ra ls => ((parseHeaders ra ls).1.map (fun e => match e with | .unread l => .defect "MisplacedEnvelopeHeaderDefect" l | e => e), (parseHeaders ra ls).2) := fun H => by
  have := H false [hA, cs "From x\n"] (by decide); revert this; decide
/-- a line that goes on after a refused line belongs to the header before it -/
theorem heads_wrong4 : ¬ HeadersLaw fun ra ls => parseHeaders ra (ls.filter fun l => l.head? ≠ some 58) := fun H => by
  have := H false [hA, cs ": x\n", cs " y\n"] (by decide); revert this; decide
/-- the line breaks inside a value are taken out -/
theorem heads_wrong5 : ¬ HeadersLaw fun ra ls => ((parseHeaders ra ls).1.map (fun e => match e with | .raw n v => .raw n (v.filter fun c => !isNl c) | e => e), (parseHeaders ra ls).2) := fun H => by
  have := H false [hA, cs " 2\n"] (by decide); revert this; decide
def HeadersLawHere : Prop := HeadersLaw parseHeaders
end PyLean.TextLibs.Em.Hd
