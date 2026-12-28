import PyLean.TextLibs.EmailMime
import PyLean.TextLibs.EmailAngle2

/-! `get_qcontent`, `get_dtext`, `get_no_fold_literal`, `get_section` and `parse_mime_version` of Lib/email/_header_value_parser.py: token, rest, defects and exceptions for every text -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace PyLean.TextLibs.Email

open PyLean.UnicodeObj

/-! ### Text up to an end character, with quoted pairs -/
/-- A character as it stands, or a backslash and a character -/
inductive Pr | c (x : Nat) | q (x : Nat)
  deriving DecidableEq, Repr
def Pr.val : Pr → Nat | .c x => x | .q x => x
def Pr.text : Pr → Str | .c x => [x] | .q x => [92, x]
def prText (l : List Pr) : Str := l.flatMap Pr.text
/-- What stands between a text and the characters in `ends`: a plain character is no backslash, no blank or tab and no end; a quoted one is no blank or tab. -/
def PrOk (ends : Nat → Bool) : Pr → Prop
  | .c x => x ≠ 92 ∧ isWsp x = false ∧ ends x = false
  | .q x => isWsp x = false
/-- v is the characters l, a backslash that nothing follows in the word (lone), and the rest r, which begins where a blank, a tab or an end character stands first. -/
structure Reads (ends : Nat → Bool) (v : Str) (l : List Pr) (lone : Bool) (r : Str) : Prop where
  text : v = prText l ++ (if lone = true then [92] else []) ++ r
  ok : ∀ p ∈ l, PrOk ends p
  stop : r = [] ∨ headIs isWsp r = true ∨ (lone = false ∧ headIs ends r = true)
theorem reads_ex (ends : Nat → Bool) (h92 : ends 92 = false) : ∀ (n : Nat) (v : Str), v.length ≤ n → ∃ l lone r, Reads ends v l lone r
  | _, [], _ => ⟨[], false, [], rfl, by simp, .inl rfl⟩
  | n + 1, x :: t, hn => by
    by_cases hw : isWsp x = true
    · exact ⟨[], false, x :: t, rfl, by simp, .inr (.inl hw)⟩
    · by_cases he : ends x = true
      · exact ⟨[], false, x :: t, rfl, by simp, .inr (.inr ⟨rfl, he⟩)⟩
      · by_cases hb : x = 92
        · subst hb
          cases t with
          | nil => exact ⟨[], true, [], rfl, by simp, .inl rfl⟩
          | cons y t =>
            by_cases hy : isWsp y = true
            · exact ⟨[], true, y :: t, rfl, by simp, .inr (.inl hy)⟩
            · obtain ⟨l, lone, r, a, b, c⟩ := reads_ex ends h92 n t (by simp only [List.length_cons] at hn; omega)
              exact ⟨.q y :: l, lone, r, by rw [a]; simp [prText, Pr.text], fun p hp => by
                rcases List.mem_cons.1 hp with rfl | hp
                · simpa [PrOk] using hy
                · exact b p hp, c⟩
        · obtain ⟨l, lone, r, a, b, c⟩ := reads_ex ends h92 n t (by simp only [List.length_cons] at hn; omega)
          exact ⟨.c x :: l, lone, r, by rw [a]; simp [prText, Pr.text], fun p hp => by
            rcases List.mem_cons.1 hp with rfl | hp
            · exact ⟨hb, by simpa using hw, by simpa using he⟩
            · exact b p hp, c⟩
  | 0, _ :: _, h => by simp at h
theorem loop_reads (ends : Nat → Bool) (h92 : ends 92 = false) (tail : Str) (ht : tail = [] ∨ tail = [92] ∨ headIs ends tail = true) : ∀ (l : List Pr) (qp : Bool) (acc : Str), (∀ p ∈ l, PrOk ends p) →
    ptextLoop ends (prText l ++ tail) false qp acc = (acc ++ l.map Pr.val, if headIs ends tail = true then some tail else none, qp || l.contains (.q 92))
  | [], qp, acc, _ => by
    rcases ht with rfl | rfl | h
    · simp [prText, ptextLoop, headIs]
    · simp [prText, ptextLoop, headIs, h92]
    · cases tail with
      | nil => simp [headIs] at h
      | cons x t =>
        have hx : ends x = true := h
        have : x ≠ 92 := fun e => by rw [e, h92] at hx; cases hx
        simp [prText, ptextLoop, headIs, hx, this]
  | .c x :: l, qp, acc, h => by
    obtain ⟨a, b, c⟩ := h (.c x) (.head _)
    have ih := loop_reads ends h92 tail ht l qp (acc ++ [x]) fun p hp => h p (.tail _ hp)
    show ptextLoop ends (x :: (prText l ++ tail)) false qp acc = _
    unfold ptextLoop; simp only [beq_iff_eq, a, c, if_false, Bool.false_eq_true]; rw [ih]; simp [Pr.val]
  | .q x :: l, qp, acc, h => by
    have ih := fun qp => loop_reads ends h92 tail ht l qp (acc ++ [x]) fun p hp => h p (.tail _ hp)
    show ptextLoop ends (92 :: x :: (prText l ++ tail)) false qp acc = _
    unfold ptextLoop; simp only [beq_self_eq_true, if_true, Bool.false_eq_true, if_false]
    unfold ptextLoop
    by_cases e : x = 92
    · subst e; simp only [beq_self_eq_true, if_true, h92, Bool.false_eq_true, if_false]; rw [ih]; simp [Pr.val]
    · simp only [beq_iff_eq, e, if_true, if_false]; rw [ih]; simp [Pr.val, Ne.symm e]
theorem pr_nowsp {ends : Nat → Bool} {l : List Pr} (h : ∀ p ∈ l, PrOk ends p) : ∀ x ∈ prText l, isWsp x = false := by
  intro x hx
  obtain ⟨p, hp, hx⟩ := List.mem_flatMap.1 hx
  cases p with
  | c y => cases List.mem_singleton.1 hx; exact (h _ hp).2.1
  | q y => rcases List.mem_cons.1 hx with rfl | hx
           · decide
           · cases List.mem_singleton.1 hx; exact h _ hp
/-- `_get_ptext_to_endchars` for every text -/
theorem ptext_reads (ends : Nat → Bool) (h92 : ends 92 = false) {v : Str} {l : List Pr} {lone : Bool} {r : Str} (R : Reads ends v l lone r) (hw : headIs isWsp v = false) :
    getPtextToEndchars v ends = .ok (l.map Pr.val, r, l.contains (.q 92)) := by
  obtain ⟨a, b, c⟩ := R
  by_cases hv : v = []
  · subst hv
    have e := List.append_eq_nil_iff.1 a.symm
    have e1 := List.append_eq_nil_iff.1 e.1
    have : l = [] := by cases l with
      | nil => rfl
      | cons p l => cases p <;> simp [prText, Pr.text] at e1
    subst this; rw [e.2]; rfl
  · have nw : ∀ x ∈ prText l ++ (if lone = true then [92] else []), (!isWsp x) = true := fun x hx => by
      rcases List.mem_append.1 hx with h | h
      · rw [pr_nowsp b x h]; rfl
      · split at h
        · cases List.mem_singleton.1 h; decide
        · cases h
    have sp : wspSplit v = (prText l ++ (if lone = true then [92] else []) ++ (wspSplit r).1, (wspSplit r).2) := by
      unfold wspSplit; rw [a, List.takeWhile_append_of_pos nw, List.dropWhile_append_of_pos nw]
    have ne : (wspSplit v).1.isEmpty = false := by
      cases v with
      | nil => exact absurd rfl hv
      | cons x t => have : isWsp x = false := hw
                    unfold wspSplit; simp [List.takeWhile_cons, this]
    have re : (wspSplit r).1 ++ (wspSplit r).2 = r := List.takeWhile_append_dropWhile
    have lp : ptextLoop ends (wspSplit v).1 false false [] = (l.map Pr.val, if headIs ends (wspSplit r).1 = true then some (wspSplit r).1 else none, l.contains (.q 92)) := by
      rw [sp]; dsimp only; rw [List.append_assoc]
      have sl := loop_reads ends h92 ((if lone = true then [92] else []) ++ (wspSplit r).1) ?_ l false [] b
      · rw [sl]; cases lone
        · simp
        · rcases c with c | c | ⟨c, _⟩
          · subst c; simp [wspSplit, headIs, h92]
          · cases r with
            | nil => cases c
            | cons x t => have : isWsp x = true := c
                          simp [wspSplit, List.takeWhile_cons, this, headIs, h92]
          · cases c
      · rcases c with c | c | ⟨c, d⟩
        · subst c; cases lone <;> simp [wspSplit]
        · cases r with
          | nil => cases c
          | cons x t => have : isWsp x = true := c
                        cases lone <;> simp [wspSplit, List.takeWhile_cons, this]
        · subst c
          cases r with
          | nil => cases d
          | cons x t => have hx : ends x = true := d
                        by_cases q : isWsp x = true
                        · simp [wspSplit, List.takeWhile_cons, q]
                        · refine .inr (.inr ?_); simp [wspSplit, List.takeWhile_cons, q, headIs, hx]
    unfold getPtextToEndchars
    have : v.isEmpty = false := by cases v; exact absurd rfl hv; rfl
    rw [this]; simp only [Bool.false_eq_true, if_false]
    rw [show wspSplit v = ((wspSplit v).1, (wspSplit v).2) from rfl]; dsimp only
    rw [ne]; simp only [Bool.false_eq_true, if_false]
    rw [lp]; dsimp only
    have e2 : (wspSplit v).2 = (wspSplit r).2 := by rw [sp]
    rw [e2]
    show Except.ok _ = _
    congr 2; congr 1
    by_cases hh : headIs ends (wspSplit r).1 = true
    · rw [if_pos hh]; exact re
    · rw [if_neg hh]
      have : (wspSplit r).1 = [] := by
        cases r with
        | nil => rfl
        | cons x t =>
          by_cases q : isWsp x = true
          · simp [wspSplit, List.takeWhile_cons, q]
          · rcases c with c | c | ⟨_, d⟩
            · cases c
            · exact absurd c q
            · exact absurd (by simp only [wspSplit, List.takeWhile_cons, q]; exact d) hh
      rw [this] at re; simpa using re
theorem ptext_wsp {v : Str} (ends : Nat → Bool) (h : headIs isWsp v = true) : getPtextToEndchars v ends = .error unboundPos := by
  cases v with
  | nil => cases h
  | cons x t => have : isWsp x = true := h
                simp [getPtextToEndchars, wspSplit, List.takeWhile_cons, this]; rfl

/-- The defects of a text: its characters up to the blank and DEL, all in one defect, and surrogates -/
def textDefects (s : Str) : List Defect :=
  (if s.filter isNonPrintable = [] then [] else [nonPrintableDefect (s.filter isNonPrintable)]) ++ (if (∃ c ∈ s, isSurrogate c = true) then [undecodableDefect] else [])
theorem validate_eq (s : Str) (ds : List Defect) : validateXtext (.term .val s "ptext" ds) = .term .val s "ptext" (ds ++ textDefects s) := by
  unfold validateXtext textDefects
  have e1 : nonPrintables s = s.filter isNonPrintable := rfl
  have e2 : hasSurrogates s = s.any isSurrogate := rfl
  dsimp only; rw [e1, e2]
  by_cases a : s.filter isNonPrintable = [] <;> by_cases b : ∃ c ∈ s, isSurrogate c = true
  · rw [if_pos a, if_pos b, if_pos (by simpa using b), if_pos (by rw [a]; rfl)]; rfl
  · rw [if_pos a, if_neg b, if_neg (by simpa using b), if_pos (by rw [a]; rfl)]; simp
  · rw [if_neg a, if_pos b, if_pos (by simpa using b), if_neg (by simpa [List.isEmpty_iff] using a)]; simp [undecodableDefect]
  · rw [if_neg a, if_neg b, if_neg (by simpa using b), if_neg (by simpa [List.isEmpty_iff] using a)]; simp
def isDq (c : Nat) : Bool := c == 34
def isBr (c : Nat) : Bool := c == 91 || c == 93
abbrev Get := Str → EPy (Tok × Str)
/-- `get_qcontent(v)`: the text up to the first blank, tab or `"` that no backslash stands before (a quoted blank ends it too). The token is a ValueTerminal of type ptext with the characters without the backslashes of the quoted pairs, and the defects of this text. A backslash before the end or a blank is lost. A v that begins with a blank or tab is an UnboundLocalError. -/
def QcontentLaw (f : Get) : Prop :=
  (∀ v, headIs isWsp v = true → f v = .error unboundPos) ∧
  (∀ v, headIs isWsp v = false → (∃ l lone r, Reads isDq v l lone r) ∧ ∀ l lone r, Reads isDq v l lone r → f v = .ok (.term .val (l.map Pr.val) "ptext" (textDefects (l.map Pr.val)), r))
theorem qcontentLaw_proven : QcontentLaw getQcontent := by
  refine ⟨fun v h => ?_, fun v h => ⟨reads_ex _ rfl _ v (Nat.le_refl _), fun l lone r R => ?_⟩⟩
  · unfold getQcontent; rw [show (fun c => c == 34) = isDq from rfl, ptext_wsp _ h]; rfl
  · unfold getQcontent; rw [show (fun c => c == 34) = isDq from rfl, ptext_reads isDq rfl R h]
    show Except.ok (validateXtext (.term .val _ "ptext" []), r) = _; rw [validate_eq]; rfl
def qpDefect : Defect := obsoleteHeader (S "quoted printable found in domain-literal")
def dtextTok (l : List Pr) : Tok := .term .val (l.map Pr.val) "ptext" ((if Pr.q 92 ∈ l then [qpDefect] else []) ++ textDefects (l.map Pr.val))
/-- `get_dtext(v)`: the same with `[` and `]` as ends. The ObsoleteHeaderDefect for quoted pairs is there exactly if one of them is `\\\\`, not for others; it comes before the defects of the text. -/
def DtextLaw (f : Get) : Prop :=
  (∀ v, headIs isWsp v = true → f v = .error unboundPos) ∧
  (∀ v, headIs isWsp v = false → (∃ l lone r, Reads isBr v l lone r) ∧ ∀ l lone r, Reads isBr v l lone r → f v = .ok (dtextTok l, r))
theorem dtextLaw_proven : DtextLaw getDtext := by
  refine ⟨fun v h => ?_, fun v h => ⟨reads_ex _ rfl _ v (Nat.le_refl _), fun l lone r R => ?_⟩⟩
  · unfold getDtext; rw [show (fun c => c == 91 || c == 93) = isBr from rfl, ptext_wsp _ h]; rfl
  · unfold getDtext; rw [show (fun c => c == 91 || c == 93) = isBr from rfl, ptext_reads isBr rfl R h]
    unfold dtextTok
    by_cases q : Pr.q 92 ∈ l
    · have : l.contains (Pr.q 92) = true := by simpa using q
      simp only [this, bind, Except.bind, if_true, if_pos q]
      show Except.ok (validateXtext (.term .val _ "ptext" ([] ++ [qpDefect])), r) = _; rw [validate_eq]; rfl
    · have : l.contains (Pr.q 92) = false := by simpa using q
      simp only [this, bind, Except.bind, Bool.false_eq_true, if_false, if_neg q]
      show Except.ok (validateXtext (.term .val _ "ptext" []), r) = _; rw [validate_eq]
/-- `get_no_fold_literal(v)`: `[`, a dtext and `]` are the three elements of the NoFoldLiteral, and the rest is what is behind it. Without `[` at the start, and without `]` behind the dtext, a HeaderParseError with the text from there. `[` and a blank is the UnboundLocalError of get_dtext. -/
def NoFoldLaw (f : Get) : Prop :=
  f [] = .error (.hpe (S "expected no-fold-literal but found ''")) ∧
  (∀ c v, c ≠ 91 → f (c :: v) = .error (.hpe (S "expected '[' at the start of no-fold-literal but found '" ++ c :: v ++ S "'"))) ∧
  (∀ v, headIs isWsp v = true → f (91 :: v) = .error unboundPos) ∧
  (∀ v l lone r, headIs isWsp v = false → Reads isBr v l lone r →
    f (91 :: v) = if headIs (· == 93) r = true then .ok (.node .noFoldLiteral "no-fold-literal" [VT [91] "no-fold-literal-start", dtextTok l, VT [93] "no-fold-literal-end"] [] [], r.drop 1)
      else .error (.hpe (S "expected ']' at the end of no-fold-literal but found '" ++ r ++ S "'")))
theorem noFoldLaw_proven : NoFoldLaw getNoFoldLiteral := by
  refine ⟨rfl, fun c v h => ?_, fun v h => ?_, fun v l lone r h R => ?_⟩
  · unfold getNoFoldLiteral; simp [h]; rfl
  · unfold getNoFoldLiteral; simp only [bne_self_eq_false, Bool.false_eq_true, if_false]; rw [dtextLaw_proven.1 v h]; rfl
  · unfold getNoFoldLiteral; simp only [bne_self_eq_false, Bool.false_eq_true, if_false]; rw [(dtextLaw_proven.2 v h).2 l lone r R]
    cases r with
    | nil => rfl
    | cons x t =>
      by_cases e : x = 93
      · subst e; rfl
      · rw [if_neg (by simpa [headIs] using e)]; simp only [bind, Except.bind]
        split
        · next h => cases h; exact absurd rfl e
        · rfl

/-! ### Numbers -/
/-- The number that ASCII digits write -/
def decVal : Str → Nat
  | [] => 0
  | c :: t => (c - 48) * 10 ^ t.length + decVal t
theorem fold_dec (s : Str) : ∀ a, s.foldl (fun a c => 10 * a + (c - 48)) a = a * 10 ^ s.length + decVal s := by
  induction s with
  | nil => simp [decVal]
  | cons c t ih => intro a; rw [List.foldl_cons, ih, decVal, List.length_cons, Nat.pow_succ, Nat.add_mul, Nat.add_assoc]; congr 1; rw [Nat.mul_comm 10 a, Nat.mul_assoc, Nat.mul_comm 10]
def Ascii (s : Str) : Prop := s ≠ [] ∧ ∀ c ∈ s, 48 ≤ c ∧ c ≤ 57
theorem pyInt_ascii (maxd : Nat) {s : Str} (h : Ascii s) (hl : s.length ≤ 640) : pyInt maxd s = .ok (decVal s) := by
  have a : s.map (fun c => if c < 128 then c else if toDecimalDigit c ≥ 0 then 48 + (toDecimalDigit c).toNat else 63) = s := by
    conv => rhs; rw [← List.map_id s]
    apply List.map_congr_left; intro c hc; have := h.2 c hc; rw [if_pos (by omega)]; rfl
  have b : s.takeWhile (fun c => decide (48 ≤ c) && decide (c ≤ 57)) = s := by
    have := List.takeWhile_append_of_pos (p := fun c => decide (48 ≤ c) && decide (c ≤ 57)) (l₁ := s) (l₂ := []) fun c hc => by have := h.2 c hc; simp [this]
    simpa using this
  unfold pyInt; simp only [a, b]
  rw [if_pos (by have := h.1; cases s; exact absurd rfl this; simp), if_neg (by simp; omega), fold_dec]; simp
def zeroDefect : Defect := invalidHeader (S "section number has an invalid leading 0")
/-- `get_section(v)`: `*` and all digits behind it (of any script, as str.isdigit() has them) are the two elements of the Section, and its number is int() of the digits: for ASCII digits, up to 640, the decimal number. A 0 before other digits is a defect. Without `*`, and without a digit behind it, a HeaderParseError with the text from there; what int() raises goes on. -/
def SectionLaw (f : Cfg → Get) : Prop := ∀ cfg,
  (∀ v, headIs (· == 42) v = false → f cfg v = .error (.hpe (S "Expected section but found " ++ v))) ∧
  (∀ v, headIs isDigit v = false → f cfg (42 :: v) = .error (.hpe (S "Expected section number but found " ++ v))) ∧
  (∀ ds r, ds ≠ [] → (∀ c ∈ ds, isDigit c = true) → headIs isDigit r = false →
    (∀ e, pyInt cfg.maxd ds = .error e → f cfg (42 :: (ds ++ r)) = .error e) ∧
    (∀ k, (pyInt cfg.maxd ds = .ok k ∨ (Ascii ds ∧ ds.length ≤ 640 ∧ k = decVal ds)) → f cfg (42 :: (ds ++ r)) =
      .ok (.node .section "section" [VT [42] "section-marker", VT ds "digits"] (if ds.head? = some 48 ∧ ds.length ≠ 1 then [zeroDefect] else []) [("number", .n k)], r)))
theorem take_run (p : Nat → Bool) {ds r : Str} (h : ∀ c ∈ ds, p c = true) (hr : headIs p r = false) : (ds ++ r).takeWhile p = ds := by
  rw [List.takeWhile_append_of_pos h]
  cases r with
  | nil => simp
  | cons x t => have : p x = false := hr
                simp [List.takeWhile_cons, this]
theorem sectionLaw_proven : SectionLaw getSection := by
  intro cfg
  refine ⟨fun v h => ?_, fun v h => ?_, fun ds r h1 h2 h3 => ?_⟩
  · unfold getSection
    split
    · cases h
    · rfl
  · unfold getSection; simp only [h, Bool.not_false, if_true]; rfl
  · obtain ⟨d, t, e⟩ : ∃ d t, ds = d :: t := by cases ds; exact absurd rfl h1; exact ⟨_, _, rfl⟩
    have hd : headIs isDigit (ds ++ r) = true := by rw [e]; exact h2 d (by rw [e]; exact .head _)
    have b : ∀ k, pyInt cfg.maxd ds = k → getSection cfg (42 :: (ds ++ r)) = k >>= fun k => .ok (.node .section "section" [VT [42] "section-marker", VT ds "digits"] (if ds.head? = some 48 ∧ ds.length ≠ 1 then [zeroDefect] else []) [("number", .n k)], r) := fun k hk => by
      unfold getSection; simp only [hd, Bool.not_true, Bool.false_eq_true, if_false, take_run isDigit h2 h3, List.drop_left, hk]
      cases k with
      | error e => rfl
      | ok k =>
        have : (ds.headD 0 == 48 && ds != [48]) = decide (ds.head? = some 48 ∧ ds.length ≠ 1) := by
          rw [e]; cases t <;> by_cases q : d = 48 <;> simp [q]
        rw [this]; by_cases q : ds.head? = some 48 ∧ ds.length ≠ 1
        · rw [if_pos q]; simp only [q, ne_eq, not_false_eq_true, and_self, decide_true, if_true]; rfl
        · rw [if_neg q, decide_eq_false q]; rfl
    refine ⟨fun e he => by rw [b _ he]; rfl, fun k hk => ?_⟩
    have : pyInt cfg.maxd ds = .ok k := by
      rcases hk with hk | ⟨a, l, rfl⟩
      · exact hk
      · exact pyInt_ascii _ a l
    rw [b _ this]; rfl

/-! ### Wrong functions -/
/-- What the comparisons below look at: the exception, the rest, the texts and defects of the elements and the defects -/
def view : EPy (Tok × Str) → Option EExc × Str × List (Str × List Defect) × List Defect
  | .error e => (some e, [], [], [])
  | .ok (t, r) => (none, r, (t.str, []) :: t.kids.map (fun k => (k.str, k.ds)), t.ds)
instance (ends : Nat → Bool) : DecidablePred (PrOk ends)
  | .c x => inferInstanceAs (Decidable (x ≠ 92 ∧ isWsp x = false ∧ ends x = false))
  | .q x => inferInstanceAs (Decidable (isWsp x = false))
/-- The qcontent whose quoted pairs keep their backslash -/
theorem qc_wrong1 : ¬ QcontentLaw (fun v => match getQcontent v with | .ok (_, r) => .ok (.term .val (v.take (v.length - r.length)) "ptext" (textDefects (v.take (v.length - r.length))), r) | e => e) := by
  intro h
  have := (h.2 (S "\\a") rfl).2 [.q 97] false [] ⟨by decide, by decide, .inl rfl⟩
  exact absurd (congrArg view this) (by decide +kernel)
/-- A quoted `"` ends the text -/
theorem qc_wrong2 : ¬ QcontentLaw (fun v => if headIs isWsp v then .error unboundPos else let t := v.takeWhile (fun c => !isWsp c && !isDq c); .ok (.term .val (t.filter (· != 92)) "ptext" (textDefects (t.filter (· != 92))), v.drop t.length)) := by
  intro h
  have := (h.2 (S "\\\"a") rfl).2 [.q 34, .c 97] false [] ⟨by decide, by decide, .inl rfl⟩
  exact absurd (congrArg view this) (by decide +kernel)
/-- A blank at the start gives an empty text -/
theorem qc_wrong3 : ¬ QcontentLaw (fun v => if headIs isWsp v then .ok (.term .val [] "ptext" [], v) else getQcontent v) := by
  intro h; have := h.1 [32] rfl; exact absurd (congrArg view this) (by decide +kernel)
/-- No defects are noted -/
theorem qc_wrong4 : ¬ QcontentLaw (fun v => match getQcontent v with | .ok (.term c s ty _, r) => .ok (.term c s ty [], r) | e => e) := by
  intro h
  have := (h.2 [7] rfl).2 [.c 7] false [] ⟨by decide, by decide, .inl rfl⟩
  exact absurd (congrArg view this) (by decide +kernel)
/-- The defect of get_dtext stands for each quoted pair, as the name of the flag has it -/
theorem dt_wrong1 : ¬ DtextLaw (fun v => match getDtext v with | .ok (.term c s ty ds, r) => .ok (.term c s ty (if 92 ∈ v.take (v.length - r.length) ∧ ds = [] then [qpDefect] else ds), r) | e => e) := by
  intro h
  have := (h.2 (S "\\a") rfl).2 [.q 97] false [] ⟨by decide, by decide, .inl rfl⟩
  exact absurd (congrArg view this) (by decide +kernel)
/-- Only `]` ends the dtext -/
theorem dt_wrong2 : ¬ DtextLaw (fun v => getPtextToEndchars v (· == 93) >>= fun p => .ok (validateXtext (if p.2.2 then (VT p.1 "ptext").addDefect qpDefect else VT p.1 "ptext"), p.2.1)) := by
  intro h
  have := (h.2 (S "a[") rfl).2 [.c 97] false [91] ⟨by decide, by decide, .inr (.inr ⟨rfl, rfl⟩)⟩
  exact absurd (congrArg view this) (by decide +kernel)
/-- The defect of the quoted pair comes last -/
theorem dt_wrong3 : ¬ DtextLaw (fun v => match getDtext v with | .ok (.term c s ty ds, r) => .ok (.term c s ty ds.reverse, r) | e => e) := by
  intro h
  have := (h.2 (S "\\\\" ++ [7]) rfl).2 [.q 92, .c 7] false [] ⟨by decide, by decide, .inl rfl⟩
  exact absurd (congrArg view this) (by decide +kernel)
/-- The end of the literal is not asked for -/
theorem nf_wrong1 : ¬ NoFoldLaw (fun v => match v with | 91 :: v => (match getDtext v with | .ok (t, r) => .ok (.node .noFoldLiteral "no-fold-literal" [VT [91] "no-fold-literal-start", t, VT [93] "no-fold-literal-end"] [] [], r.drop 1) | .error e => .error e) | v => getNoFoldLiteral v) := by
  intro h
  have := h.2.2.2 [97] [.c 97] false [] rfl ⟨by decide, by decide, .inl rfl⟩
  exact absurd (congrArg view this) (by decide +kernel)
/-- The refusal shows the whole value -/
theorem nf_wrong2 : ¬ NoFoldLaw (fun v => match getNoFoldLiteral v with | .error (.hpe _) => .error (.hpe (S "expected ']' at the end of no-fold-literal but found '" ++ v ++ S "'")) | r => r) := by
  intro h; have := h.1; exact absurd (congrArg view this) (by decide +kernel)
/-- The brackets are not elements -/
theorem nf_wrong3 : ¬ NoFoldLaw (fun v => match getNoFoldLiteral v with | .ok (t, r) => .ok (.node .noFoldLiteral "no-fold-literal" ((t.kids.drop 1).take 1) [] [], r) | r => r) := by
  intro h
  have := h.2.2.2 [97, 93] [.c 97] false [93] rfl ⟨by decide, by decide, .inr (.inr ⟨rfl, rfl⟩)⟩
  exact absurd (congrArg view this) (by decide +kernel)
theorem sec_at {f : Cfg → Get} (h : SectionLaw f) (ds r : Str) (h1 : Ascii ds) (h2 : ∀ c ∈ ds, isDigit c = true) (h3 : headIs isDigit r = false) (h4 : ds.length ≤ 640) :
    f cfgCaught (42 :: (ds ++ r)) = .ok (.node .section "section" [VT [42] "section-marker", VT ds "digits"] (if ds.head? = some 48 ∧ ds.length ≠ 1 then [zeroDefect] else []) [("number", .n (decVal ds))], r) :=
  ((h cfgCaught).2.2 ds r h1.1 h2 h3).2 _ (.inr ⟨h1, h4, rfl⟩)
/-- The section 0 has the defect of a leading 0 -/
theorem sec_wrong1 : ¬ SectionLaw (fun cfg v => match getSection cfg v with | .ok (.node c ty (m :: .term k ds a b :: _) _ at', r) => .ok (.node c ty [m, .term k ds a b] (if ds.head? = some 48 then [zeroDefect] else []) at', r) | r => r) := by
  intro h; have := sec_at h [48] [] ⟨by decide, by decide⟩ (by decide +kernel) rfl (by decide); exact absurd (congrArg view this) (by decide +kernel)
/-- Only the first digit is read -/
theorem sec_wrong2 : ¬ SectionLaw (fun cfg v => match v with | 42 :: d :: r => if isDigit d then getSection cfg [42, d] >>= fun p => .ok (p.1, r) else getSection cfg v | v => getSection cfg v) := by
  intro h; have := sec_at h [49, 50] [] ⟨by decide, by decide⟩ (by decide +kernel) rfl (by decide); exact absurd (congrArg view this) (by decide +kernel)
/-- What int() raises becomes a HeaderParseError -/
theorem sec_wrong3 : ¬ SectionLaw (fun cfg v => match getSection cfg v with | .error (.valueError m) => .error (.hpe m) | r => r) := by
  intro h
  have := ((h cfgCaught).2.2 [0xB2] [] (by decide) (by decide +kernel) rfl).1 (.valueError (match pyInt cfgCaught.maxd [0xB2] with | .error (.valueError m) => m | _ => [])) (by rfl)
  exact absurd (congrArg view this) (by decide +kernel)
/-- The refusal without a digit shows the `*` too -/
theorem sec_wrong4 : ¬ SectionLaw (fun cfg v => match v with | 42 :: r => if headIs isDigit r then getSection cfg v else .error (.hpe (S "Expected section number but found " ++ v)) | v => getSection cfg v) := by
  intro h; have := (h cfgCaught).2.1 [97] (by decide +kernel); exact absurd (congrArg view this) (by decide +kernel)

def QcontentLawHere : Prop := QcontentLaw getQcontent
def DtextLawHere : Prop := DtextLaw getDtext
def NoFoldLawHere : Prop := NoFoldLaw getNoFoldLiteral
def SectionLawHere : Prop := SectionLaw getSection
theorem qcontentLawHere : QcontentLawHere := qcontentLaw_proven
theorem dtextLawHere : DtextLawHere := dtextLaw_proven
theorem noFoldLawHere : NoFoldLawHere := noFoldLaw_proven
theorem sectionLawHere : SectionLawHere := sectionLaw_proven
end PyLean.TextLibs.Email
