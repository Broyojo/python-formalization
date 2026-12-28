import PyLean.TextLibs.EmailFoldSpec
import PyLean.TextLibs.EmailFoldWith

/-! `_refold_parse_tree`, `TokenList.fold` (Lib/email/_header_value_parser.py:177-178, 2847-2856) and `BaseHeader.fold` (Lib/email/headerregistry.py:225-251): which lines come out of a tree, and what is made of them -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace PyLean.TextLibs.Email.Fd

open PyLean.UnicodeObj PyLean.TextLibs.Email

abbrev Fold := Cfg → Pol → Nat → Tok → FPy Str
/-- `max_line_length` 0 or None: no limit but `sys.maxsize` -/
def limit (pol : Pol) : Nat := if pol.mll = 0 then 9223372036854775807 else pol.mll
/-- Each line, with a line end behind it -/
def ended (sep : Str) : List Str → Str
  | [] => sep
  | [l] => l ++ sep
  | l :: r => l ++ sep ++ ended sep r
/-- The outcome with the lines ls, or the exception that came up while they were made -/
def outOf (pol : Pol) : FPy (List Str) → FPy Str
  | .ok ls => .ok (ended pol.linesep ls)
  | .error e => .error e
/-- An element that is written as its text if there is room: the text can be encoded with the encoding of the policy and has no CR or LF; the text of a `ptext`, or of an element with a `vtext` in it, has no special character either (`()<>@,:;.\"[]`). -/
def Plain (pol : Pol) (p : Tok) : Prop :=
  p.ty ≠ "mime-parameters" ∧ encodable (if pol.utf8 = true then S "utf-8" else S "us-ascii") p.str = true ∧ hasNl p.str = false ∧ (p.ty = "ptext" ∨ p.hasTy "vtext" = true → hasSpecialNl p.str = false)
/-- `_refold_parse_tree(t, policy=policy)`, with n large enough. The elements of t are folded, from one empty line on, by `_refold_with_ew` if the class of t allows encoded words, else by `_refold_without_ew` with the limit `max_line_length`, or `sys.maxsize` for 0; every line gets a `linesep`, the last one too, and an exception comes out. If every element is Plain (for a class without encoded words: can be encoded) and all their texts fit on one line, the result is these texts one after the other, and one `linesep`. In a class without encoded words, a first element that is not ASCII raises HeaderWriteError if the policy is not utf8, unless it has an UndecodableBytesDefect. -/
def FoldLaw (f : Fold) : Prop := ∀ (cfg : Cfg) (pol : Pol) (n : Nat) (t : Tok), hasMpT t = false →
  (t.asEw = true → f cfg pol (n + 1) t = outOf pol (refoldWith cfg pol n (t.kids.map .t) [[]] {})) ∧
  (t.asEw = false → f cfg pol (n + 1) t = outOf pol (refoldWithout pol (limit pol) n t.kids [[]])) ∧
  (2 * t.kids.length < n → (strs t.kids).length ≤ limit pol →
    (∀ p ∈ t.kids, if t.asEw = true then Plain pol p else encodable (if pol.utf8 = true then S "utf-8" else S "us-ascii") p.str = true) →
    f cfg pol (n + 1) t = .ok (strs t.kids ++ pol.linesep)) ∧
  (∀ p r, t.asEw = false → t.kids = p :: r → 0 < n → pol.utf8 = false → encodable (S "us-ascii") p.str = false → undecodable p = false →
    f cfg pol (n + 1) t = .error (.hwe (S "Non-ASCII " ++ S p.ty ++ S " '" ++ p.str ++ S "' is invalid under current policy setting (utf8=False)")))

theorem ended_eq (sep : Str) : ∀ ls, sep.intercalate ls ++ sep = ended sep ls
  | [] => by simp [ended, List.intercalate]
  | [l] => by simp [ended, List.intercalate]
  | l :: m :: r => by
    have := ended_eq sep (m :: r)
    simp only [ended] at this ⊢
    rw [← this]; simp [List.intercalate, List.intersperse]
theorem limit_eq (pol : Pol) : pol.maxlen = limit pol := rfl
theorem enc_eq (pol : Pol) : pol.encoding = if pol.utf8 = true then S "utf-8" else S "us-ascii" := by unfold Pol.encoding; cases pol.utf8 <;> rfl
theorem last_one (l : Str) : lastLine [l] = .ok l := rfl
theorem with_fits (cfg : Cfg) (pol : Pol) : ∀ (ps : List Tok) (n : Nat) (l : Str) (st : WState), 2 * ps.length < n → (l ++ strs ps).length ≤ pol.maxlen → (∀ p ∈ ps, Plain pol p) → st.want = false →
    refoldWith cfg pol n (ps.map .t) [l] st = .ok [l ++ strs ps]
  | [], n, l, st, hn, _, _, _ => by obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩; simp [refoldWith, strs]; rfl
  | p :: r, n, l, st, hn, hl, hp, hw => by
    simp only [List.length_cons] at hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 + 1 := ⟨n - 2, by omega⟩
    obtain ⟨a, b, c, d⟩ := hp p (.head _)
    rw [← enc_eq] at b
    have w : (if p.ty == "ptext" || p.hasTy "vtext" then hasSpecialNl p.str else hasNl p.str) = false := by
      split
      · next h => exact d (by simpa using h)
      · exact c
    simp only [strs, List.length_append] at hl
    have fit : p.str.length + l.length ≤ pol.maxlen := by omega
    have := with_fits cfg pol r m (l ++ p.str) { st with want := false, lastWordIsEw := st.lastWordIsEw && !hasNonWsp p.str } (by omega) (by simp only [List.length_append]; omega) (fun q hq => hp q (.tail _ hq)) rfl
    rw [List.map_cons, refoldWith]
    simp only [beq_iff_eq, if_neg a, hw, Bool.false_eq_true, if_false, w, b, if_true, Bool.false_and]
    rw [tailPart.eq_def]; dsimp only; rw [last_one]
    show (if p.str.length + l.length ≤ pol.maxlen then _ else _) = _
    rw [if_pos fit]
    show refoldWith cfg pol m (r.map .t) [l ++ p.str] _ = _
    rw [this]; simp [strs]
theorem without_fits (pol : Pol) : ∀ (ps : List Tok) (n : Nat) (l : Str), 2 * ps.length < n → (l ++ strs ps).length ≤ pol.maxlen → (∀ p ∈ ps, encodable pol.encoding p.str = true) →
    refoldWithout pol pol.maxlen n ps [l] = .ok [l ++ strs ps]
  | [], n, l, hn, _, _ => by obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩; simp [refoldWithout, strs]; rfl
  | p :: r, n, l, hn, hl, hp => by
    simp only [List.length_cons] at hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [strs, List.length_append] at hl
    have := without_fits pol r m (l ++ p.str) (by omega) (by simp only [List.length_append]; omega) (fun q hq => hp q (.tail _ hq))
    rw [refoldWithout.eq_def]; dsimp only
    have ce : checkEncode pol p p.str = .ok () := by unfold checkEncode; rw [if_pos (hp p (.head _))]; rfl
    rw [ce, last_one]
    show (if p.str.length + l.length ≤ pol.maxlen then _ else _) = _
    rw [if_pos (by omega)]
    show refoldWithout pol pol.maxlen m r [l ++ p.str] = _
    rw [this]; simp [strs]
theorem tree_out (cfg : Cfg) (pol : Pol) (n : Nat) (t : Tok) (h : hasMpT t = false) : refoldParseTree cfg pol (n + 1) t = outOf pol (if t.asEw = true then refoldWith cfg pol n (t.kids.map .t) [[]] {} else refoldWithout pol pol.maxlen n t.kids [[]]) := by
  unfold refoldParseTree; rw [refoldLines]
  simp only [h, Bool.false_eq_true, if_false]
  show (do let ls ← _; pure _ : FPy Str) = _
  generalize (if t.asEw = true then refoldWith cfg pol n (t.kids.map .t) [[]] {} else refoldWithout pol pol.maxlen n t.kids [[]]) = r
  cases r with
  | error e => rfl
  | ok ls => show Except.ok _ = _; rw [ended_eq]; rfl
theorem foldLaw_proven : FoldLaw refoldParseTree := by
  intro cfg pol n t h
  refine ⟨fun e => ?_, fun e => ?_, fun hn hl hp => ?_, fun p r e k n0 u ne nu => ?_⟩
  · rw [tree_out cfg pol n t h, if_pos e]
  · rw [tree_out cfg pol n t h, if_neg (by rw [e]; decide)]; rfl
  · rw [tree_out cfg pol n t h]
    cases e : t.asEw with
    | true =>
      rw [if_pos rfl, with_fits cfg pol t.kids n [] {} hn (by rw [limit_eq]; simpa using hl) (fun p hp' => by have := hp p hp'; rw [if_pos e] at this; exact this) rfl]; rfl
    | false =>
      rw [if_neg (by decide), without_fits pol t.kids n [] hn (by rw [limit_eq]; simpa using hl) (fun p hp' => by have := hp p hp'; rw [if_neg (by rw [e]; decide), ← enc_eq] at this; exact this)]; rfl
  · rw [tree_out cfg pol n t h, if_neg (by rw [e]; decide), k]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [refoldWithoutSpec_proven.2.1 pol pol.maxlen m p r [[]] u (by rw [enc_eq, u]; exact ne) nu]; rfl

/-! ### `BaseHeader.fold` -/
abbrev HFold := Cfg → Pol → Nat → Str → Tok → FPy Str
/-- What is folded: the name with a colon, one blank if the parse tree has elements, and the parse tree -/
def headed (name : Str) (t : Tok) : List Tok :=
  [.node .plain "header-label" [VT name "header-name", VT [58] "header-sep"] [] []] ++ (if t.kids = [] then [] else [.node .cfws "cfws" [WT [32] "fws"] [] []]) ++ [t]
/-- `header.fold(policy=policy)` of a header with this name and this parse tree: the lines that `_refold_with_ew` makes of the name with a colon, a blank (if the tree is not empty) and the tree as three elements, each with a `linesep`. A name and a tree that are Plain and fit on one line give `name: value` and `linesep`; an empty tree gives `name:` and `linesep`. -/
def HeaderFoldLaw (f : HFold) : Prop := ∀ (cfg : Cfg) (pol : Pol) (n : Nat) (name : Str) (t : Tok), hasMpT t = false →
  f cfg pol (n + 1) name t = outOf pol (refoldWith cfg pol n ((headed name t).map .t) [[]] {}) ∧
  (6 < n → encodable (if pol.utf8 = true then S "utf-8" else S "us-ascii") name = true → hasNl name = false → Plain pol t → t.kids ≠ [] → name.length + 2 + t.str.length ≤ limit pol →
    f cfg pol (n + 1) name t = .ok (name ++ S ": " ++ t.str ++ pol.linesep)) ∧
  (6 < n → encodable (if pol.utf8 = true then S "utf-8" else S "us-ascii") name = true → hasNl name = false → Plain pol t → t.kids = [] → name.length + 1 + t.str.length ≤ limit pol →
    f cfg pol (n + 1) name t = .ok (name ++ S ":" ++ t.str ++ pol.linesep))
theorem headed_eq (name : Str) (t : Tok) : headerTree name t = .node .plain "header" (headed name t) [] [] := by
  unfold headerTree headed; cases t.kids <;> rfl
theorem headed_mp (name : Str) (t : Tok) (h : hasMpT t = false) : hasMpT (headerTree name t) = false := by
  rw [headed_eq]; unfold headed
  cases t.kids <;> simp [hasMpT, hasMpT.hasMpL, h, VT, WT]
theorem encodable_snoc {u : Bool} {s : Str} (c : Nat) (hc : c < 128) (h : encodable (if u = true then S "utf-8" else S "us-ascii") s = true) : encodable (if u = true then S "utf-8" else S "us-ascii") (s ++ [c]) = true := by
  unfold encodable at *
  have : isSurr c = false := by unfold isSurr; simp; omega
  cases u <;> simp_all
theorem label_plain (pol : Pol) (name : Str) (e : encodable (if pol.utf8 = true then S "utf-8" else S "us-ascii") name = true) (nl : hasNl name = false) : Plain pol (.node .plain "header-label" [VT name "header-name", VT [58] "header-sep"] [] []) := by
  have st : (Tok.node .plain "header-label" [VT name "header-name", VT [58] "header-sep"] [] []).str = name ++ [58] := by simp [Tok.str, strs, VT]
  refine ⟨by simp [Tok.ty], by rw [st]; exact encodable_snoc 58 (by decide) e, by rw [st]; unfold hasNl at *; simp_all, fun h => absurd h (by simp [Tok.ty, Tok.hasTy, hasTyL, VT])⟩
theorem blank_plain (pol : Pol) : Plain pol (.node .cfws "cfws" [WT [32] "fws"] [] []) := by
  refine ⟨by simp [Tok.ty], by cases pol.utf8 <;> decide, by decide, fun h => absurd h (by simp [Tok.ty, Tok.hasTy, hasTyL, WT])⟩
theorem headerFoldLaw_proven : HeaderFoldLaw headerFold := by
  intro cfg pol n name t h
  have L := foldLaw_proven cfg pol n (headerTree name t) (headed_mp name t h)
  have ks : (headerTree name t).kids = headed name t := by rw [headed_eq]; rfl
  have ew : (headerTree name t).asEw = true := by rw [headed_eq]; rfl
  rw [ks] at L
  refine ⟨L.1 ew, fun hn e nl pt k hl => ?_, fun hn e nl pt k hl => ?_⟩
  · have hd : headed name t = [.node .plain "header-label" [VT name "header-name", VT [58] "header-sep"] [] [], .node .cfws "cfws" [WT [32] "fws"] [] [], t] := by unfold headed; rw [if_neg k]; rfl
    rw [hd] at L
    have st : strs [.node .plain "header-label" [VT name "header-name", VT [58] "header-sep"] [] [], .node .cfws "cfws" [WT [32] "fws"] [] [], t] = name ++ S ": " ++ t.str := by
      simp [Tok.str, strs, VT, WT, show S ": " = [58, 32] from by decide]
    rw [st] at L
    exact L.2.2.1 (by simpa using hn) (by simp only [List.length_append, show (S ": ").length = 2 from by decide]; omega) fun p hp => by
      rw [if_pos ew]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · exact label_plain pol name e nl
      · exact blank_plain pol
      · exact pt
  · have hd : headed name t = [.node .plain "header-label" [VT name "header-name", VT [58] "header-sep"] [] [], t] := by unfold headed; rw [if_pos k]; rfl
    rw [hd] at L
    have st : strs [.node .plain "header-label" [VT name "header-name", VT [58] "header-sep"] [] [], t] = name ++ S ":" ++ t.str := by
      simp [Tok.str, strs, VT, WT, show S ":" = [58] from by decide]
    rw [st] at L
    exact L.2.2.1 (by simp; omega) (by simp only [List.length_append, show (S ":").length = 1 from by decide]; omega) fun p hp => by
      rw [if_pos ew]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact label_plain pol name e nl
      · exact pt

/-! ### Wrong functions -/
def noCfg : Cfg := cfgE
/-- `abc`, and a DotAtomText with `é` in an AddrSpec -/
def abc : Tok := .node .plain "token-list" [VT (S "abc") "utext"] [] []
def addr : Tok := .node .addrSpec "addr-spec" [VT [233] "atext"] [] []
def pol0 : Pol := { mll := 0, utf8 := false, linesep := [10] }
def okOf : FPy Str → Option Str | .ok s => some s | .error _ => none
theorem abc_law {f : Fold} (H : FoldLaw f) : f noCfg pol0 4 abc = .ok (S "abc\n") :=
  (H noCfg pol0 3 abc (by decide)).2.2.1 (by decide) (by decide) fun p hp => by
    have : p = VT (S "abc") "utext" := by simpa [abc, Tok.kids] using hp
    subst this; rw [if_pos (by decide)]; exact ⟨by decide, by decide, by decide, by decide⟩
/-- always the same text (the function of the note) -/
theorem fold_wrong1 : ¬ FoldLaw fun _ _ _ _ => .ok (S "a\nb\n") := fun H => absurd (congrArg okOf (abc_law H)) (by decide)
/-- no line end behind the last line -/
theorem fold_wrong2 : ¬ FoldLaw fun cfg pol n t => (refoldLines cfg pol n t).map fun ls => pol.linesep.intercalate ls := fun H => absurd (congrArg okOf (abc_law H)) (by decide +kernel)
/-- `max_line_length` 0 is taken as the limit 0: every text becomes an encoded word or a line of its own -/
theorem fold_wrong3 : ¬ FoldLaw fun cfg pol n t => refoldParseTree cfg { pol with mll := if pol.mll = 0 then 1 else pol.mll } n t := fun H => absurd (congrArg okOf (abc_law H)) (by decide +kernel)
def clsOf : FPy Str → String | .ok _ => "ok" | .error e => e.cls
/-- encoded words for every class -/
theorem fold_wrong4 : ¬ FoldLaw fun cfg pol n t => (refoldWith cfg pol (n - 1) (t.kids.map .t) [[]] {}).map (ended pol.linesep) := fun H =>
  absurd (congrArg clsOf ((H noCfg pol0 9 addr (by decide)).2.2.2 _ _ (by decide) rfl (by decide) rfl (by decide) (by decide))) (by decide +kernel)
/-- the encoding is utf-8 for every policy -/
theorem fold_wrong5 : ¬ FoldLaw fun cfg pol n t => refoldParseTree cfg { pol with utf8 := true } n t := fun H =>
  absurd (congrArg clsOf ((H noCfg pol0 9 addr (by decide)).2.2.2 _ _ (by decide) rfl (by decide) rfl (by decide) (by decide))) (by decide +kernel)

theorem abc_head {f : HFold} (H : HeaderFoldLaw f) : f noCfg pol0 8 (S "To") abc = .ok (S "To: abc\n") :=
  (H noCfg pol0 7 (S "To") abc (by decide)).2.1 (by decide) (by decide) (by decide) ⟨by decide, by decide, by decide, by decide⟩ (by decide) (by decide)
def none_ : Tok := .node .plain "token-list" [] [] []
theorem empty_head {f : HFold} (H : HeaderFoldLaw f) : f noCfg pol0 8 (S "To") none_ = .ok (S "To:\n") :=
  (H noCfg pol0 7 (S "To") none_ (by decide)).2.2 (by decide) (by decide) (by decide) ⟨by decide, by decide, by decide, by decide⟩ (by decide) (by decide)
/-- the value alone -/
theorem hfold_wrong1 : ¬ HeaderFoldLaw fun cfg pol n _ t => refoldParseTree cfg pol n t := fun H => absurd (congrArg okOf (abc_head H)) (by decide +kernel)
/-- a blank behind the colon also when the value is empty -/
theorem hfold_wrong2 : ¬ HeaderFoldLaw fun cfg pol n name t => refoldParseTree cfg pol n (.node .plain "header" [VT name "header-name", VT [58] "header-sep", WT [32] "fws", t] [] []) := fun H => absurd (congrArg okOf (empty_head H)) (by decide +kernel)
/-- no colon -/
theorem hfold_wrong3 : ¬ HeaderFoldLaw fun cfg pol n name t => refoldParseTree cfg pol n (.node .plain "header" [VT name "header-name", WT [32] "fws", t] [] []) := fun H => absurd (congrArg okOf (abc_head H)) (by decide +kernel)
end PyLean.TextLibs.Email.Fd
