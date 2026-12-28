import PyLean.TextLibs.Em.FoldMp
import PyLean.TextLibs.EmailRefute

/-! Wrong functions that the laws of Em/FoldHead.lean and Em/FoldMp.lean refute -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace PyLean.TextLibs.Email.Fd

open PyLean.UnicodeObj PyLean.TextLibs.Email PyLean.TextLibs.Email.Fr

/-- Lines without LF, each with an LF behind it, that make up one line, are that line -/
theorem one_line {l : Str} (hl : 10 ∉ l) : ∀ {ls : List Str}, (∀ x ∈ ls, 10 ∉ x) → ended [10] ls = l ++ [10] → (ls = [] ∧ l = []) ∨ ls = [l]
  | [], _, h => by simp [ended] at h; exact .inl ⟨rfl, h⟩
  | [x], _, h => by simp [ended] at h; exact .inr (by rw [h])
  | x :: y :: r, hx, h => by
    exfalso
    have e : ended [10] (x :: y :: r) = x ++ [10] ++ ended [10] (y :: r) := rfl
    rw [e] at h
    have ne : ended [10] (y :: r) ≠ [] := by cases r <;> simp [ended]
    obtain ⟨m, c, hm⟩ : ∃ m c, ended [10] (y :: r) = m ++ [c] := by
      rcases List.eq_nil_or_concat (ended [10] (y :: r)) with h | ⟨m, c, h⟩
      · exact absurd h ne
      · exact ⟨m, c, by simpa using h⟩
    rw [hm, ← List.append_assoc] at h
    have := (List.append_inj' h rfl).1
    exact hl (by rw [← this]; simp)
def polW (n : Nat) : Pol := { mll := n, utf8 := false, linesep := [10] }
/-- `é` alone: its two parts are read back -/
def cfgT : Cfg := { dec := fun s => if s = S "=?utf-8?q?=C3=A9?=" then .ok [0xE9] (S "utf-8") [] [] else if s = S "=?utf-8?q??=" then .ok [] (S "utf-8") [] [] else .caught }
theorem right_e : Right cfgT [0xE9] := by
  intro x E hx hE
  have : x = [] ∨ x = [0xE9] := by
    obtain ⟨a, b, h⟩ := hx
    cases a with
    | nil => cases x with
      | nil => exact .inl rfl
      | cons c t => simp at h; exact .inr (by rw [h.1, h.2.1])
    | cons _ _ => simp at h; exact .inl h.2.2.1
  rcases this with rfl | rfl
  · have : E = S "=?utf-8?q??=" := by
      have := hE.symm.trans (show ewEncode (S "utf-8") [] = .ok (S "=?utf-8?q??=") by rfl); cases this; rfl
    subst this; exact ⟨S "utf-8", [], [], by decide⟩
  · have : E = S "=?utf-8?q?=C3=A9?=" := by
      have := hE.symm.trans (show ewEncode (S "utf-8") [0xE9] = .ok (S "=?utf-8?q?=C3=A9?=") by rfl); cases this; rfl
    subst this; exact ⟨S "utf-8", [], [], by decide⟩
theorem name_s : Name (S "S") := ⟨by decide, by decide⟩
theorem word_e : Word [0xE9] := ⟨by decide, by decide, by decide, fun ⟨a, b, h⟩ => by have := congrArg List.length h; simp at this; omega, by decide⟩
/-- What the law says of `S: é` -/
theorem text_e {f : HFold} (H : TextLaw f) : ∃ ls v, f cfgT (polW 25) 60 (S "S") (textTree [0xE9] []) = .ok (ended [10] ls) ∧ ls.flatten = S "S: " ++ v ∧
    (∀ l ∈ ls, l.length ≤ 25 ∧ 10 ∉ l ∧ ∀ c ∈ l, c < 128) ∧ (∀ m, v.length < m → ∃ u, getUnstructured cfgT m v = .ok u ∧ u.str = [0xE9]) := by
  obtain ⟨_, h⟩ := H cfgT (polW 25) (S "S") [0xE9] [] (by decide) (by decide) name_s word_e (by simp) (by simpa [tail_] using right_e)
  obtain ⟨ls, v, a, b, c, _, e, _⟩ := h 60 (by decide)
  refine ⟨ls, v, a, b, fun l hl => ⟨(c l hl).1, fun x => ((c l hl).2 10 x).1 rfl, fun x hx => ?_⟩, by simpa [tail_] using e⟩
  rcases ((c l hl).2 x hx).2.2 with h | h
  · cases h
  · exact h
def outOk (s : String) : HFold := fun _ _ _ _ _ => .ok (S s)
theorem ok_of {r : FPy Str} {s : Str} (h : okOf r = some s) : r = .ok s := by
  cases r with
  | ok x => simp only [okOf, Option.some.injEq] at h; rw [h]
  | error e => simp [okOf] at h
/-- One line that is not `S: é` for every tree, as an example of what each of the next functions gives for this tree -/
theorem text_line {f : HFold} (H : TextLaw f) (l : Str) (hl : 10 ∉ l) (hne : l ≠ []) (hf : f cfgT (polW 25) 60 (S "S") (textTree [0xE9] []) = .ok (l ++ [10])) :
    l.length ≤ 25 ∧ (∀ c ∈ l, c < 128) ∧ ∃ v, l = S "S: " ++ v ∧ ∃ u, getUnstructured cfgT 60 v = .ok u ∧ u.str = [0xE9] := by
  obtain ⟨ls, v, a, b, c, d⟩ := text_e H
  rw [hf] at a
  have a := (Except.ok.inj a).symm
  rcases one_line hl (fun x hx => (c x hx).2.1) a with ⟨_, h⟩ | rfl
  · exact absurd h hne
  · have b : l = S "S: " ++ v := by simpa using b
    have ll := (c l (by simp)).1
    exact ⟨ll, (c l (by simp)).2.2, v, b, d 60 (by rw [b] at ll; simp at ll; omega)⟩
def readsAs (v s : Str) : Bool := match getUnstructured cfgT 60 v with | .ok u => u.str == s | .error _ => false
theorem readsAs_of {v s : Str} (h : ∃ u, getUnstructured cfgT 60 v = .ok u ∧ u.str = s) : readsAs v s = true := by obtain ⟨u, a, b⟩ := h; unfold readsAs; rw [a]; simp [b]
/-- a character that is not ASCII is written as it is -/
theorem text_wrong1 : ¬ TextLaw fun _ pol _ name t => .ok (name ++ S ": " ++ t.str ++ pol.linesep) := fun H => by
  have := (text_line H (S "S: " ++ [0xE9]) (by decide) (by decide) rfl).2.1 0xE9 (by decide); omega
/-- a character that is not ASCII becomes a question mark -/
theorem text_wrong2 : ¬ TextLaw fun _ pol _ name t => .ok (name ++ S ": " ++ (t.str.map fun c => if c < 128 then c else 63) ++ pol.linesep) := fun H => by
  obtain ⟨_, _, v, a, b⟩ := text_line H (S "S: ?") (by decide) (by decide) rfl
  have : v = S "?" := by have := congrArg (List.drop 3) a; simpa [S] using this.symm
  subst this; exact absurd (readsAs_of b) (by decide +kernel)
/-- the last piece of the encoded words is lost: an encoded word without a text for `é` -/
theorem text_wrong3 : ¬ TextLaw fun cfg pol n name t => match headerFoldP cfg pol n name t with | .ok s => .ok ((s.take 13) ++ S "?=" ++ pol.linesep) | .error e => .error e := fun H => by
  obtain ⟨_, _, v, a, b⟩ := text_line H (S "S: =?utf-8?q??=") (by decide) (by decide) (ok_of (by decide +kernel))
  have : v = S "=?utf-8?q??=" := by have := congrArg (List.drop 3) a; simpa [S] using this.symm
  subst this; exact absurd (readsAs_of b) (by decide +kernel)

/-- A text of ASCII words: any decoder will do for the words that `_ew.encode` could write for `aaa...` -/
def cfgA : Cfg := { dec := fun s => .ok ((s.drop 10).take (s.length - 12)) (S "utf-8") [] [] }
theorem right_a (n : Nat) : Right cfgA (List.replicate n 97) := by
  intro x E hx hE
  have all : ∀ c ∈ x, c = 97 := fun c hc => List.eq_of_mem_replicate (hx.subset hc)
  obtain ⟨k, rfl⟩ : ∃ k, x = List.replicate k 97 := ⟨x.length, List.eq_replicate_iff.mpr ⟨rfl, all⟩⟩
  have sur : (List.replicate k 97).all (fun c => !isSurr c) = true := by rw [List.all_eq_true]; intro c hc; rw [all c hc]; decide
  simp only [ewEncode, encodeUtf8, encodeUtf8_go_ok _ _ _ ((List.replicate k 97).length + 1) 0 (by omega) sur, bind, Except.bind, pure, Except.pure] at hE
  have fm : ∀ k, (List.replicate k 97).flatMap utf8Of = List.replicate k 97 := by intro k; induction k with
    | zero => rfl
    | succ k ih => rw [List.replicate_succ, List.flatMap_cons, ih]; rfl
  have eq : ∀ k, encodeQ (List.replicate k 97) = List.replicate k 97 := by intro k; induction k with
    | zero => rfl
    | succ k ih => unfold encodeQ at *; rw [List.replicate_succ, List.flatMap_cons, ih]; rfl
  have lq : ∀ k, lenQ (List.replicate k 97) = k := by intro k; induction k with
    | zero => rfl
    | succ k ih => unfold lenQ at *; rw [List.replicate_succ, List.map_cons, List.sum_cons, ih, show (qByte 97).length = 1 from by decide]; omega
  rw [fm] at hE
  have q : ((lenQ (List.replicate k 97) : Int) - lenB (List.replicate k 97) < 5) := by
    rw [lq]; unfold lenB; rw [List.length_replicate]; split <;> simp at * <;> omega
  rw [eq] at hE
  simp only [q, decide_true, if_true, Except.ok.injEq] at hE
  subst hE
  exact ⟨S "utf-8", [], [], by simp [cfgA, S]⟩
theorem word_a (n : Nat) (h : 0 < n) : Word (List.replicate n 97) := by
  have a : ∀ c ∈ List.replicate n 97, c = 97 := fun c hc => List.eq_of_mem_replicate hc
  refine ⟨by simp; omega, fun c hc => by rw [a c hc]; decide, ?_, fun ⟨x, y, h⟩ => ?_, fun c hc => by rw [a c hc]; decide⟩
  · cases n with
    | zero => omega
    | succ n => rfl
  · have := a 61 (by rw [h]; simp); omega
/-- the text on one line, however long it is -/
theorem text_wrong4 : ¬ TextLaw fun cfg pol n name t => if t.str.all (· < 128) then .ok (name ++ S ": " ++ t.str ++ pol.linesep) else headerFoldP cfg pol n name t := fun H => by
  obtain ⟨_, h⟩ := H cfgA (polW 25) (S "S") (List.replicate 40 97) [] (by decide) (by decide) name_s (word_a 40 (by decide)) (by simp) (by simpa [tail_] using right_a 40)
  obtain ⟨ls, v, a, b, c, _⟩ := h 200 (by decide)
  have a : ended [10] ls = S "S: " ++ List.replicate 40 97 ++ [10] := (Except.ok.inj a).symm
  rcases one_line (by decide) (fun x hx => fun y => ((c x hx).2 10 y).1 rfl) a with ⟨_, h⟩ | rfl
  · exact absurd h (by decide)
  · have := (c _ (.head _)).1; exact absurd this (by decide)
/-- encoded words also for a text that needs none -/
theorem text_wrong5 : ¬ TextLaw fun cfg pol n name t => match ewEncode (S "utf-8") t.str with | .ok e => .ok (name ++ S ": " ++ e ++ pol.linesep) | .error e => .error e := fun H => by
  obtain ⟨_, h⟩ := H cfgA (polW 25) (S "S") (List.replicate 1 97) [] (by decide) (by decide) name_s (word_a 1 (by decide)) (by simp) (by simpa [tail_] using right_a 1)
  obtain ⟨ls, v, a, b, c, _, _, p⟩ := h 200 (by decide)
  have pv := p (by intro w hw; simp at hw; subst hw; exact ⟨by decide, by decide⟩)
  subst pv
  have a : ended [10] ls = S "S: =?utf-8?q?a?=" ++ [10] := (Except.ok.inj a).symm.trans (by rfl)
  rcases one_line (by decide) (fun x hx => fun y => ((c x hx).2 10 y).1 rfl) a with ⟨_, h⟩ | rfl
  · exact absurd h (by decide)
  · exact absurd b (by decide)

/-! ### Parameters -/
def front : List Tok := [VT (S "text") "ttext", VT (S "/") "content-type-separator", VT (S "plain") "ttext", VT (S ";") "parameter-separator"]
/-- The MimeParameters that the parser makes of `name="value"` -/
def mpOf (n v : Str) : Tok := .node .mimeParameters "mime-parameters" [.node .parameter "parameter" [.node .attribute "attribute" [VT n "attrtext"] [] [], VT [61] "parameter-separator",
  .node .value "value" [.node .quotedString "quoted-string" [.node .bareQuotedString "bare-quoted-string" [VT v "ptext"] [] []] [] []] [] []] [] []] [] []
def ctOf (n v : Str) : Tok := .node .contentType "content-type" (front ++ [mpOf n v]) [] []
theorem front_ok (pol : Pol) : Front pol front := ⟨by decide, by
  intro k hk; simp only [front, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl <;> (cases h : pol.utf8 <;> exact ⟨⟨by decide, by rw [h]; decide, by decide, by decide⟩, by decide⟩)⟩
theorem mime_at {f : HFold} (H : MimeLaw f) (n v : Str) (N : Nat) (hp : (mimeParams cfgCaught (mpOf n v)).1 = [(n, v)] ∧ (mimeParams cfgCaught (mpOf n v)).2.1 = none)
    (hr : ParRoom (S "us-ascii") 78 (n, v) ∧ (∀ c ∈ v, c < 0x110000) ∧ v.length + 2 * 4 + 20 ≤ N) :
    (Whole (polW 78) (S "C") (ctOf n v) (S "text/plain;" ++ mpText [(n, v)]) → f cfgCaught (polW 78) N (S "C") (ctOf n v) = .ok (S "C: text/plain;" ++ mpText [(n, v)] ++ [10])) ∧
    (¬ Whole (polW 78) (S "C") (ctOf n v) (S "text/plain;" ++ mpText [(n, v)]) → ∃ out, f cfgCaught (polW 78) N (S "C") (ctOf n v) = .ok (ended [10] out) ∧ ParOut (S "us-ascii") 78 [(n, v)] [] (S "C: text/plain;") out) :=
  H cfgCaught (polW 78) N (S "C") .contentType front _ [] [] [] [] (mimeParams cfgCaught (mpOf n v)).2.2 [(n, v)] (.inl rfl) (front_ok _) ⟨by decide, by decide⟩ (by decide) (by rw [← hp.1, ← hp.2]; rfl) (by simp)
    (by intro p h; rw [List.mem_singleton.mp h]; exact hr) (show 28 ≤ N by omega)
def ctC : Tok := ctOf (S "charset") (S "utf-8")
theorem mime_c {f : HFold} (H : MimeLaw f) : f cfgCaught (polW 78) 60 (S "C") ctC = .ok (S "C: text/plain; charset=\"utf-8\"\n") := by
  rw [ctC, (mime_at H (S "charset") (S "utf-8") 60 (by decide +kernel) ⟨⟨by decide +kernel, by decide +kernel⟩, by decide, by decide⟩).1 ⟨fun h => absurd h (by decide), by decide +kernel, by decide +kernel, by decide +kernel⟩]
  rfl
/-- the parameters are left out -/
theorem mime_wrong1 : ¬ MimeLaw fun cfg pol n name t => foldP cfg pol n (headerTree name (.node .contentType "content-type" t.kids.dropLast [] [])) := fun H => absurd (congrArg okOf (mime_c H)) (by decide +kernel)
/-- the value without its quotes -/
theorem mime_wrong2 : ¬ MimeLaw fun cfg pol n name t => (headerFoldP cfg pol n name t).map (·.filter (· != 34)) := fun H => absurd (congrArg okOf (mime_c H)) (by decide +kernel)
/-- every parameter on a line of its own, although there is room -/
theorem mime_wrong3 : ¬ MimeLaw fun cfg pol n name t => foldMimeParams (withP cfg) n (mpSeen cfg (t.kids.getLast?.getD default)) [name ++ S ": " ++ strs t.kids.dropLast, []] pol.maxlen pol.encoding |> outOf pol := fun H => absurd (congrArg okOf (mime_c H)) (by decide +kernel)
/-- `str()` of the tree on one line, however long: the function that takes `_fold_mime_parameters` for `lines[-1] += str(part)` -/
theorem mime_wrong4 : ¬ MimeLaw fun cfg pol n name t => outOf pol (.ok [name ++ S ": " ++ strs (seenL cfg t.kids)]) := fun H => by
  obtain ⟨out, a, _, b, _⟩ := (mime_at H (S "filename") (List.replicate 90 97) 200 (by decide +kernel) (by
    refine ⟨⟨fun k hk => ?_, by decide +kernel⟩, by decide +kernel, by decide⟩
    have : ∀ k ≤ 90, (S "filename").length + (natStr k).length + 31 ≤ 78 := by decide +kernel
    exact ⟨this k (by simpa using hk), this k (by simpa using hk)⟩)).2 (fun h => absurd h.2.2.2 (by decide +kernel))
  have w : strs (seenL cfgCaught (ctOf (S "filename") (List.replicate 90 97)).kids) = S "text/plain; filename=\"" ++ List.replicate 90 97 ++ S "\"" := by decide +kernel
  have a : ended [10] out = (S "C: " ++ (S "text/plain; filename=\"" ++ List.replicate 90 97 ++ S "\"")) ++ [10] := by
    rw [← w]; exact (Except.ok.inj a).symm
  -- the lines hold no LF: they are cut from texts of printable characters; the length is enough
  match out, a, b with
  | [], a, _ => exact absurd (congrArg List.length a) (by decide +kernel)
  | [l], a, b =>
    have := b l (.head _); have h := congrArg List.length a; simp only [ended, List.length_append] at h
    have c : (S "C: ").length + ((S "text/plain; filename=\"").length + (List.replicate 90 97).length + (S "\"").length) = 116 := by decide
    simp only [List.length_append, List.length_singleton] at h; omega
  | l :: m :: r, a, b =>
    have e : ended [10] (l :: m :: r) = l ++ [10] ++ ended [10] (m :: r) := rfl
    rw [e] at a
    have ne : ended [10] (m :: r) ≠ [] := by cases r <;> simp [ended]
    obtain ⟨x, c, hx⟩ : ∃ x c, ended [10] (m :: r) = x ++ [c] := by
      rcases List.eq_nil_or_concat (ended [10] (m :: r)) with h | ⟨m, c, h⟩
      · exact absurd h ne
      · exact ⟨m, c, by simpa using h⟩
    rw [hx, ← List.append_assoc] at a
    have := (List.append_inj' a rfl).1
    have : 10 ∈ S "C: " ++ (S "text/plain; filename=\"" ++ List.replicate 90 97 ++ S "\"") := by rw [← this]; simp
    exact absurd this (by decide)

/-! ### The dispatch -/
theorem abc_treeLaw {f : Fold} (H : TreeLaw f) : f noCfg pol0 4 abc = .ok (S "abc\n") :=
  (H noCfg pol0 3 abc (.inl (by decide))).2.2.1 (by decide) (by decide) (by decide) fun p hp => by
    have : p = VT (S "abc") "utext" := by simpa [abc, Tok.kids, seenL, seen, VT] using hp
    subst this; rw [if_pos (by decide)]; exact ⟨by decide, by decide, by decide, by decide⟩
theorem addr_treeLaw {f : Fold} (H : TreeLaw f) : clsOf (f noCfg pol0 10 addr) = "HeaderWriteError" :=
  congrArg clsOf ((H noCfg pol0 9 addr (.inl (by decide))).2.2.2.1 _ _ (by decide) (by decide) rfl (by decide) rfl (by decide) (by decide))
/-- always the same text -/
theorem tree_wrong1 : ¬ TreeLaw fun _ _ _ _ => .ok (S "a\nb\n") := fun H => absurd (congrArg okOf (abc_treeLaw H)) (by decide)
/-- no line end behind the last line -/
theorem tree_wrong2 : ¬ TreeLaw fun cfg pol n t => (refoldLines cfg pol n t).map fun ls => pol.linesep.intercalate ls := fun H => absurd (congrArg okOf (abc_treeLaw H)) (by decide +kernel)
/-- `max_line_length` 0 is taken as a limit of one character -/
theorem tree_wrong3 : ¬ TreeLaw fun cfg pol n t => foldP cfg { pol with mll := if pol.mll = 0 then 1 else pol.mll } n t := fun H => absurd (congrArg okOf (abc_treeLaw H)) (by decide +kernel)
/-- encoded words for every class -/
theorem tree_wrong4 : ¬ TreeLaw fun cfg pol n t => (refoldWith cfg pol (n - 1) (t.kids.map .t) [[]] {}).map (ended pol.linesep) := fun H => absurd (addr_treeLaw H) (by decide +kernel)
/-- the encoding is utf-8 for every policy -/
theorem tree_wrong5 : ¬ TreeLaw fun cfg pol n t => foldP cfg { pol with utf8 := true } n t := fun H => absurd (addr_treeLaw H) (by decide +kernel)

/-! ### `BaseHeader.fold` -/
/-- `header.fold(policy=policy)` of a header with this name and this parse tree: `_refold_parse_tree` of a header list with the name and a colon, one blank if the tree has elements, and the tree. Without a MimeParameters in the tree: a name and a tree that are Plain and fit on one line give `name: value` and `linesep`; an empty tree gives `name:` and `linesep` -/
def HeadLaw (f : HFold) : Prop := ∀ (cfg : Cfg) (pol : Pol) (n : Nat) (name : Str) (t : Tok),
  f cfg pol n name t = foldP cfg pol n (.node .plain "header" (headed name t) [] []) ∧
  (hasMpT t = false → 7 < n → encodable (if pol.utf8 = true then S "utf-8" else S "us-ascii") name = true → hasNl name = false → Plain pol t →
    (t.kids ≠ [] → name.length + 2 + t.str.length ≤ limit pol → f cfg pol n name t = .ok (name ++ S ": " ++ t.str ++ pol.linesep)) ∧
    (t.kids = [] → name.length + 1 + t.str.length ≤ limit pol → f cfg pol n name t = .ok (name ++ S ":" ++ t.str ++ pol.linesep)))
theorem headLaw_proven : HeadLaw headerFoldP := by
  intro cfg pol n name t
  refine ⟨by unfold headerFoldP; rw [headed_eq], fun h hn e nl pt => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [headerP_plain cfg pol _ name t h]
  have L := headerFoldLaw_proven (withP cfg) pol n name t h
  exact ⟨fun k l => L.2.1 (by omega) e nl pt k l, fun k l => L.2.2 (by omega) e nl pt k l⟩
theorem abc_h {f : HFold} (H : HeadLaw f) : f noCfg pol0 8 (S "To") abc = .ok (S "To: abc\n") :=
  ((H noCfg pol0 8 (S "To") abc).2 (by decide) (by decide) (by decide) (by decide) ⟨by decide, by decide, by decide, by decide⟩).1 (by decide) (by decide)
theorem empty_h {f : HFold} (H : HeadLaw f) : f noCfg pol0 8 (S "To") none_ = .ok (S "To:\n") :=
  ((H noCfg pol0 8 (S "To") none_).2 (by decide) (by decide) (by decide) (by decide) ⟨by decide, by decide, by decide, by decide⟩).2 (by decide) (by decide)
/-- the value alone -/
theorem head_wrong1 : ¬ HeadLaw fun cfg pol n _ t => foldP cfg pol n t := fun H => absurd (congrArg okOf (abc_h H)) (by decide +kernel)
/-- a blank behind the colon also when the value is empty -/
theorem head_wrong2 : ¬ HeadLaw fun cfg pol n name t => foldP cfg pol n (.node .plain "header" [VT name "header-name", VT [58] "header-sep", WT [32] "fws", t] [] []) := fun H => absurd (congrArg okOf (empty_h H)) (by decide +kernel)
/-- no colon -/
theorem head_wrong3 : ¬ HeadLaw fun cfg pol n name t => foldP cfg pol n (.node .plain "header" [VT name "header-name", WT [32] "fws", t] [] []) := fun H => absurd (congrArg okOf (abc_h H)) (by decide +kernel)

abbrev TreeLawHere : Prop := TreeLaw foldP ∧ TextLaw (fun cfg pol n name t => foldP cfg pol n (headerTree name t)) ∧ MimeLaw (fun cfg pol n name t => foldP cfg pol n (headerTree name t))
theorem treeLawHere : TreeLawHere := ⟨treeLaw_proven, textLawP, mimeLaw_proven⟩
abbrev HeadLawHere : Prop := HeadLaw headerFoldP ∧ TextLaw headerFoldP ∧ MimeLaw headerFoldP
theorem headLawHere : HeadLawHere := ⟨headLaw_proven, textLawP, mimeLaw_proven⟩
end PyLean.TextLibs.Email.Fd
