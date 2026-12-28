import PyLean.TextLibs.Em.FoldPar
import PyLean.TextLibs.Em.FoldHead

/-! `_refold_parse_tree` and `BaseHeader.fold` on trees with parameters (Content-Type, Content-Disposition).

`str()` of a MimeParameters computes its text from the values of the parameters (`__str__`, Lib/email/_header_value_parser.py:829-837), and `params` adds defects. EmailFold.lean reads the texts of a tree from its terminals. So the tree is folded with a stand-in for each MimeParameters: its text as one terminal, and terminals without text that carry the token types and defects below it. Its attributes hold what `params` gives, which is what `_fold_mime_parameters` reads. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace PyLean.TextLibs.Email.Fd

open PyLean.UnicodeObj PyLean.TextLibs.Email PyLean.TextLibs.Email.Fr

mutual
def ghost : Tok → List Tok
  | .term _ _ ty ds => [.term .ewws [] ty ds]
  | .node _ ty ks ds _ => .term .ewws [] ty ds :: ghostL ks
def ghostL : List Tok → List Tok
  | [] => []
  | k :: ks => ghost k ++ ghostL ks
end
/-- `str()` of a MimeParameters with these values (:829-837) -/
def mpText (ps : List (Str × Str)) : Str :=
  let j := ((ps.map fun p => if p.2.isEmpty then p.1 else p.1 ++ [61] ++ quoteString p.2).intersperse (S "; ")).flatten
  if j.isEmpty then [] else [32] ++ j
def pairAtts : List (Str × Str) → List (String × AV)
  | [] => []
  | p :: r => ("name", .s p.1) :: ("value", .s p.2) :: pairAtts r
def attPairs : List (String × AV) → List (Str × Str) × Option (String × Str)
  | ("name", .s n) :: ("value", .s v) :: r => ((n, v) :: (attPairs r).1, (attPairs r).2)
  | ("raises", .s c) :: ("text", .s m) :: _ => ([], some (String.ofList (c.map Char.ofNat), m))
  | _ => ([], none)
/-- The stand-in for a MimeParameters -/
def mpSeen (cfg : Cfg) (mp : Tok) : Tok :=
  let r := mimeParams cfg mp
  .node .mimeParameters "mime-parameters" (VT (mpText r.1) "mp-text" :: ghostL mp.kids ++ [.term .ewws [] "mp-defects" r.2.2.allDefects]) [] (pairAtts r.1 ++ match r.2.1 with | none => [] | some e => [("raises", .s (S e.cls)), ("text", .s e.msg)])
mutual
def seen (cfg : Cfg) : Tok → Tok
  | .term c s ty ds => .term c s ty ds
  | .node c ty ks ds a => if c = .mimeParameters then mpSeen cfg (.node c ty ks ds a) else .node c ty (seenL cfg ks) ds a
def seenL (cfg : Cfg) : List Tok → List Tok
  | [] => []
  | k :: ks => seen cfg k :: seenL cfg ks
end
mutual
/-- The exception of `str()` of an element: that of the first MimeParameters in it whose `params` raises -/
def strErr (cfg : Cfg) : Tok → Option EExc
  | .term .. => none
  | .node c ty ks ds a => if c = .mimeParameters then (mimeParams cfg (.node c ty ks ds a)).2.1 else strErrL cfg ks
def strErrL (cfg : Cfg) : List Tok → Option EExc
  | [] => none
  | k :: ks => (strErr cfg k).or (strErrL cfg ks)
end
/-- The first element whose `str()` raises, as what is in front of it and the exception. A MimeParameters is given to `_fold_mime_parameters` before its `str()` is asked for (:2923-2927) -/
def firstErr (cfg : Cfg) : List Tok → Option (List Tok × EExc)
  | [] => none
  | k :: ks => match (if k.ty = "mime-parameters" then none else strErr cfg k) with
    | some e => some ([], e)
    | none => (firstErr cfg ks).map fun r => (k :: r.1, r.2)
mutual
/-- MimeParameters stand only in lists of these classes, as the parsers place them -/
def okP : Tok → Bool
  | .term .. => true
  | .node c _ ks _ _ => c == .mimeParameters || !hasMpT.hasMpL ks || (([LC.plain, .contentType, .contentDisposition].contains c) && okPL ks)
def okPL : List Tok → Bool
  | [] => true
  | k :: ks => okP k && okPL ks
end
def withP (cfg : Cfg) : Cfg := { cfg with params := fun t => match t with | .node _ _ _ _ a => attPairs a | _ => ([], none) }
/-- `_refold_parse_tree(t, policy=policy)`, :2847-2856 -/
def foldP (cfg : Cfg) (pol : Pol) (n : Nat) (t : Tok) : FPy Str :=
  match t with
  | .term .. => outOf pol (refoldLines (withP cfg) pol n t)
  | .node c ty ks ds a =>
    if hasMpT.hasMpL ks && !okP (.node (if c = .mimeParameters then .unstructured else c) ty ks ds a) then .error .scope else
    match firstErr cfg ks with
    | none => outOf pol (refoldLines (withP cfg) pol n (.node c ty (seenL cfg ks) ds a))
    | some (pre, e) => match refoldLines (withP cfg) pol n (.node c ty (seenL cfg pre) ds a) with
      | .error x => .error x
      | .ok _ => .error (.base e)
/-- `BaseHeader.fold(policy=policy)`, Lib/email/headerregistry.py:225-251 -/
def headerFoldP (cfg : Cfg) (pol : Pol) (n : Nat) (name : Str) (t : Tok) : FPy Str := foldP cfg pol n (headerTree name t)

/-! ### Trees without parameters -/
mutual
theorem seen_none (cfg : Cfg) : ∀ t : Tok, hasMpT t = false → seen cfg t = t ∧ strErr cfg t = none
  | .term .., _ => ⟨rfl, rfl⟩
  | .node c ty ks ds a, h => by
    have hc : c ≠ .mimeParameters := by rintro rfl; simp [hasMpT] at h
    have h2 : hasMpT.hasMpL ks = false := by
      cases c <;> first | exact absurd rfl hc | (unfold hasMpT at h; exact h)
    have := seenL_none cfg ks h2
    unfold seen strErr; rw [if_neg hc, if_neg hc, this.1]; exact ⟨rfl, this.2.1⟩
theorem seenL_none (cfg : Cfg) : ∀ ks : List Tok, hasMpT.hasMpL ks = false → seenL cfg ks = ks ∧ strErrL cfg ks = none ∧ firstErr cfg ks = none
  | [], _ => ⟨rfl, rfl, rfl⟩
  | k :: ks, h => by
    unfold hasMpT.hasMpL at h; rw [Bool.or_eq_false_iff] at h
    obtain ⟨a, b⟩ := seen_none cfg k h.1; obtain ⟨c, d, e⟩ := seenL_none cfg ks h.2
    refine ⟨by unfold seenL; rw [a, c], by unfold strErrL; rw [b, d]; rfl, ?_⟩
    unfold firstErr; rw [b, e]; simp
end
theorem mp_kids {t : Tok} (h : hasMpT t = false) : hasMpT.hasMpL t.kids = false := by
  match t, h with
  | .term .., _ => rfl
  | .node c ty ks ds a, h => cases c <;> first | (simp [hasMpT] at h; done) | (unfold hasMpT at h; exact h)
theorem foldP_plain (cfg : Cfg) (pol : Pol) (n : Nat) (t : Tok) (h : hasMpT t = false) : foldP cfg pol n t = refoldParseTree (withP cfg) pol n t := by
  have k := mp_kids h
  have o : outOf pol (refoldLines (withP cfg) pol n t) = refoldParseTree (withP cfg) pol n t := by
    unfold refoldParseTree; rw [h]; simp only [Bool.false_eq_true, if_false]
    cases refoldLines (withP cfg) pol n t with
    | error e => rfl
    | ok ls => show Except.ok _ = _; rw [← ended_eq]; rfl
  match t, h, k, o with
  | .term .., _, _, o => exact o
  | .node c ty ks ds a, h, k, o =>
    obtain ⟨a1, _, a2⟩ := seenL_none cfg ks k
    unfold foldP; dsimp only; rw [show hasMpT.hasMpL ks = false from k, a1, a2]; exact o
theorem headerP_plain (cfg : Cfg) (pol : Pol) (n : Nat) (name : Str) (t : Tok) (h : hasMpT t = false) : headerFoldP cfg pol n name t = headerFold (withP cfg) pol n name t :=
  foldP_plain cfg pol n _ (headed_mp name t h)

theorem unstr_params (cfg : Cfg) : ∀ (n : Nat) (v : Str) (u : Tok), unstructLoop (withP cfg) n v u = unstructLoop cfg n v u
  | 0, _, _ => rfl
  | n + 1, [], _ => rfl
  | n + 1, c :: cs, u => by
    have ih := unstr_params cfg n
    unfold unstructLoop
    simp only [ih, show ewAttempt (withP cfg) (c :: cs) = ewAttempt cfg (c :: cs) from rfl]
/-- The law of texts holds for the fold of every tree -/
theorem textLawP : TextLaw headerFoldP := by
  intro cfg pol name w0 r h25 hn hN hw hr hR
  have mp : hasMpT (textTree w0 r) = false := by
    obtain ⟨_, f2, _⟩ := terms_facts _ (kids_mem hw fun p hp => ⟨(hr p hp).1, (hr p hp).2.2⟩)
    unfold textTree nod hasMpT; exact f2
  have L := textLaw_proven (withP cfg) pol name w0 r h25 hn hN hw hr hR
  refine ⟨(textLaw_proven cfg pol name w0 r h25 hn hN hw hr hR).1, fun n hn => ?_⟩
  rw [headerP_plain cfg pol n name _ mp]
  obtain ⟨ls, v, a, b, c, d, e, g⟩ := L.2 n hn
  refine ⟨ls, v, a, b, c, d, fun m hm => ?_, g⟩
  obtain ⟨u, x, y⟩ := e m hm
  exact ⟨u, by rw [← x]; exact (unstr_params cfg _ _ _).symm, y⟩

/-! ### Headers with parameters -/
/-- The elements in front of the parameters (`text`, `/`, `plain`, `;`): they can be written as they are -/
def Front (pol : Pol) (fs : List Tok) : Prop := hasMpT.hasMpL fs = false ∧ ∀ k ∈ fs, Fd.Plain pol k ∧ k.asEw = true
/-- The header is written as `name: ` and `str()` of the tree: no special character if there is a `vtext` (an encoded word in a quoted value), as the front ends with a semicolon, no character that has to be encoded, no line break, and room for all of it -/
def Whole (pol : Pol) (name : Str) (t : Tok) (s : Str) : Prop :=
  (t.hasTy "vtext" = true → hasSpecialNl s = false) ∧ hasNl s = false ∧ encodable pol.encoding s = true ∧ name.length + 2 + s.length ≤ limit pol
/-- A header `name: front parameters`, the tree being a ContentType or ContentDisposition of elements fs that can be written as they are and a MimeParameters mp, whose `params` gives the pairs ps, at least one, and raises nothing. The name, the front and a semicolon have room on a line, and so has a section of each parameter (`ParRoom`: the name, a section number and 31 more columns, in 78 and in the limit); no value has a lone surrogate that `urllib.parse.quote` cannot write. If the tree can be written as a whole (`Whole`), there is the one line `name: str(t)`. Else the lines are what `ParOut` says: `name: front`, a semicolon if none is there yet, and every parameter once and in order, as `name="value"`, as `name*=charset''value` or in sections whose pieces put together are the value, a blank in front of each and a semicolon in between; no line is over the limit, every line but the first starts with a blank, and there is one line if all of it has room there. Every line gets a `linesep` -/
def MimeLaw (f : HFold) : Prop := ∀ (cfg : Cfg) (pol : Pol) (n : Nat) (name : Str) (c : LC) (fs ks : List Tok) (ds d2 : List Defect) (a a2 : List (String × AV)) (mp' : Tok) (ps : List (Str × Str)),
  c = .contentType ∨ c = .contentDisposition → Front pol fs → Name name → (name ++ S ": " ++ semi (strs fs)).length ≤ limit pol →
  mimeParams cfg (.node .mimeParameters "mime-parameters" ks d2 a2) = (ps, none, mp') → ps ≠ [] →
  (∀ p ∈ ps, ParRoom pol.encoding (limit pol) p ∧ (∀ c ∈ p.2, c < 0x110000) ∧ p.2.length + 2 * fs.length + 20 ≤ n) → 2 * fs.length + 20 ≤ n →
  let t := Tok.node c c.defTy (fs ++ [.node .mimeParameters "mime-parameters" ks d2 a2]) ds a
  (Whole pol name t (strs fs ++ mpText ps) → f cfg pol n name t = .ok (name ++ S ": " ++ strs fs ++ mpText ps ++ pol.linesep)) ∧
  (¬ Whole pol name t (strs fs ++ mpText ps) → ∃ out, f cfg pol n name t = .ok (ended pol.linesep out) ∧ ParOut pol.encoding (limit pol) ps [] (name ++ S ": " ++ strs fs) out)

mutual
theorem ghost_str : ∀ t : Tok, strs (ghost t) = []
  | .term .. => rfl
  | .node _ ty ks ds a => by unfold ghost strs; rw [ghostL_str ks]; rfl
theorem ghostL_str : ∀ ks : List Tok, strs (ghostL ks) = []
  | [] => rfl
  | k :: ks => by unfold ghostL; rw [strs_append, ghost_str k, ghostL_str ks]; rfl
end
theorem hasTyL_app (ty : String) : ∀ a b : List Tok, hasTyL ty (a ++ b) = (hasTyL ty a || hasTyL ty b)
  | [], b => by simp [hasTyL]
  | k :: a, b => by simp only [List.cons_append, hasTyL, hasTyL_app ty a b, Bool.or_assoc]
mutual
theorem ghost_ty (ty : String) : ∀ t : Tok, hasTyL ty (ghost t) = t.hasTy ty
  | .term .. => by simp [ghost, hasTyL, Tok.hasTy]
  | .node _ ty' ks ds a => by unfold ghost hasTyL; rw [ghostL_ty ty ks]; simp [Tok.hasTy]
theorem ghostL_ty (ty : String) : ∀ ks : List Tok, hasTyL ty (ghostL ks) = hasTyL ty ks
  | [] => rfl
  | k :: ks => by unfold ghostL; rw [hasTyL_app, ghost_ty ty k, ghostL_ty ty ks]; simp [hasTyL]
end
theorem att_pairs : ∀ ps : List (Str × Str), attPairs (pairAtts ps ++ []) = (ps, none)
  | [] => by simp [pairAtts, attPairs]
  | p :: r => by have := att_pairs r; simp only [pairAtts, List.cons_append, attPairs, this]
theorem seenL_app (cfg : Cfg) : ∀ a b : List Tok, seenL cfg (a ++ b) = seenL cfg a ++ seenL cfg b
  | [], b => rfl
  | k :: a, b => by simp only [List.cons_append, seenL, seenL_app cfg a b]
theorem hasMpL_app : ∀ a b : List Tok, hasMpT.hasMpL (a ++ b) = (hasMpT.hasMpL a || hasMpT.hasMpL b)
  | [], b => by simp [hasMpT.hasMpL]
  | k :: a, b => by simp only [List.cons_append, hasMpT.hasMpL, hasMpL_app a b, Bool.or_assoc]
theorem strErrL_app (cfg : Cfg) : ∀ a b : List Tok, strErrL cfg (a ++ b) = (strErrL cfg a).or (strErrL cfg b)
  | [], b => by simp [strErrL]
  | k :: a, b => by simp only [List.cons_append, strErrL, strErrL_app cfg a b, Option.or_assoc]
theorem okPL_none : ∀ a : List Tok, hasMpT.hasMpL a = false → okPL a = true
  | [], _ => rfl
  | k :: a, h => by
    unfold hasMpT.hasMpL at h; rw [Bool.or_eq_false_iff] at h
    unfold okPL; rw [okPL_none a h.2, Bool.and_true]
    match k, h.1 with
    | .term .., _ => rfl
    | .node c ty ks ds a, h => have := mp_kids h; unfold okP; simp only [Tok.kids] at this; rw [this]; simp
theorem okPL_app : ∀ a b : List Tok, okPL (a ++ b) = (okPL a && okPL b)
  | [], b => by simp [okPL]
  | k :: a, b => by simp only [List.cons_append, okPL, okPL_app a b, Bool.and_assoc]
theorem fits_more (cfg : Cfg) (pol : Pol) (rest : List Item) : ∀ (ps : List Tok) (n : Nat) (l : Str) (st : WState), (l ++ strs ps).length ≤ pol.maxlen → (∀ p ∈ ps, Fd.Plain pol p) → st.want = false →
    ∃ st' : WState, st'.want = false ∧ st'.blocked = st.blocked ∧ refoldWith cfg pol (n + 2 * ps.length) (ps.map .t ++ rest) [l] st = refoldWith cfg pol n rest [l ++ strs ps] st'
  | [], n, l, st, _, _, hw => ⟨st, hw, rfl, by simp [strs]⟩
  | p :: r, n, l, st, hl, hp, hw => by
    obtain ⟨a, b, c, d⟩ := hp p (.head _)
    simp only [strs, List.length_append] at hl
    obtain ⟨st', w, bb, e⟩ := fits_more cfg pol rest r n (l ++ p.str) { st with lastWordIsEw := st.lastWordIsEw && !hasNonWsp p.str } (by simp only [List.length_append]; omega) (fun q hq => hp q (.tail _ hq)) hw
    refine ⟨st', w, bb, ?_⟩
    rw [List.map_cons, List.cons_append, show n + 2 * (p :: r).length = n + 2 * r.length + 1 + 1 by simp; omega]
    rw [step_plain cfg pol _ p _ _ _ a ⟨hw, by
      unfold wantOf; split
      · next h => exact d (by simpa using h)
      · exact c, by rw [enc_eq]; exact b⟩, tail_fit cfg pol _ _ _ _ _ (by simp) (by simp; omega)]
    simp only [List.dropLast_singleton, List.nil_append, List.getLast?_singleton, Option.getD_some]
    rw [e]; simp [strs]
theorem enc_cases (pol : Pol) : pol.encoding = S "us-ascii" ∨ pol.encoding = S "utf-8" := by unfold Pol.encoding; cases pol.utf8 <;> simp

theorem semi_name (name F : Str) : semi (name ++ S ": " ++ F) = name ++ S ": " ++ semi F := by
  have k : ((rstrip (name ++ S ": " ++ F)).getLast? = some 59) ↔ ((rstrip F).getLast? = some 59) := by
    unfold rstrip
    rw [List.getLast?_reverse, List.getLast?_reverse, List.reverse_append, List.dropWhile_append]
    by_cases e : (F.reverse.dropWhile isSpace).isEmpty = true
    · rw [if_pos e]; rw [List.isEmpty_iff] at e; rw [e]
      have : (name ++ S ": ").reverse = 32 :: 58 :: name.reverse := by simp [S]
      rw [this, List.dropWhile_cons, if_pos (by decide), List.dropWhile_cons, if_neg (by decide)]; simp
    · rw [if_neg e]
      cases h : F.reverse.dropWhile isSpace with
      | nil => rw [h] at e; simp at e
      | cons x y => simp
  unfold semi
  by_cases h : (rstrip F).getLast? = some 59
  · rw [if_pos h, if_pos (k.mpr h)]
  · rw [if_neg h, if_neg (fun x => h (k.mp x))]; simp
theorem mimeLaw_proven : MimeLaw headerFoldP := by
  intro cfg pol n name c fs ks ds d2 a a2 mp' ps hc hF hN hlen hmp hps hp hn
  unfold Whole
  rw [← limit_eq] at *
  generalize hmt : (Tok.node .mimeParameters "mime-parameters" ks d2 a2) = mp at *
  intro t
  have hmpT : hasMpT mp = true := by rw [← hmt]; rfl
  have hse : seen cfg mp = mpSeen cfg mp := by rw [← hmt]; unfold seen; simp
  have mpt : (mpSeen cfg mp).ty = "mime-parameters" := rfl
  have mps : (mpSeen cfg mp).str = mpText ps := by
    unfold mpSeen; rw [hmp]; simp only [Tok.str, strs_append, strs, ghostL_str]; simp [VT, Tok.str]
  have mpv : hasTyL "vtext" [mpSeen cfg mp] = hasTyL "vtext" [mp] := by
    unfold mpSeen; rw [← hmt]; simp only [hasTyL, Tok.hasTy, hasTyL_app, Tok.kids, ghostL_ty, VT]; simp
  have mpp : (withP cfg).params (mpSeen cfg mp) = (ps, none) := by
    unfold mpSeen withP; rw [hmp]; exact att_pairs ps
  have nn := List.length_pos_iff.mpr hN.1
  obtain ⟨sx, sxe⟩ := semi_pre (strs fs)
  have hl0 : name.length + 2 + (strs fs).length ≤ pol.maxlen := by rw [sxe] at hlen; simp [S] at hlen; omega
  -- the tree with the stand-in
  let t' := Tok.node c c.defTy (fs ++ [mpSeen cfg mp]) ds a
  have hcm : c ≠ .mimeParameters := by rcases hc with rfl | rfl <;> decide
  have fsn := seenL_none cfg fs hF.1
  have st' : seen cfg t = t' := by
    show seen cfg (.node c c.defTy (fs ++ [mp]) ds a) = _
    unfold seen; rw [if_neg hcm, seenL_app, fsn.1]; simp [seenL, hse, t']
  have er : strErr cfg t = none := by
    show strErr cfg (.node c c.defTy (fs ++ [mp]) ds a) = _
    unfold strErr; rw [if_neg hcm, strErrL_app, fsn.2.1]
    have : strErr cfg mp = none := by rw [← hmt]; unfold strErr; rw [if_pos rfl, hmt, hmp]
    simp [strErrL, this]
  have ok : okP t = true := by
    show okP (.node c c.defTy (fs ++ [mp]) ds a) = true
    have : okPL (fs ++ [mp]) = true := by rw [okPL_app, okPL_none fs hF.1]; rw [← hmt]; rfl
    unfold okP; rw [this]; rcases hc with rfl | rfl <;> simp
  have tstr : t'.str = strs fs ++ mpText ps := by
    show (Tok.node c c.defTy (fs ++ [mpSeen cfg mp]) ds a).str = _
    have : (Tok.node c c.defTy (fs ++ [mpSeen cfg mp]) ds a).str = strs (fs ++ [mpSeen cfg mp]) := by rcases hc with rfl | rfl <;> rfl
    rw [this, strs_append]; simp [strs, mps]
  have tvt : t'.hasTy "vtext" = t.hasTy "vtext" := by
    show (Tok.node c c.defTy (fs ++ [mpSeen cfg mp]) ds a).hasTy "vtext" = (Tok.node c c.defTy (fs ++ [mp]) ds a).hasTy "vtext"
    unfold Tok.hasTy; rw [hasTyL_app, hasTyL_app, mpv]
  have tty : t'.ty ≠ "mime-parameters" ∧ t'.ty ≠ "ptext" := by rcases hc with rfl | rfl <;> exact ⟨by simp [t', Tok.ty, LC.defTy], by simp [t', Tok.ty, LC.defTy]⟩
  have kn : t.kids ≠ [] := by show fs ++ [mp] ≠ []; simp
  -- the first two elements
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 6 + 1 := ⟨n - 7, by omega⟩
  have ne : encodable (if pol.utf8 = true then S "utf-8" else S "us-ascii") name = true := by
    cases pol.utf8 with
    | true =>
      simp only [if_true]; unfold encodable; rw [if_pos (by decide)]
      simp only [Bool.not_eq_true']; rw [List.any_eq_false]; intro c hc; have := hN.2 c hc; unfold isSurr; simp; omega
    | false =>
      simp only [Bool.false_eq_true, if_false]; unfold encodable; rw [if_neg (by decide)]
      rw [List.all_eq_true]; intro c hc; have := hN.2 c hc; simp; omega
  have p1 := label_plain pol name ne (word_nonl fun c hc => by have := hN.2 c hc; omega)
  have p2 := blank_plain pol
  have start : ∃ s2 : WState, s2.want = false ∧ s2.blocked = 0 ∧ headerFoldP cfg pol (k + 6 + 1) name t = outOf pol (refoldWith (withP cfg) pol (k + 2) [.t t'] [name ++ S ": "] s2) := by
    unfold headerFoldP
    rw [headed_eq]
    have hd : headed name t = [.node .plain "header-label" [VT name "header-name", VT [58] "header-sep"] [] [], .node .cfws "cfws" [WT [32] "fws"] [] [], t] := by
      unfold headed; rw [if_neg kn]; rfl
    rw [hd]
    unfold foldP; dsimp only
    have okh : okP (.node (if LC.plain = .mimeParameters then .unstructured else .plain) "header" [.node .plain "header-label" [VT name "header-name", VT [58] "header-sep"] [] [], .node .cfws "cfws" [WT [32] "fws"] [] [], t] [] []) = true := by
      rw [if_neg (by decide)]; unfold okP
      have : okPL [.node .plain "header-label" [VT name "header-name", VT [58] "header-sep"] [] [], .node .cfws "cfws" [WT [32] "fws"] [] [], t] = true := by
        simp [okPL, ok, okP, hasMpT.hasMpL, hasMpT, VT, WT]
      rw [this]; simp
    rw [okh, Bool.not_true, Bool.and_false]
    simp only [Bool.false_eq_true, if_false]
    have fe : firstErr cfg [.node .plain "header-label" [VT name "header-name", VT [58] "header-sep"] [] [], .node .cfws "cfws" [WT [32] "fws"] [] [], t] = none := by
      simp [firstErr, strErr, strErrL, VT, WT, er]
    rw [fe]
    have sq : seenL cfg [.node .plain "header-label" [VT name "header-name", VT [58] "header-sep"] [] [], .node .cfws "cfws" [WT [32] "fws"] [] [], t] = [.node .plain "header-label" [VT name "header-name", VT [58] "header-sep"] [] [], .node .cfws "cfws" [WT [32] "fws"] [] [], t'] := by
      simp [seenL, seen, VT, WT]; exact st'
    dsimp only; rw [sq, refoldLines]
    rw [if_pos (by rfl)]
    obtain ⟨s', w, b, e⟩ := fits_more (withP cfg) pol [.t t'] [.node .plain "header-label" [VT name "header-name", VT [58] "header-sep"] [] [], .node .cfws "cfws" [WT [32] "fws"] [] []] (k + 2) [] {} (by simp [strs, Tok.str, VT, WT]; omega) (by
      intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact p1
      · exact p2) rfl
    have sn : strs [.node .plain "header-label" [VT name "header-name", VT [58] "header-sep"] [] [], .node .cfws "cfws" [WT [32] "fws"] [] []] = name ++ S ": " := by simp [strs, Tok.str, VT, WT, S]
    rw [sn, List.nil_append] at e
    exact ⟨s', w, b, congrArg (outOf pol) e⟩
  obtain ⟨s2, w2, b2, start⟩ := start
  rw [start]
  -- the elements one by one
  have parts : ∀ N, k ≤ N → ∀ st3 : WState, st3.want = false → ∃ out, refoldWith (withP cfg) pol N ((fs ++ [mpSeen cfg mp]).map .t ++ []) [name ++ S ": "] st3 = .ok out ∧ ParOut pol.encoding pol.maxlen ps [] (name ++ S ": " ++ strs fs) out := by
    intro N hN st3 w3
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 2 + 2 * fs.length := ⟨N - 2 - 2 * fs.length, by omega⟩
    obtain ⟨s', w, b, e⟩ := fits_more (withP cfg) pol [.t (mpSeen cfg mp)] fs (M + 2) (name ++ S ": ") st3 (by simp [S]; omega) (fun p h => (hF.2 p h).1) w3
    have eq : (fs ++ [mpSeen cfg mp]).map Item.t ++ [] = fs.map Item.t ++ [.t (mpSeen cfg mp)] := by simp
    have rl : 0 < fs.length + 1 := by omega
    obtain ⟨out, g, po⟩ := par_loop (withP cfg) (mpSeen cfg mp) (M + 1) pol.maxlen pol.encoding (enc_cases pol) ps [] (name ++ S ": " ++ strs fs) hps (fun p h => ⟨(hp p h).1, (hp p h).2.1, by have := (hp p h).2.2; omega⟩) (by
      intro x hx; simp only [List.nil_append, List.mem_singleton] at hx; subst hx
      have : semi (name ++ S ": " ++ strs fs) = name ++ S ": " ++ semi (strs fs) := semi_name name (strs fs)
      rw [this]; exact hlen) (by intro x hx; simp at hx)
    refine ⟨out, ?_, po⟩
    rw [eq, e, refoldWith]
    rw [if_pos (by rw [mpt]; rfl)]
    have fm : foldMimeParams (withP cfg) (M + 1) (mpSeen cfg mp) [name ++ S ": " ++ strs fs] pol.maxlen pol.encoding = .ok out := by
      rw [← g]; unfold foldMimeParams withParams; rw [mpp]; rfl
    rw [fm]; rfl
  have wo : wantOf t' = true ↔ ¬ ((t.hasTy "vtext" = true → hasSpecialNl (strs fs ++ mpText ps) = false) ∧ hasNl (strs fs ++ mpText ps) = false) := by
    unfold wantOf; rw [tstr, tvt, beq_eq_false_iff_ne.mpr tty.2, Bool.false_or]
    have im : hasNl (strs fs ++ mpText ps) = true → hasSpecialNl (strs fs ++ mpText ps) = true := by
      unfold hasNl hasSpecialNl; simp only [List.any_eq_true]; rintro ⟨x, h1, h2⟩; exact ⟨x, h1, by simp at h2 ⊢; rcases h2 with h | h <;> simp [h]⟩
    cases t.hasTy "vtext" <;> cases h1 : hasSpecialNl (strs fs ++ mpText ps) <;> cases h2 : hasNl (strs fs ++ mpText ps) <;> simp_all
  have asE : ((fs ++ [mpSeen cfg mp]).any fun x => !x.asEw) = false := by
    rw [List.any_append, Bool.or_eq_false_iff]
    exact ⟨by rw [List.any_eq_false]; intro x hx; simp [(hF.2 x hx).2], by unfold mpSeen; rfl⟩
  have fine : ∀ out, ended pol.linesep out = ended pol.linesep out := fun _ => rfl
  refine ⟨fun ⟨h1, h2, h3, h4⟩ => ?_, fun hw => ?_⟩
  · have wf : wantOf t' = false := by cases h : wantOf t' with
      | false => rfl
      | true => exact absurd ⟨h1, h2⟩ (wo.mp h)
    rw [step_plain (withP cfg) pol (k + 1) t' [] _ s2 tty.1 ⟨w2, wf, by rw [tstr]; exact h3⟩, tail_fit _ _ _ _ _ _ _ (by simp) (by rw [tstr]; simp [S] at h4 ⊢; omega)]
    obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    simp [refoldWith, pure, Except.pure, outOf, ended, tstr]
  · by_cases wt : wantFull pol s2 t' = true
    · rw [refoldWith_step _ pol (k + 1) t' _ _ _ tty.1, if_pos (by rw [wt, b2]; rfl)]
      obtain ⟨out, e, po⟩ := parts (k + 1) (by omega) { s2 with want := false } rfl
      refine ⟨out, ?_, po⟩
      show outOf pol (wantArm (withP cfg) pol (k + 1) (.node c c.defTy (fs ++ [mpSeen cfg mp]) ds a) _ [] _ s2) = _
      unfold wantArm; dsimp only; rw [asE]
      simp only [Bool.false_eq_true, if_false]
      rw [e]; rfl
    · have wt' := wt
      unfold wantFull at wt'; rw [w2] at wt'
      simp only [Bool.false_or, Bool.or_eq_true, not_or, Bool.not_eq_true', Bool.not_eq_true, Bool.not_eq_false] at wt'
      rw [step_plain (withP cfg) pol (k + 1) t' [] _ s2 tty.1 ⟨w2, wt'.1, wt'.2⟩]
      have nf : pol.maxlen < t'.str.length + (name ++ S ": ").length := by
        rw [tstr]
        have : ¬ wantOf t' = true := by rw [wt'.1]; decide
        rw [wo] at this
        rw [tstr] at wt'
        by_cases hh : name.length + 2 + (strs fs ++ mpText ps).length ≤ pol.maxlen
        · exact absurd ⟨(Classical.not_not.mp this).1, (Classical.not_not.mp this).2, wt'.2, hh⟩ hw
        · simp [S] at hh ⊢; omega
      rw [tail_noroom _ _ _ _ _ _ _ (by simp) ⟨by simpa using nf, .inl (by rcases hc with rfl | rfl <;> rfl)⟩]
      obtain ⟨out, e, po⟩ := parts k (by omega) s2 w2
      refine ⟨out, ?_, po⟩
      show outOf pol (tailRest (withP cfg) pol k (.node c c.defTy (fs ++ [mpSeen cfg mp]) ds a) _ [] _ s2) = _
      unfold tailRest; dsimp only
      have q1 : (c.defTy == "bare-quoted-string") = false ∧ (c.defTy == "comment") = false ∧ (Tok.node c c.defTy (fs ++ [mpSeen cfg mp]) ds a).asEw = true := by rcases hc with rfl | rfl <;> exact ⟨by decide, by decide, rfl⟩
      rw [q1.1, q1.2.1, q1.2.2]
      simp only [Bool.false_eq_true, if_false, Bool.not_true]
      rw [e]; rfl

/-! ### The dispatch, for every tree -/
/-- MimeParameters stand in the tree as the parsers place them: in the header, in the ContentType or ContentDisposition -/
def Placed (t : Tok) : Prop := hasMpT.hasMpL t.kids = false ∨ (okP t = true ∧ t.clsName ≠ "MimeParameters")
/-- `_refold_parse_tree(t, policy=policy)`, with n large enough. The elements of t, a MimeParameters among them by its text (`seenL`), are folded, from one empty line on, by `_refold_with_ew` if the class of t allows encoded words, else by `_refold_without_ew` with the limit `max_line_length`, or `sys.maxsize` for 0; every line gets a `linesep`, the last one too, and an exception comes out. If the `str()` of an element raises (`params` of a MimeParameters in it), the elements in front of it are folded, and then that exception comes, unless the folding raised one. If every element is Plain (for a class without encoded words: can be encoded) and all their texts fit on one line, the result is these texts one after the other, and one `linesep`. In a class without encoded words, a first element that is not ASCII raises HeaderWriteError if the policy is not utf8, unless it has an UndecodableBytesDefect. A tree without a MimeParameters is folded as it is -/
def TreeLaw (f : Fold) : Prop := ∀ (cfg : Cfg) (pol : Pol) (n : Nat) (t : Tok), Placed t →
  let lines := fun ks : List Tok => if t.asEw = true then refoldWith (withP cfg) pol n (ks.map .t) [[]] {} else refoldWithout pol (limit pol) n ks [[]]
  (firstErr cfg t.kids = none → f cfg pol (n + 1) t = outOf pol (lines (seenL cfg t.kids))) ∧
  (∀ pre e, firstErr cfg t.kids = some (pre, e) → f cfg pol (n + 1) t = match lines (seenL cfg pre) with | .ok _ => .error (.base e) | .error x => .error x) ∧
  (firstErr cfg t.kids = none → 2 * t.kids.length < n → (strs (seenL cfg t.kids)).length ≤ limit pol →
    (∀ p ∈ seenL cfg t.kids, if t.asEw = true then Plain pol p else encodable (if pol.utf8 = true then S "utf-8" else S "us-ascii") p.str = true) →
    f cfg pol (n + 1) t = .ok (strs (seenL cfg t.kids) ++ pol.linesep)) ∧
  (∀ p r, t.asEw = false → hasMpT p = false → t.kids = p :: r → 0 < n → pol.utf8 = false → encodable (S "us-ascii") p.str = false → undecodable p = false →
    f cfg pol (n + 1) t = .error (.hwe (S "Non-ASCII " ++ S p.ty ++ S " '" ++ p.str ++ S "' is invalid under current policy setting (utf8=False)"))) ∧
  (hasMpT t = false → firstErr cfg t.kids = none ∧ seenL cfg t.kids = t.kids)
theorem seenL_len (cfg : Cfg) : ∀ ks : List Tok, (seenL cfg ks).length = ks.length
  | [] => rfl
  | k :: ks => by simp only [seenL, List.length_cons, seenL_len cfg ks]
theorem lines_eq (cfg : Cfg) (pol : Pol) (n : Nat) (c : LC) (ty : String) (ks ks' : List Tok) (ds : List Defect) (a : List (String × AV)) :
    refoldLines (withP cfg) pol (n + 1) (.node c ty ks' ds a) = if (Tok.node c ty ks ds a).asEw = true then refoldWith (withP cfg) pol n (ks'.map .t) [[]] {} else refoldWithout pol (limit pol) n ks' [[]] := by
  rw [refoldLines]; rfl
theorem without_first (pol : Pol) (n : Nat) (p : Tok) (r : List Tok) (h : 0 < n) (u : pol.utf8 = false) (ne : encodable (S "us-ascii") p.str = false) (nu : undecodable p = false) :
    refoldWithout pol (limit pol) n (p :: r) [[]] = .error (nonAsciiErr p) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact refoldWithoutSpec_proven.2.1 pol (limit pol) m p r [[]] u (by rw [enc_eq, u]; exact ne) nu
theorem treeLaw_proven : TreeLaw foldP := by
  intro cfg pol n t hP
  match t, hP with
  | .term .., _ =>
    intro lines
    refine ⟨fun _ => rfl, fun pre e h => by simp [firstErr, Tok.kids] at h, fun _ hn hl _ => ?_, fun p r _ _ h => by simp [Tok.kids] at h, fun _ => ⟨rfl, rfl⟩⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    unfold foldP; dsimp only; rw [refoldLines]
    simp only [Tok.kids, List.map_nil, seenL, strs]
    split <;> rfl
  | .node c ty ks ds a, hP =>
    intro lines
    have E : firstErr cfg ks = none → foldP cfg pol (n + 1) (.node c ty ks ds a) = outOf pol (lines (seenL cfg ks)) := fun h => by
      unfold foldP; dsimp only
      rw [if_neg (by
        rcases hP with h | ⟨h, h2⟩
        · simp only [Tok.kids] at h; rw [h]; simp
        · rw [if_neg (by rintro rfl; exact h2 rfl), h]; simp), h]
      dsimp only; rw [lines_eq cfg pol n c ty ks]
    refine ⟨E, fun pre e h => ?_, fun h hn hl hp => ?_, fun p r ha hmp hk h0 u ne nu => ?_, fun h => ⟨(seenL_none cfg _ (mp_kids h)).2.2, (seenL_none cfg _ (mp_kids h)).1⟩⟩
    · unfold foldP; dsimp only
      simp only [Tok.kids] at h
      rw [if_neg (by
        rcases hP with h | ⟨h, h2⟩
        · simp only [Tok.kids] at h; rw [h]; simp
        · rw [if_neg (by rintro rfl; exact h2 rfl), h]; simp), h]
      dsimp only; rw [lines_eq cfg pol n c ty ks]
      show (match lines (seenL cfg pre) with | .error x => _ | .ok _ => _) = _
      cases lines (seenL cfg pre) <;> rfl
    · rw [E h]; show outOf pol (if (Tok.node c ty ks ds a).asEw = true then _ else _) = _
      simp only [Tok.kids] at hn hl hp ⊢
      cases e : (Tok.node c ty ks ds a).asEw with
      | true =>
        rw [if_pos rfl, with_fits (withP cfg) pol _ n [] {} (by rw [seenL_len]; exact hn) (by rw [limit_eq]; simpa using hl) (fun p hp' => by have := hp p hp'; rw [if_pos e] at this; exact this) rfl]; rfl
      | false =>
        rw [if_neg (by decide), ← limit_eq, without_fits pol _ n [] (by rw [seenL_len]; exact hn) (by rw [limit_eq]; simpa using hl) (fun p hp' => by have := hp p hp'; rw [if_neg (by rw [e]; decide), ← enc_eq] at this; exact this)]; rfl
    · simp only [Tok.kids] at hk; subst hk
      have sp := (seen_none cfg p hmp).1
      have L : lines (seenL cfg (p :: r)) = .error (nonAsciiErr p) := by
        show (if _ then _ else _) = _
        rw [if_neg (by rw [ha]; decide)]; unfold seenL; rw [sp]; exact without_first pol n p _ h0 u ne nu
      cases fe : firstErr cfg (p :: r) with
      | none => rw [E fe, L]; rfl
      | some q =>
        obtain ⟨pre, e⟩ := q
        obtain ⟨pre', hpre⟩ : ∃ pre', pre = p :: pre' := by
          unfold firstErr at fe; rw [(seen_none cfg p hmp).2] at fe
          simp only [ite_self] at fe
          cases g : firstErr cfg r with
          | none => rw [g] at fe; simp at fe
          | some q => rw [g] at fe; simp at fe; exact ⟨q.1, fe.1.symm⟩
        subst hpre
        unfold foldP; dsimp only
        rw [if_neg (by
          rcases hP with h | ⟨h, h2⟩
          · simp only [Tok.kids] at h; rw [h]; simp
          · rw [if_neg (by rintro rfl; exact h2 rfl), h]; simp), fe]
        dsimp only; rw [lines_eq cfg pol n c ty (p :: r), if_neg (by rw [ha]; decide)]
        unfold seenL; rw [sp, without_first pol n p _ h0 u ne nu]; rfl
end PyLean.TextLibs.Email.Fd
