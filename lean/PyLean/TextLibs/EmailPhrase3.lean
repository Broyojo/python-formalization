import PyLean.TextLibs.EmailPhrase2

/-!
`get_phrase` (:1447-1493, CPython 3.15.2): the splice condition of :1475-1481 on the cases
`PhraseEwSpliceSpec` leaves out (CFWS with a comment between two encoded words, a plain atom
before an encoded word), and a quoted string after the first word.
-/

namespace PyLean.TextLibs.Email

open PyLean.UnicodeObj

def Seg.isCm : Seg → Bool
  | .cm _ => true
  | .ws _ => false

/-- A CFWS list has a comment element exactly when its pieces have a comment. -/
theorem segToks_comment : ∀ {gs : List Seg} {cs : List Tok}, SegToks gs cs →
    cs.any (fun x => x.ty == "comment") = gs.any Seg.isCm
  | [], [], _ => rfl
  | .ws w :: _, _ :: _, ⟨hk, h⟩ => by
    simp only [SegTok] at hk; subst hk
    have e : ((WT w "fws").ty == "comment") = false := by simp [WT, Tok.ty]
    simp only [List.any_cons, e, Bool.false_or, Seg.isCm]
    exact segToks_comment h
  | .cm _ :: _, _ :: _, ⟨hk, _⟩ => by
    simp [Seg.isCm, hk.1]
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

/-- The first word's `Atom` (an encoded word and the CFWS list `cs` after it), with the CFWS list
replaced by `EWWhiteSpaceTerminal(<the atom>, 'fws')` when `splice` (:1482-1483). -/
def firstAtom (t1 : Tok) (cs : List Tok) (splice : Bool) : Tok :=
  let a := Tok.node .atom "atom" [t1, .node .cfws "cfws" cs [] []] [] []
  if splice then .node .atom "atom" [t1, ewws a] [] [] else a

theorem follows_ew (gs : List Seg) (X : Str) : Follows gs (61 :: 63 :: X) :=
  .inr ⟨by simp [headIs]; decide, fun _ => by simp [headIs]; decide⟩

theorem follows_dq (gs : List Seg) (X : Str) : Follows gs (34 :: X) :=
  .inr ⟨by simp [headIs]; decide, fun _ => by simp [headIs]; decide⟩

theorem atext_noLeader {m : Str} (h : AtextRun m) : headIs isCfwsLeader m = false := by
  obtain ⟨hne, hm⟩ := h
  cases m with
  | nil => exact absurd rfl hne
  | cons c t =>
    have hc := hm c (by simp)
    simp only [headIs]
    simp only [isAtomEnd, Bool.or_eq_false_iff] at hc
    simp only [isCfwsLeader, hc.2, Bool.false_or]
    cases h40 : (c == 40)
    · rfl
    · have : c = 40 := by simpa using h40
      subst this
      exact absurd hc.1 (by decide)

/-- The splice condition of `get_phrase` (:1475-1481), on its two refusing sides as well as the
splicing one. For every `_ew.decode` (`cfg`):
* two encoded words `e1`, `e2` that `get_encoded_word` reads, separated by any non-empty CFWS
  `mid` and followed by CFWS `post` and a rest `r` that is empty or starts with a `PHRASE_ENDS`
  character: the `Phrase` holds two `Atom`s, and the first atom's CFWS list (`cs`, one element per
  piece of `mid`) is replaced by `EWWhiteSpaceTerminal(<first atom>, 'fws')` exactly when `mid`
  holds no comment (`not phrase[-1][-1].comments`);
* a plain atom `m` (atext not starting with `=?`) with non-empty CFWS `mid` after it, then such an
  encoded word: nothing is spliced (`phrase[-1][-2]` is not an encoded word);
* with `_ew.decode` rejecting everything, an atom `m` with optional CFWS `mid`, then a quoted
  string of `s`: the `Phrase` is the `Atom` and the `QuotedString`, whose bare quoted string has
  value `s` (no splice: `token[0]` is not an encoded word);
* two encoded words with nothing between them (`=?utf-8?q?a?==?utf-8?q?b?=`): the first `Atom`
  is the encoded word alone, so `len(phrase[-1]) > 1` (:1478) is false and the phrase is the two
  atoms, with no splice and no `IndexError` from `phrase[-1][-2]`. -/
def PhraseSpliceCases : Prop :=
  (∀ (cfg : Cfg) (n : Nat) (e1 : Str) (mid : List Seg) (e2 : Str) (post : List Seg) (r : Str)
      (t1 t2 : Tok),
    startsWith e1 (S "=?") = true → startsWith e2 (S "=?") = true → mid ≠ [] → SegsOk mid →
    getEncodedWord cfg (e1 ++ segsText mid ++ e2 ++ segsText post ++ r) "vtext" =
      .ok (t1, segsText mid ++ e2 ++ segsText post ++ r) →
    getEncodedWord cfg (e2 ++ segsText post ++ r) "vtext" = .ok (t2, segsText post ++ r) →
    OptCfws post r → (r = [] ∨ headIs isPhraseEnd r = true) →
    (segsText mid).length + (segsText post).length + 2 < n →
    ∃ cs kpost, getPhrase cfg n (e1 ++ segsText mid ++ e2 ++ segsText post ++ r) =
        .ok (.node .phrase "phrase" [firstAtom t1 cs (!mid.any Seg.isCm),
          .node .atom "atom" (t2 :: kpost) [] []] [] [], r) ∧
      SegToks mid cs ∧ CfwsToks post kpost) ∧
  (∀ (cfg : Cfg) (n : Nat) (m : Str) (mid : List Seg) (e2 : Str) (post : List Seg) (r : Str)
      (t2 : Tok),
    AtextRun m → startsWith m (S "=?") = false → startsWith e2 (S "=?") = true → mid ≠ [] →
    SegsOk mid →
    getEncodedWord cfg (e2 ++ segsText post ++ r) "vtext" = .ok (t2, segsText post ++ r) →
    OptCfws post r → (r = [] ∨ headIs isPhraseEnd r = true) →
    (segsText mid).length + (segsText post).length + 2 < n →
    ∃ ds cs kpost, getPhrase cfg n (m ++ segsText mid ++ e2 ++ segsText post ++ r) =
        .ok (.node .phrase "phrase" [.node .atom "atom" [.term .val m "atext" ds,
          .node .cfws "cfws" cs [] []] [] [], .node .atom "atom" (t2 :: kpost) [] []] [] [], r) ∧
      XtextDefects m ds ∧ SegToks mid cs ∧ CfwsToks post kpost) ∧
  (∀ (cfg : Cfg) (n : Nat) (m : Str) (mid : List Seg) (s : Str) (post : List Seg) (r : Str),
    (∀ x, cfg.dec x = .caught) → AtextRun m → startsWith m (S "=?") = false →
    (mid ≠ [] → SegsOk mid) → OptCfws post r → (r = [] ∨ headIs isPhraseEnd r = true) →
    s.length + 2 < n → (segsText mid).length + (segsText post).length + 2 < n →
    ∃ ds kmid b kpost, getPhrase cfg n (m ++ segsText mid ++ quoteString s ++ segsText post ++ r) =
        .ok (.node .phrase "phrase" [.node .atom "atom" (.term .val m "atext" ds :: kmid) [] [],
          .node .quotedString "quoted-string" (b :: kpost) [] []] [] [], r) ∧
      XtextDefects m ds ∧ CfwsToks mid kmid ∧ b.str = quoteString s ∧ b.value = .ok s ∧
      CfwsToks post kpost) ∧
  (∀ (cfg : Cfg) (n : Nat) (e1 e2 : Str) (post : List Seg) (r : Str) (t1 t2 : Tok),
    startsWith e1 (S "=?") = true → startsWith e2 (S "=?") = true →
    getEncodedWord cfg (e1 ++ e2 ++ segsText post ++ r) "vtext" = .ok (t1, e2 ++ segsText post ++ r) →
    getEncodedWord cfg (e2 ++ segsText post ++ r) "vtext" = .ok (t2, segsText post ++ r) →
    OptCfws post r → (r = [] ∨ headIs isPhraseEnd r = true) →
    (segsText post).length + 2 < n →
    ∃ kpost, getPhrase cfg n (e1 ++ e2 ++ segsText post ++ r) =
        .ok (.node .phrase "phrase" [.node .atom "atom" [t1] [] [],
          .node .atom "atom" (t2 :: kpost) [] []] [] [], r) ∧ CfwsToks post kpost)

theorem phraseSpliceCases_proven : PhraseSpliceCases := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro cfg n e1 mid e2 post r t1 t2 hs1 hs2 hne hok h1 h2 hpost hr hn
    obtain ⟨e2', rfl⟩ := startsWith_eq_head hs2
    obtain ⟨e1', rfl⟩ := startsWith_eq_head hs1
    have hmid : OptCfws mid (61 :: 63 :: e2' ++ segsText post ++ r) :=
      .inr ⟨hne, hok, follows_ew mid _⟩
    obtain ⟨kpre1, kpost1, w1, w2, w3⟩ := wordSpec_proven.2.2.2.2.1 cfg n [] (61 :: 63 :: e1' ++
      segsText mid ++ (61 :: 63 :: e2' ++ segsText post ++ r)) t1 mid
      (61 :: 63 :: e2' ++ segsText post ++ r)
      (.inl ⟨rfl, rfl⟩) rfl (by simpa [List.append_assoc] using h1) hmid
      (by simp [segsText]; omega)
    simp only [CfwsToks] at w2; subst w2
    cases mid with
    | nil => exact absurd rfl hne
    | cons g gs =>
    obtain ⟨cs, rfl, hcs⟩ := w3
    obtain ⟨n1, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨kpre2, kpost2, v1, v2, v3⟩ := wordSpec_proven.2.2.2.2.1 cfg n1 [] (61 :: 63 :: e2' ++
      segsText post ++ r) t2 post r (.inl ⟨rfl, rfl⟩) rfl (by simpa [List.append_assoc] using h2)
      hpost (by simp [segsText]; omega)
    simp only [CfwsToks] at v2; subst v2
    refine ⟨cs, kpost2, ?_, hcs, v3⟩
    obtain ⟨ks1, ds1, a1, rfl⟩ := ew_node h1
    obtain ⟨ks2, ds2, a2, rfl⟩ := ew_node h2
    unfold getPhrase
    simp only [segsText, List.nil_append, List.append_assoc, List.cons_append] at w1 v1 ⊢
    rw [w1]
    simp only [mkL, LC.defTy, Tok.push, List.nil_append]
    simp only [phraseLoop, show isPhraseEnd 61 = false from rfl, show (61 == 46) = false from rfl,
      Bool.false_eq_true, ↓reduceIte]
    rw [v1]
    simp only [bind, Except.bind]
    have hx : ewAfterEw (Tok.node .atom "atom" (Tok.node .encodedWord "encoded-word" ks2 ds2 a2 :: kpost2) [] [])
        [Tok.node .atom "atom" [Tok.node .encodedWord "encoded-word" ks1 ds1 a1,
          Tok.node .cfws "cfws" cs [] []] [] []] = .ok (!(g :: gs).any Seg.isCm) := by
      simp only [ewAfterEw, Tok.kids, List.head?, Tok.ty, List.isEmpty, List.getLast?,
        List.length, List.getD, Tok.kids]
      rw [← segToks_comment hcs]
      rfl
    simp only [Tok.kids]
    rw [hx]
    cases hc : (g :: gs).any Seg.isCm
    · simp only [Bool.not_false, ↓reduceIte, pure, Except.pure, Tok.kids, Tok.setKids, Tok.push]
      rw [phraseLoop_end cfg (by omega) hr]
      simp [firstAtom]
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Tok.push]
      rw [phraseLoop_end cfg (by omega) hr]
      simp [firstAtom]
  · intro cfg n m mid e2 post r t2 ha hm hs2 hne hok h2 hpost hr hn
    obtain ⟨e2', rfl⟩ := startsWith_eq_head hs2
    have hmid : OptCfws mid (61 :: 63 :: e2' ++ segsText post ++ r) :=
      .inr ⟨hne, hok, follows_ew mid _⟩
    obtain ⟨ds, kpre1, kpost1, w1, wd, w2, w3⟩ := wordSpec_proven.2.2.2.1 cfg n [] m mid
      (61 :: 63 :: e2' ++ segsText post ++ r) (.inl ⟨rfl, atext_noLeader ha⟩) ha (.inl hm) hmid
      (fun h => absurd h hne) (by simp [segsText]; omega)
    simp only [CfwsToks] at w2; subst w2
    cases mid with
    | nil => exact absurd rfl hne
    | cons g gs =>
    obtain ⟨cs, rfl, hcs⟩ := w3
    obtain ⟨n1, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨kpre2, kpost2, v1, v2, v3⟩ := wordSpec_proven.2.2.2.2.1 cfg n1 [] (61 :: 63 :: e2' ++
      segsText post ++ r) t2 post r (.inl ⟨rfl, rfl⟩) rfl (by simpa [List.append_assoc] using h2)
      hpost (by simp [segsText]; omega)
    simp only [CfwsToks] at v2; subst v2
    refine ⟨ds, cs, kpost2, ?_, wd, hcs, v3⟩
    obtain ⟨ks2, ds2, a2, rfl⟩ := ew_node h2
    unfold getPhrase
    simp only [segsText, List.nil_append, List.append_assoc, List.cons_append] at w1 v1 ⊢
    rw [w1]
    simp only [mkL, LC.defTy, Tok.push, List.nil_append]
    simp only [phraseLoop, show isPhraseEnd 61 = false from rfl, show (61 == 46) = false from rfl,
      Bool.false_eq_true, ↓reduceIte]
    rw [v1]
    simp only [bind, Except.bind]
    have hx : ewAfterEw (Tok.node .atom "atom" (Tok.node .encodedWord "encoded-word" ks2 ds2 a2 :: kpost2) [] [])
        [Tok.node .atom "atom" [.term .val m "atext" ds, Tok.node .cfws "cfws" cs [] []] [] []] =
        .ok false := by
      simp [ewAfterEw, Tok.kids, Tok.ty] <;> rfl
    simp only [Tok.kids]
    rw [hx]
    simp only [Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Tok.push]
    rw [phraseLoop_end cfg (by omega) hr]
    rfl
  · intro cfg n m mid s post r hc ha hm hmo hpost hr hs hn
    have hmid : OptCfws mid (quoteString s ++ segsText post ++ r) := by
      by_cases hne : mid = []
      · subst hne
        exact .inl ⟨rfl, by simp [quoteString, headIs]; decide⟩
      · exact .inr ⟨hne, hmo hne, by simpa [quoteString] using follows_dq mid _⟩
    obtain ⟨ds, kpre1, kmid, w1, wd, w2, w3⟩ := wordSpec_proven.2.2.2.1 cfg n [] m mid
      (quoteString s ++ segsText post ++ r) (.inl ⟨rfl, atext_noLeader ha⟩) ha (.inl hm) hmid
      (fun _ => .inr (by simp [quoteString, headIs]; decide)) (by simp [segsText]; omega)
    simp only [CfwsToks] at w2; subst w2
    obtain ⟨n1, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨b, kpre2, kpost, v1, vb1, vb2, v2, v3⟩ := wordSpec_proven.2.2.2.2.2.2 cfg n1 [] s post r
      hc (.inl ⟨rfl, by simp [quoteString, headIs]; decide⟩) hpost (by omega)
      (by simp [segsText]; omega)
    simp only [CfwsToks] at v2; subst v2
    refine ⟨ds, kmid, b, kpost, ?_, wd, w3, vb1, vb2, v3⟩
    unfold getPhrase
    simp only [segsText, List.nil_append, List.append_assoc] at w1 v1 ⊢
    rw [w1]
    simp only [mkL, LC.defTy, Tok.push, List.nil_append]
    rw [quoteString_head] at v1 ⊢
    simp only [phraseLoop, show isPhraseEnd 34 = false from rfl, show (34 == 46) = false from rfl,
      Bool.false_eq_true, ↓reduceIte]
    rw [v1]
    simp only [bind, Except.bind]
    have hx : ewAfterEw (Tok.node .quotedString "quoted-string" (b :: kpost) [] [])
        [Tok.node .atom "atom" (.term .val m "atext" ds :: kmid) [] []] = .ok false := by
      cases mid with
      | nil =>
        simp only [CfwsToks] at w3; subst w3
        simp [ewAfterEw, Tok.kids, Tok.ty] <;> rfl
      | cons g gs =>
        obtain ⟨cs, rfl, -⟩ := w3
        simp [ewAfterEw, Tok.kids, Tok.ty] <;> rfl
    simp only [Tok.kids]
    rw [hx]
    simp only [Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Tok.push]
    rw [phraseLoop_end cfg (by omega) hr]
    rfl
  · intro cfg n e1 e2 post r t1 t2 hs1 hs2 h1 h2 hpost hr hn
    obtain ⟨e2', rfl⟩ := startsWith_eq_head hs2
    obtain ⟨e1', rfl⟩ := startsWith_eq_head hs1
    have hmid : OptCfws [] (61 :: 63 :: e2' ++ segsText post ++ r) :=
      .inl ⟨rfl, by simp [headIs]; decide⟩
    obtain ⟨kpre1, kpost1, w1, w2, w3⟩ := wordSpec_proven.2.2.2.2.1 cfg n [] (61 :: 63 :: e1' ++
      segsText [] ++ (61 :: 63 :: e2' ++ segsText post ++ r)) t1 []
      (61 :: 63 :: e2' ++ segsText post ++ r)
      (.inl ⟨rfl, rfl⟩) rfl (by simpa [segsText, List.append_assoc] using h1) hmid
      (by simp [segsText]; omega)
    simp only [CfwsToks] at w2 w3; subst w2; subst w3
    obtain ⟨n1, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨kpre2, kpost2, v1, v2, v3⟩ := wordSpec_proven.2.2.2.2.1 cfg n1 [] (61 :: 63 :: e2' ++
      segsText post ++ r) t2 post r (.inl ⟨rfl, rfl⟩) rfl (by simpa [List.append_assoc] using h2)
      hpost (by simp [segsText]; omega)
    simp only [CfwsToks] at v2; subst v2
    refine ⟨kpost2, ?_, v3⟩
    obtain ⟨ks1, ds1, a1, rfl⟩ := ew_node h1
    obtain ⟨ks2, ds2, a2, rfl⟩ := ew_node h2
    unfold getPhrase
    simp only [segsText, List.nil_append, List.append_nil, List.append_assoc, List.cons_append]
      at w1 v1 ⊢
    rw [w1]
    simp only [mkL, LC.defTy, Tok.push, List.nil_append]
    simp only [phraseLoop, show isPhraseEnd 61 = false from rfl, show (61 == 46) = false from rfl,
      Bool.false_eq_true, ↓reduceIte]
    rw [v1]
    simp only [bind, Except.bind]
    -- `len(phrase[-1]) > 1` fails: the first atom is the encoded word alone.
    have hx : ewAfterEw (Tok.node .atom "atom" (Tok.node .encodedWord "encoded-word" ks2 ds2 a2 :: kpost2) [] [])
        [Tok.node .atom "atom" [Tok.node .encodedWord "encoded-word" ks1 ds1 a1] [] []] = .ok false := by
      simp [ewAfterEw, Tok.kids, Tok.ty]; rfl
    simp only [Tok.kids]
    rw [hx]
    simp only [Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Tok.push]
    rw [phraseLoop_end cfg (by omega) hr]
    rfl

end PyLean.TextLibs.Email
