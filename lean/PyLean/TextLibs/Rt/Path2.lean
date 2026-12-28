import PyLean.TextLibs.Rt.Path

/-! The laws of `suffixes`, `_parse_pattern` and `as_uri` -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxRecDepth 100000
namespace PyLean.TextLibs.Rt

open PyLean PyLean.TextLibs.Sh
open PyLean.CoreLibs.Cli (raise tryX cs bind_run pure_run raise_run)

rtable purT
@[rrun] theorem cs_dot : cs "." = [46] := rfl
@[rrun] theorem cs_slash : cs "/" = [47] := rfl
/-- In `u1` the steps run no code of the file; in `u2` `self.is_absolute()` is the mirrored body. -/
abbrev u1 (fs : T → T) : World St V := vW (also (purT fs) base) cmps
def absT (fs : T → T) (n : String) (a : List V) : Option (Mv V) := match n, a with
  | "_.is_absolute()", [x] => some (Pl.isAbsolute (u1 fs) x)
  | _, _ => none
rtable absT
abbrev u2 (fs : T → T) : World St V := vW (also (absT fs) (also (purT fs) base)) cmps
/-- Collecting with a pass that gives something for each text -/
theorem each_map {β : Type} {body : List β → V → Mv (List β)} {G : T → List β} (hb : ∀ b t s, body b (.str t) s = (.ok (b ++ G t), s)) : ∀ (l : List T) (b : List β) (s : St), eachX body (l.map .str) b s = (.ok (b ++ l.flatMap G), s)
  | [], b, s => by simp [eachX]; rfl
  | t :: l, b, s => by rw [List.map_cons, eachX, bind_run, hb]; dsimp only; rw [each_map hb l]; simp

/-! ### `suffixes` -/

/-- `suffixes` for the name `t` of a path. A name is some dots, a first piece, and pieces with a dot before each, where no piece has a dot in it, and there are no more pieces if the first is empty (so all dots at the beginning are in the first part). The result is the list of the pieces after the first, each with its dot; so what stands before the suffixes is the dots and the first piece. Nothing changes. -/
def SuffixesLaw (f : V → Mv V) : Prop := ∀ (s : St) (k d : Nat) (first : T) (l : List T), 46 ∉ first → (∀ x ∈ l, 46 ∉ x) → (first = [] → l = []) →
  s.heap k "name" = some (.str (List.replicate d 46 ++ glued 46 first l)) → f (.obj k) s = (.ok (.lst (l.map fun x => .str (46 :: x))), s)
def SuffixesReal : Prop := ∀ fs, SuffixesLaw (Pl.suffixes (u1 fs))
theorem drop_dots (first : T) (l : List T) (h : 46 ∉ first) (h2 : first = [] → l = []) : ∀ d, (List.replicate d 46 ++ glued 46 first l).dropWhile (· == 46) = glued 46 first l
  | 0 => by
    cases first with
    | nil => rw [h2 rfl]; rfl
    | cons c r => simp at h; simp [glued, List.dropWhile_cons, Ne.symm h.1]
  | d + 1 => by rw [List.replicate_succ, List.cons_append, List.dropWhile_cons, if_pos (by rfl), drop_dots first l h h2 d]
theorem suffixesReal_proven : SuffixesReal := by
  intro fs s k d first l h1 h2 h3 hk
  unfold Pl.suffixes
  run [hk, drop_dots first l h1 h3 d, cut_glued 46 l first h1 h2, List.map_cons]
  have hd : (V.str first :: l.map V.str).drop (bound (V.str first :: l.map V.str).length 1) = l.map V.str := by
    have : bound (V.str first :: l.map V.str).length 1 = 1 := by unfold bound; simp
    rw [this]; rfl
  run [hd]
  rw [each_map (G := fun x => [V.str (46 :: x)]) (fun b t s => by run []; rfl)]
  have : ∀ l : List T, l.flatMap (fun x => [V.str (46 :: x)]) = l.map fun x => V.str (46 :: x) := by intro l; induction l <;> simp_all
  rw [this]; rfl
/-- Each name is such a one. -/
theorem suffixes_all (t : T) : ∃ d first l, t = List.replicate d 46 ++ glued 46 first l ∧ 46 ∉ first ∧ (∀ x ∈ l, 46 ∉ x) ∧ (first = [] → l = []) := by
  obtain ⟨w, e, hw⟩ := split_while (· == 46) t
  obtain ⟨f, l, e2, h, hl⟩ := glued_all 46 (t.dropWhile (· == 46))
  refine ⟨w.length, f, l, ?_, h, hl, ?_⟩
  · have : w = List.replicate w.length 46 := List.eq_replicate_iff.2 ⟨rfl, fun x hx => by simpa using hw x hx⟩
    rw [← this, ← e2]; exact e
  · rintro rfl
    cases l with
    | nil => rfl
    | cons x l =>
      have := List.head?_dropWhile_not (· == 46) t
      rw [e2] at this; simp [glued] at this

/-! ### `_parse_pattern` -/

/-- `_parse_pattern(cls, p)` for a text on POSIX. `p` is pieces without `/`, with a `/` between two. If the first is empty and there are more, `p` begins with `/`: NotImplementedError. If each piece is empty or `.`: ValueError with the repr of the text. Else the list of the other pieces in their order, and `''` behind them if the last piece is empty, that is, if `p` ends with `/`. Nothing changes. -/
def PatternLaw (f : V × V → Mv V) : Prop := ∀ (s : St) (c : Nat) (first : T) (l : List T), 47 ∉ first → (∀ x ∈ l, 47 ∉ x) → s.heap c "parser" = some (.obj c) → s.heap c "sep" = some (.str [47]) → s.heap c "altsep" = some .none →
  let p := glued 47 first l
  let r := f (.obj c, .str p) s
  (first = [] ∧ l ≠ [] → r = (.error (.exc "NotImplementedError" [.str (cs "Non-relative patterns are unsupported")]), s)) ∧
  (¬(first = [] ∧ l ≠ []) → (∀ x ∈ first :: l, x = [] ∨ x = [46]) → r = (.error (.exc "ValueError" [.str (cs "Unacceptable pattern: " ++ UnicodeObj.unicodeRepr p)]), s)) ∧
  (¬(first = [] ∧ l ≠ []) → ¬(∀ x ∈ first :: l, x = [] ∨ x = [46]) → r = (.ok (.lst ((((first :: l).filter fun x => x ≠ [] ∧ x ≠ [46]) ++ if (first :: l).getLast? = some [] then [[]] else []).map .str)), s))
def PatternReal : Prop := ∀ fs, PatternLaw (Pl.parsePattern (u1 fs))
theorem segments_run (fs : T → T) (s : St) (first : T) (l : List T) (h1 : 47 ∉ first) (h2 : ∀ x ∈ l, 47 ∉ x) :
    Pl.segments (u1 fs) (.str (glued 47 first l)) (.str [47]) s = (.ok (((first :: l).filter fun x => x ≠ [] ∧ x ≠ [46]).map .str), s) := by
  unfold Pl.segments; run [cut_glued 47 l first h1 h2]
  rw [each_map (G := fun x => if x ≠ [] ∧ x ≠ [46] then [V.str x] else []) (fun b t s => by
    run []
    cases t with
    | nil => simp
    | cons c t => by_cases h : c :: t = [46] <;> simp [h])]
  congr 2; rw [List.nil_append]
  generalize first :: l = m
  induction m with
  | nil => rfl
  | cons x m ih => rw [List.flatMap_cons, ih, List.filter_cons]; by_cases h : x ≠ [] ∧ x ≠ [46] <;> simp [h]
theorem ends_slash (first : T) (l : List T) (h1 : 47 ∉ first) (h2 : ∀ x ∈ l, 47 ∉ x) (h3 : first ≠ [] ∨ l = []) : ([47] : T).isSuffixOf (glued 47 first l) = decide ((first :: l).getLast? = some [] ∧ l ≠ []) := by
  rcases snoc l with rfl | ⟨q, x, rfl⟩
  · simp only [ne_eq, not_true_eq_false, and_false, decide_false]
    rw [Bool.eq_false_iff]; intro h; rw [List.isSuffixOf_iff_suffix] at h; obtain ⟨t, ht⟩ := h
    simp [glued] at ht; exact h1 (by rw [← ht]; simp)
  · have hl : (first :: (q ++ [x])).getLast? = some x := by rw [← List.cons_append, List.getLast?_append]; rfl
    rw [hl]
    have hg : glued 47 first (q ++ [x]) = (first ++ q.flatMap (47 :: ·)) ++ 47 :: x := by simp [glued]
    rw [hg, Bool.eq_iff_iff, List.isSuffixOf_iff_suffix, decide_eq_true_iff]
    constructor
    · rintro ⟨t, ht⟩
      rcases snoc x with rfl | ⟨y, c, rfl⟩
      · simp
      · exfalso
        have : t ++ [47] = ((first ++ q.flatMap (47 :: ·)) ++ 47 :: y) ++ [c] := by rw [ht]; simp
        have := List.append_inj_right' this rfl
        simp at this; exact h2 (y ++ [c]) (by simp) (by simp [this])
    · rintro ⟨h, _⟩; simp at h; rw [h]; exact ⟨_, rfl⟩
theorem patternReal_proven : PatternReal := by
  intro fs s c first l h1 h2 h3 h4 h5
  dsimp only
  refine ⟨fun ⟨e1, e2⟩ => ?_, fun hn ha => ?_, fun hn ha => ?_⟩
  · obtain ⟨x, l, rfl⟩ := List.exists_cons_of_ne_nil e2
    subst e1
    have : ∃ r t, purT.Os.splitroot (glued 47 [] (x :: l)) = (r, t) ∧ r ≠ [] := by
      have : glued 47 [] (x :: l) = 47 :: glued 47 x l := by simp [glued]
      rw [this, purT.Os.splitroot.eq_def]; split <;> simp_all
    obtain ⟨r, t, e, hr⟩ := this
    have hr' : r.isEmpty = false := by simpa using hr
    unfold Pl.parsePattern; run [h3, h4, h5, e, hr']
  all_goals
    have hr : purT.Os.splitroot (glued 47 first l) = ([], glued 47 first l) := by
      cases first with
      | nil =>
        have : l = [] := Classical.byContradiction fun h => hn ⟨rfl, h⟩
        subst this; rfl
      | cons a t => simp at h1; simp only [glued, List.cons_append]; rw [purT.Os.splitroot.eq_def]; split <;> simp_all
    unfold Pl.parsePattern
  · have he : ((first :: l).filter fun x => x ≠ [] ∧ x ≠ [46]) = [] := by
      rw [List.filter_eq_nil_iff]; intro x hx; have := ha x hx; simp; exact fun h => this.resolve_left h
    have hs := segments_run fs s first l h1 h2
    rw [he] at hs
    run [h3, h4, h5, hr, List.isEmpty_nil, hs, List.map_nil, reprM]
  · have hs := segments_run fs s first l h1 h2
    have he : (((first :: l).filter fun x => x ≠ [] ∧ x ≠ [46]).map V.str).isEmpty = false := by
      rw [Bool.eq_false_iff]; intro h; apply ha; intro x hx
      have h : ((first :: l).filter fun x => x ≠ [] ∧ x ≠ [46]) = [] := by simpa using h
      rw [List.filter_eq_nil_iff] at h; have := h x hx; simp at this
      by_cases e : x = []
      · exact .inl e
      · exact .inr (this e)
    have hd := ends_slash first l h1 h2 (by by_cases e : first = []; exact .inr (Classical.byContradiction fun h => hn ⟨e, h⟩); exact .inl e)
    have hd : ([47] : T).isSuffixOf (glued 47 first l) = decide ((first :: l).getLast? = some []) := by
      rw [hd]; congr 1; rw [eq_iff_iff]
      refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
      rintro rfl; exact ha (by simp at h; intro x hx; simp at hx; rw [hx, h]; exact .inl rfl)
    run [h3, h4, h5, hr, List.isEmpty_nil, hs, he, hd]
    by_cases e : (first :: l).getLast? = some []
    · simp only [e, decide_true, if_true]; simp [cs]
    · simp only [e, decide_false, Bool.false_eq_true, if_false]; simp

/-! ### `as_uri` -/

/-- What `%XX` stands for -/
def digitU (c : Nat) : Option Nat := if 48 ≤ c ∧ c ≤ 57 then some (c - 48) else if 65 ≤ c ∧ c ≤ 70 then some (c - 55) else none
/-- The bytes that a quoted text stands for, by RFC 3986: a `%` begins two hexadecimal digits (large letters here), and any other character must be one of the characters that need no quoting. None for other texts. -/
def unquote : T → Option T
  | [] => some []
  | 37 :: a :: b :: t => match digitU a, digitU b, unquote t with
    | some x, some y, some r => if plainB (16 * x + y) = true then none else some ((16 * x + y) :: r)
    | _, _, _ => none
  | c :: t => if plainB c = true then (unquote t).map (c :: ·) else none
/-- `as_uri()` on POSIX for a path with the text `p`: if none of the texts that it was made from begins with `/`, ValueError. Else `file://` and a text that stands, by RFC 3986, for the bytes that `os.fsencode` gives for `p` (`fs p`), in which only letters, digits, `_ . - ~ /` and `%XX` stand, with `%XX` just for the bytes that are none of these characters; so there is only one such text. Nothing changes. -/
def UriLaw (f : (T → T) → V → Mv V) : Prop := ∀ (fs : T → T) (s : St) (k : Nat) (raw : List T) (p : T), (∀ c ∈ fs p, c < 256) →
  s.heap k "parser" = some (.name "posixpath") → s.heap k "_raw_paths" = some (.lst (raw.map .str)) → s.heap k "drive" = some (.str []) → s.heap k "str" = some (.str p) →
  ((∃ x ∈ raw, x.head? = some 47) → ∃ q, f fs (.obj k) s = (.ok (.str (cs "file://" ++ q)), s) ∧ unquote q = some (fs p)) ∧
  ((¬∃ x ∈ raw, x.head? = some 47) → f fs (.obj k) s = (.error (.exc "ValueError" [.str (cs "relative path can't be expressed as a file URI")]), s))
def UriReal : Prop := UriLaw fun fs => Pl.pureAsUri (u2 fs)
theorem digit_hex : ∀ d < 16, digitU (hexU d) = some d := by decide
theorem unquote_quote : ∀ b : T, (∀ c ∈ b, c < 256) → unquote (quoteB b) = some b
  | [], _ => rfl
  | c :: b, h => by
    have ih := unquote_quote b fun x hx => h x (by simp [hx])
    have hc := h c (by simp)
    unfold quoteB at ih ⊢; rw [List.flatMap_cons]
    by_cases hp : plainB c = true
    · rw [if_pos hp, List.singleton_append]
      have : c ≠ 37 := by rintro rfl; exact absurd hp (by decide)
      rw [unquote.eq_def]; split
      · contradiction
      · rename_i e; injection e with e _; exact absurd e this
      · rename_i e; injection e with e1 e2; subst e1; rw [if_pos hp, ← e2, ih]; rfl
    · rw [if_neg hp]; simp only [List.cons_append, List.nil_append]
      rw [unquote, digit_hex _ (by omega), digit_hex _ (by omega), ih]
      have : 16 * (c / 16) + c % 16 = c := by omega
      simp only [this, hp]; rfl
theorem digit_inv (c d : Nat) (h : digitU c = some d) : c = hexU d ∧ d < 16 := by
  unfold digitU at h; unfold hexU; split at h
  · cases h; constructor; split <;> omega; omega
  · split at h
    · cases h; constructor; split <;> omega; omega
    · cases h
/-- There is only one text for the bytes. -/
theorem unquote_one : ∀ (q b : T), unquote q = some b → q = quoteB b := by
  intro q; induction q using unquote.induct with
  | case1 => intro b h; cases h; rfl
  | case2 a b t x y r h1 h2 h3 hp ih => intro c h; rw [unquote, h1, h2, h3] at h; simp [hp] at h
  | case3 a b t x y r h1 h2 h3 hp ih =>
    intro c h; rw [unquote, h3, h2, h1] at h; simp only [hp, if_false, Bool.false_eq_true] at h; cases h
    obtain ⟨e1, l1⟩ := digit_inv _ _ h3; obtain ⟨e2, l2⟩ := digit_inv _ _ h2
    unfold quoteB; rw [List.flatMap_cons, if_neg hp, show (16 * x + y) / 16 = x by omega, show (16 * x + y) % 16 = y by omega, ← e1, ← e2]
    simp only [List.cons_append, List.nil_append]; rw [show t = _ from ih r h1]; rfl
  | case4 a b t h ih =>
    intro c h'; rw [unquote] at h'; split at h'
    · rename_i x y r e1 e2 e3; exact absurd e3 (h x y r e1 e2)
    · cases h'
  | case5 c t h hp ih =>
    intro b h'; rw [unquote.eq_def] at h'; split at h'
    · contradiction
    · rename_i e; cases e; exact absurd rfl (h _ _ _ rfl)
    · rename_i e; cases e
      rw [if_pos hp] at h'; cases ht : unquote t with
      | none => rw [ht] at h'; cases h'
      | some r => rw [ht] at h'; cases h'; rw [ih r ht]; unfold quoteB; rw [List.flatMap_cons, if_pos hp]; rfl
  | case6 c t h hp =>
    intro b h'; rw [unquote.eq_def] at h'; split at h'
    · contradiction
    · rename_i e; cases e; exact absurd rfl (h _ _ _ rfl)
    · rename_i e; cases e; rw [if_neg hp] at h'; cases h'
theorem seek_run (fs : T → T) (s : St) : ∀ raw : List T, seekX (α := Unit) (fun (_ : Unit) p => do if (← asks (u1 fs) "_.startswith(_)" [p, .str [47]]) = true then return .inr () else return .inl ()) (raw.map .str) () s = (.ok (if ∃ x ∈ raw, x.head? = some 47 then some () else none), s)
  | [] => by simp [seekX]; rfl
  | x :: raw => by
    have hx : ([47] : T).isPrefixOf x = decide (x.head? = some 47) := by cases x with
      | nil => rfl
      | cons a x => simp only [List.isPrefixOf, Bool.and_true, List.head?_cons, Option.some.injEq]; rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]; exact eq_comm
    rw [List.map_cons, seekX, bind_run, bind_run]
    have : asks (u1 fs) "_.startswith(_)" [.str x, .str [47]] s = (.ok (decide (x.head? = some 47)), s) := by run [hx]
    rw [this]; dsimp only
    by_cases h : x.head? = some 47
    · simp only [h, decide_true, if_true]; simp [h]; rfl
    · simp only [h, decide_false, Bool.false_eq_true, if_false]
      show seekX _ (raw.map V.str) () s = _
      rw [seek_run fs s raw]; simp [h]
theorem absolute_run (fs : T → T) (s : St) (k : Nat) (raw : List T) (h1 : s.heap k "parser" = some (.name "posixpath")) (h2 : s.heap k "_raw_paths" = some (.lst (raw.map .str))) :
    Pl.isAbsolute (u1 fs) (.obj k) s = (.ok (.bool (decide (∃ x ∈ raw, x.head? = some 47))), s) := by
  unfold Pl.isAbsolute
  rw [bind_run, show (u1 fs).attr "parser" (.obj k) s = (.ok (.name "posixpath"), s) by run [h1]]; dsimp only
  rw [if_pos (show (u1 fs).same (.name "posixpath") ((u1 fs).glob "posixpath") = true from rfl), bind_run, show (u1 fs).attr "_raw_paths" (.obj k) s = (.ok (.lst (raw.map .str)), s) by run [h2]]; dsimp only
  rw [bind_run, show (u1 fs).items (.lst (raw.map .str)) s = (.ok (raw.map .str), s) from rfl]; dsimp only
  rw [bind_run, show (u1 fs).s "/" = .str [47] from rfl, seek_run]; dsimp only
  by_cases h : ∃ x ∈ raw, x.head? = some 47
  · simp only [h, if_true, decide_true]; rfl
  · simp only [h, if_false, decide_false]; rfl
theorem uriReal_proven : UriReal := by
  intro fs s k raw p hb h1 h2 h3 h4
  have ha := absolute_run fs s k raw h1 h2
  dsimp only
  refine ⟨fun h => ⟨quoteB (fs p), ?_, unquote_quote _ hb⟩, fun h => ?_⟩
  · unfold Pl.pureAsUri Pl.uriParts Pl.isLetter
    have h0 : ¬(((0 : Nat) : Int) = 2) := by decide
    run [h3, h4, ha, h, decide_true, List.length_nil, List.isEmpty_nil, h0]
  · unfold Pl.pureAsUri
    run [ha, h, decide_false]
end PyLean.TextLibs.Rt
