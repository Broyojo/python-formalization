import PyLean.TextLibs.Em.HvMsg
import PyLean.TextLibs.EmailPhrase2

/-! `get_bare_quoted_string` (Lib/email/_header_value_parser.py:1244-1284) for every text, and `TokenList.startswith_fws` -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace PyLean.TextLibs.Email

open PyLean.UnicodeObj

/-- A piece between the quote marks: white space, an encoded word, or other text -/
inductive Pc | ws (w : Str) | ew (t : Tok) | tx (t : Tok)
def inQuo : Defect := invalidHeader (S "encoded word inside quoted string")
def noQuo : Defect := invalidHeader (S "end of header inside quoted string")
/-- How the text behind the first quote mark is read, up to the next quote mark that no backslash quotes, or the end: white space from a blank or tab on; an encoded word where `=?` stands and get_encoded_word takes it; else what get_qcontent gives. The rest begins with the quote mark. -/
inductive Quo (cfg : Cfg) : Nat → Str → Except EExc (List Pc × Str) → Prop
  | stop {n v} (h : v = [] ∨ headIs (· == 34) v = true) : Quo cfg (n + 1) v (.ok ([], v))
  | ws {n v l r} (h : headIs isWsp v = true) (h2 : Quo cfg n (v.dropWhile isSpace) (.ok (l, r))) : Quo cfg (n + 1) v (.ok (.ws (v.takeWhile isSpace) :: l, r))
  | wsE {n v e} (h : headIs isWsp v = true) (h2 : Quo cfg n (v.dropWhile isSpace) (.error e)) : Quo cfg (n + 1) v (.error e)
  | ew {n v t w l r} (h : v.take 2 = S "=?") (h1 : getEncodedWord cfg v "vtext" = .ok (t, w)) (h2 : Quo cfg n w (.ok (l, r))) : Quo cfg (n + 1) v (.ok (.ew t :: l, r))
  | ewE {n v t w e} (h : v.take 2 = S "=?") (h1 : getEncodedWord cfg v "vtext" = .ok (t, w)) (h2 : Quo cfg n w (.error e)) : Quo cfg (n + 1) v (.error e)
  | exc {n v e} (h : v.take 2 = S "=?") (h1 : getEncodedWord cfg v "vtext" = .error e) (h2 : e.isHpe = false) : Quo cfg (n + 1) v (.error e)
  | tx {n v l lone w p r} (h : v ≠ [] ∧ headIs isWsp v = false ∧ headIs (· == 34) v = false) (h0 : v.take 2 = S "=?" → ∃ e, getEncodedWord cfg v "vtext" = .error e ∧ e.isHpe = true)
      (h1 : Reads isDq v l lone w) (h2 : Quo cfg n w (.ok (p, r))) : Quo cfg (n + 1) v (.ok (.tx (.term .val (l.map Pr.val) "ptext" (textDefects (l.map Pr.val))) :: p, r))
  | txE {n v l lone w e} (h : v ≠ [] ∧ headIs isWsp v = false ∧ headIs (· == 34) v = false) (h0 : v.take 2 = S "=?" → ∃ e, getEncodedWord cfg v "vtext" = .error e ∧ e.isHpe = true)
      (h1 : Reads isDq v l lone w) (h2 : Quo cfg n w (.error e)) : Quo cfg (n + 1) v (.error e)
/-- The elements: white space that stands between two encoded words is an EWWhiteSpaceTerminal, whose text is empty -/
def glue : Bool → List Pc → List Tok
  | _, [] => []
  | true, .ws w :: .ew t :: r => ewws (WT w "fws") :: t :: glue true r
  | _, .ws w :: r => WT w "fws" :: glue false r
  | _, .ew t :: r => t :: glue true r
  | _, .tx t :: r => t :: glue false r
def pcDefs : List Pc → List Defect
  | [] => []
  | .ew _ :: r => inQuo :: pcDefs r
  | _ :: r => pcDefs r
def bqTok (l : List Pc) (ds : List Defect) : Tok := .node .bareQuotedString "bare-quoted-string" (glue false l) ds []
/-- `get_bare_quoted_string(v)`: without a quote mark at the start a HeaderParseError with v. Else the elements are the pieces up to the closing quote mark, with one defect for each encoded word among them; without a closing quote mark one more defect, and an empty rest. An exception of get_encoded_word that is no HeaderParseError leaves the function. Each text has such a reading. -/
def BareLaw (f : GetN) : Prop := ∀ cfg n v,
  (headIs (· == 34) v = false → f cfg n v = .error (.hpe (S "expected '\"' but found '" ++ v ++ S "'"))) ∧
  (∀ l r, Quo cfg n v (.ok (l, r)) → 0 < n → f cfg n (34 :: v) = .ok (bqTok l (pcDefs l ++ opt r.isEmpty noQuo), r.drop 1)) ∧
  (∀ e, Quo cfg n v (.error e) → f cfg n (34 :: v) = .error e) ∧ (f cfg n (34 :: v) = .error .fuel ∨ n = 0 ∨ ∃ r, Quo cfg n v r)

/-- The state of the loop: the elements that are fixed, and white space that the next piece can still change -/
def stK (K : List Tok) : Option Str → List Tok | none => K | some w => K ++ [WT w "fws"]
def pend : Option Str → List Pc → List Pc | none, l => l | some w, l => .ws w :: l
def lastTy (K : List Tok) : String := (K.getLast?.getD default).ty
def qb (K : List Tok) (D : List Defect) : Tok := .node .bareQuotedString "bare-quoted-string" K D []
theorem lastTy_snoc (K : List Tok) (t : Tok) : lastTy (K ++ [t]) = t.ty := by simp [lastTy]
theorem st_ws (cfg : Cfg) (n : Nat) {v : Str} (b : Tok) (h : headIs isWsp v = true) : bqsLoop cfg (n + 1) v b = bqsLoop cfg n (v.dropWhile isSpace) (b.push (WT (v.takeWhile isSpace) "fws")) := by
  cases v with
  | nil => cases h
  | cons c v =>
    have h' : isWsp c = true := h
    have : (c == 34) = false := by rcases Nat.eq_or_lt_of_le (Nat.zero_le c) with e | e <;> (simp only [isWsp, Bool.or_eq_true, beq_iff_eq] at h'; rcases h' with rfl | rfl <;> rfl)
    rw [bqsLoop]; simp only [this, h', Bool.false_eq_true, if_false, if_true]; rw [getFws_fst, getFws_snd]
theorem st_stop (cfg : Cfg) (n : Nat) {v : Str} (b : Tok) (h : v = [] ∨ headIs (· == 34) v = true) : bqsLoop cfg (n + 1) v b = .ok (b, v) := by
  rcases h with rfl | h
  · rfl
  · cases v with
    | nil => cases h
    | cons c v => have : (c == 34) = true := h
                  rw [bqsLoop]; simp only [this, if_true]; rfl
theorem ew_head {v : Str} (h : v.take 2 = S "=?") : ∃ w, v = 61 :: 63 :: w := by
  match v, h with
  | 61 :: 63 :: w, _ => exact ⟨w, rfl⟩
  | [], h => cases h
  | [_], h => cases h
  | a :: b :: w, h => have e : [a, b] = [61, 63] := h; cases e; exact ⟨w, rfl⟩
theorem st_ew (cfg : Cfg) (n : Nat) {v : Str} (b : Tok) (h : v.take 2 = S "=?") : bqsLoop cfg (n + 1) v b = match bqsEw cfg v b with
    | .ok (tok, v', b1, valid) => bqsLoop cfg n v' ((bqsCollapse b1 valid).push tok)
    | .error e => .error e := by
  obtain ⟨w, rfl⟩ := ew_head h
  rw [bqsLoop]; rfl
theorem st_tx (cfg : Cfg) (n : Nat) {v w : Str} {l : List Pr} {lone : Bool} (b : Tok) (h : v ≠ [] ∧ headIs isWsp v = false ∧ headIs (· == 34) v = false) (h0 : v.take 2 = S "=?" → ∃ e, getEncodedWord cfg v "vtext" = .error e ∧ e.isHpe = true)
    (R : Reads isDq v l lone w) : bqsLoop cfg (n + 1) v b = bqsLoop cfg n w (b.push (.term .val (l.map Pr.val) "ptext" (textDefects (l.map Pr.val)))) := by
  have q := (qcontentLaw_proven.2 v h.2.1).2 l lone w R
  by_cases e : v.take 2 = S "=?"
  · obtain ⟨x, h1, h2⟩ := h0 e
    rw [st_ew _ _ _ e]; unfold bqsEw; rw [h1]; simp only [h2, if_true, q]
    rfl
  · cases v with
    | nil => exact absurd rfl h.1
    | cons c v =>
      have a : isWsp c = false := h.2.1
      have d : (c == 34) = false := h.2.2
      rw [bqsLoop]; simp only [a, d, Bool.false_eq_true, if_false]; rw [if_neg (by simpa using e), q]
theorem ew_ty {cfg : Cfg} {v w : Str} {t : Tok} (h : getEncodedWord cfg v "vtext" = .ok (t, w)) : t.ty = "encoded-word" := by
  obtain ⟨_, _, _, rfl⟩ := ew_node h; rfl
theorem collapse_no (K : List Tok) (D : List Defect) (h : lastTy K ≠ "fws") : bqsCollapse (qb K D) true = qb K D := by
  unfold bqsCollapse; dsimp only; rw [if_neg]
  intro q; simp only [Bool.and_eq_true, beq_iff_eq] at q; exact h q.1.2
theorem collapse_ws (K : List Tok) (D : List Defect) (w : Str) : bqsCollapse (qb (K ++ [WT w "fws"]) D) true = if lastTy K = "encoded-word" then qb (K ++ [ewws (WT w "fws")]) D else qb (K ++ [WT w "fws"]) D := by
  unfold bqsCollapse; dsimp only
  have k : (qb (K ++ [WT w "fws"]) D).kids = K ++ [WT w "fws"] := rfl
  rw [k]
  rcases List.eq_nil_or_concat K with rfl | ⟨K, x, rfl⟩
  · rfl
  · simp only [List.concat_eq_append]
    have a : (K ++ [x] ++ [WT w "fws"]).getD ((K ++ [x] ++ [WT w "fws"]).length - 2) default = x := by simp [List.getD_eq_getElem?_getD]
    have b : ((K ++ [x] ++ [WT w "fws"]).getLast?.getD default) = WT w "fws" := by simp
    rw [a, b, lastTy_snoc]
    by_cases e : x.ty = "encoded-word"
    · rw [if_pos e, if_pos (by have t : (WT w "fws").ty = "fws" := rfl; simp [e, t])]; simp [qb, Tok.setKids]
    · rw [if_neg e, if_neg (by simp [e])]
def outQ (K : List Tok) (D : List Defect) (pe : Bool) (o : Option Str) : Except EExc (List Pc × Str) → EPy (Tok × Str)
  | .ok (l, r) => .ok (qb (K ++ glue pe (pend o l)) (D ++ pcDefs l), r)
  | .error e => .error e
theorem glue_tx (pe : Bool) (o : Option Str) (K : List Tok) (t : Tok) (l : List Pc) : K ++ glue pe (pend o (.tx t :: l)) = (stK K o ++ [t]) ++ glue false l := by
  cases o <;> cases pe <;> simp [pend, glue, stK]
theorem dropWhile_ws (v : Str) : headIs isWsp (v.dropWhile isSpace) = false := by
  induction v with
  | nil => rfl
  | cons c v ih =>
    rw [List.dropWhile_cons]; split
    · exact ih
    · next h => cases q : isWsp c with
      | false => exact q
      | true => exact absurd (isSpace_of_wsp q) h
theorem quo_loop {cfg : Cfg} {n : Nat} {v : Str} {x : Except EExc (List Pc × Str)} (h : Quo cfg n v x) : ∀ (K : List Tok) (D : List Defect) (o : Option Str), lastTy K ≠ "fws" → (o.isSome = true → headIs isWsp v = false) →
    bqsLoop cfg n v (qb (stK K o) D) = outQ K D (lastTy K == "encoded-word") o x := by
  have ne : ∀ (K : List Tok) {v : Str} {o : Option Str}, (o.isSome = true → headIs isWsp v = false) → headIs isWsp v = true → o = none := fun K v o h h1 => by
    cases o with
    | none => rfl
    | some w => rw [h rfl] at h1; cases h1
  induction h with
  | stop h => intro K D o hk ho; rw [st_stop _ _ _ h]; cases o <;> simp [outQ, pend, stK, glue, pcDefs]
  | ws h h2 ih =>
    intro K D o hk ho; cases ne K ho h
    next v _ _ =>
    rw [st_ws _ _ _ h]
    exact ih K D (some (v.takeWhile isSpace)) hk fun _ => dropWhile_ws _
  | wsE h h2 ih =>
    intro K D o hk ho; cases ne K ho h
    next v _ =>
    rw [st_ws _ _ _ h]
    exact ih K D (some (v.takeWhile isSpace)) hk fun _ => dropWhile_ws _
  | ew h h1 h2 ih =>
    intro K D o hk ho
    next v t w l r =>
    rw [st_ew _ _ _ h]; unfold bqsEw; rw [h1]
    show bqsLoop cfg _ _ ((bqsCollapse (qb (stK K o) (D ++ [inQuo])) true).push _) = _
    have ty := ew_ty h1
    cases o with
    | none =>
      show bqsLoop cfg _ _ ((bqsCollapse (qb K (D ++ [inQuo])) true).push _) = _
      rw [collapse_no _ _ hk]
      have := ih (K ++ [t]) (D ++ [inQuo]) none (by rw [lastTy_snoc, ty]; decide) (by simp)
      rw [lastTy_snoc, ty] at this
      refine this.trans ?_
      cases (lastTy K == "encoded-word") <;> simp [outQ, pend, glue, pcDefs]
    | some s =>
      show bqsLoop cfg _ _ ((bqsCollapse (qb (K ++ [WT s "fws"]) (D ++ [inQuo])) true).push _) = _
      rw [collapse_ws]
      by_cases e : lastTy K = "encoded-word"
      · rw [if_pos e]
        have := ih (K ++ [ewws (WT s "fws")] ++ [t]) (D ++ [inQuo]) none (by rw [lastTy_snoc, ty]; decide) (by simp)
        rw [lastTy_snoc, ty] at this
        refine this.trans ?_
        rw [e]; simp [outQ, pend, glue, pcDefs]
      · rw [if_neg e]
        have := ih (K ++ [WT s "fws"] ++ [t]) (D ++ [inQuo]) none (by rw [lastTy_snoc, ty]; decide) (by simp)
        rw [lastTy_snoc, ty] at this
        refine this.trans ?_
        rw [show (lastTy K == "encoded-word") = false by simpa using e]; simp [outQ, pend, glue, pcDefs]
  | ewE h h1 h2 ih =>
    intro K D o hk ho
    next v t w e =>
    rw [st_ew _ _ _ h]; unfold bqsEw; rw [h1]
    show bqsLoop cfg _ _ ((bqsCollapse (qb (stK K o) (D ++ [inQuo])) true).push _) = _
    have ty := ew_ty h1
    have : ∃ K', bqsCollapse (qb (stK K o) (D ++ [inQuo])) true = qb K' (D ++ [inQuo]) := by
      cases o with
      | none => exact ⟨_, collapse_no _ _ hk⟩
      | some s => rw [show stK K (some s) = K ++ [WT s "fws"] from rfl, collapse_ws]; split <;> exact ⟨_, rfl⟩
    obtain ⟨K', e'⟩ := this; rw [e']
    exact ih (K' ++ [t]) (D ++ [inQuo]) none (by rw [lastTy_snoc, ty]; decide) (by simp)
  | exc h h1 h2 => intro K D o hk ho; rw [st_ew _ _ _ h]; unfold bqsEw; rw [h1]; simp only [h2]; rfl
  | tx h h0 h1 h2 ih =>
    intro K D o hk ho
    next v l lone w p r =>
    rw [st_tx _ _ _ h h0 h1]
    have := ih (stK K o ++ [.term .val (l.map Pr.val) "ptext" (textDefects (l.map Pr.val))]) D none (by rw [lastTy_snoc]; show "ptext" ≠ "fws"; decide) (by simp)
    rw [lastTy_snoc] at this
    refine this.trans ?_
    simp only [outQ, glue_tx, pcDefs]; rfl
  | txE h h0 h1 h2 ih =>
    intro K D o hk ho
    next v l lone w e =>
    rw [st_tx _ _ _ h h0 h1]
    exact ih (stK K o ++ [.term .val (l.map Pr.val) "ptext" (textDefects (l.map Pr.val))]) D none (by rw [lastTy_snoc]; show "ptext" ≠ "fws"; decide) (by simp)
theorem quo_ex (cfg : Cfg) : ∀ (n : Nat) (v : Str) (b : Tok), bqsLoop cfg n v b = .error .fuel ∨ ∃ x, Quo cfg n v x
  | 0, _, _ => .inl rfl
  | n + 1, v, b => by
    by_cases h1 : v = [] ∨ headIs (· == 34) v = true
    · exact .inr ⟨_, .stop h1⟩
    · have h1a : v ≠ [] := fun e => h1 (.inl e)
      have h1b : headIs (· == 34) v = false := by simpa using fun e => h1 (.inr e)
      by_cases h2 : headIs isWsp v = true
      · rw [st_ws _ _ _ h2]
        rcases quo_ex cfg n (v.dropWhile isSpace) (b.push (WT (v.takeWhile isSpace) "fws")) with h | ⟨x, h⟩
        · exact .inl h
        · cases x with
          | ok p => exact .inr ⟨_, .ws h2 h⟩
          | error e => exact .inr ⟨_, .wsE h2 h⟩
      · have h2 : headIs isWsp v = false := by simpa using h2
        have tx : (v.take 2 = S "=?" → ∃ e, getEncodedWord cfg v "vtext" = .error e ∧ e.isHpe = true) → bqsLoop cfg (n + 1) v b = .error .fuel ∨ ∃ x, Quo cfg (n + 1) v x := fun h0 => by
          obtain ⟨l, lone, w, R⟩ := reads_ex isDq rfl _ v (Nat.le_refl _)
          rw [st_tx _ _ _ ⟨h1a, h2, h1b⟩ h0 R]
          rcases quo_ex cfg n w (b.push (.term .val (l.map Pr.val) "ptext" (textDefects (l.map Pr.val)))) with h | ⟨x, h⟩
          · exact .inl h
          · cases x with
            | ok p => exact .inr ⟨_, .tx ⟨h1a, h2, h1b⟩ h0 R h⟩
            | error e => exact .inr ⟨_, .txE ⟨h1a, h2, h1b⟩ h0 R h⟩
        by_cases h3 : v.take 2 = S "=?"
        · cases h4 : getEncodedWord cfg v "vtext" with
          | ok p =>
            obtain ⟨t, w⟩ := p
            rw [st_ew _ _ _ h3]; unfold bqsEw; rw [h4]
            rcases quo_ex cfg n w ((bqsCollapse (b.addDefect inQuo) true).push t) with h | ⟨x, h⟩
            · exact .inl h
            · cases x with
              | ok p => exact .inr ⟨_, .ew h3 h4 h⟩
              | error e => exact .inr ⟨_, .ewE h3 h4 h⟩
          | error e =>
            cases h5 : e.isHpe with
            | true => exact tx fun _ => ⟨e, h4, h5⟩
            | false => exact .inr ⟨_, .exc h3 h4 h5⟩
        · exact tx fun e => absurd e h3
theorem bareLaw_proven : BareLaw getBareQuotedString := by
  intro cfg n v
  have body : getBareQuotedString cfg n (34 :: v) = match v with
      | 34 :: v' => .ok (mkL .bareQuotedString, v')
      | _ => match bqsLoop cfg n v (qb [] []) with
        | .error e => .error e
        | .ok (b, []) => .ok (b.addDefect noQuo, [])
        | .ok (b, _ :: r) => .ok (b, r) := by
    unfold getBareQuotedString
    show (match v with | 34 :: v' => _ | _ => _) = _
    split
    · rfl
    · simp only [bind, Except.bind]
      rw [show mkL .bareQuotedString = qb [] [] from rfl]
      cases bqsLoop cfg n v (qb [] []) with
      | error e => rfl
      | ok p => obtain ⟨b, r⟩ := p; cases r <;> rfl
  have q0 : headIs (· == 34) v = true → ∀ {x}, Quo cfg n v x → x = .ok ([], v) := fun h x hx => by
    cases v with
    | nil => cases h
    | cons c w =>
      have : c = 34 := by simpa [headIs] using h
      subst this
      cases hx with
      | stop => rfl
      | ws h => cases h
      | wsE h => cases h
      | ew h => exact absurd h (by simp [S])
      | ewE h => exact absurd h (by simp [S])
      | exc h => exact absurd h (by simp [S])
      | tx h => cases h.2.2
      | txE h => cases h.2.2
  have run : ∀ {x}, Quo cfg n v x → headIs (· == 34) v = false → getBareQuotedString cfg n (34 :: v) = match x with
      | .error e => .error e
      | .ok (l, r) => .ok (bqTok l (pcDefs l ++ opt r.isEmpty noQuo), r.drop 1) := fun {x} hx h => by
    rw [body]
    have e := quo_loop hx [] [] none (by decide) (by simp)
    split
    · cases h
    · rw [show qb [] [] = qb (stK [] none) [] from rfl, e]
      cases x with
      | error e => rfl
      | ok p => obtain ⟨l, r⟩ := p; cases r <;> simp [outQ, pend, bqTok, qb, opt, Tok.addDefect, lastTy] <;> rfl
  have quote : headIs (· == 34) v = true → getBareQuotedString cfg n (34 :: v) = .ok (bqTok [] [], v.drop 1) := fun h => by
    rw [body]; split
    · rfl
    · next h' => cases v with
      | nil => cases h
      | cons c w => have : c = 34 := by simpa [headIs] using h
                    subst this; exact absurd rfl (h' _)
  refine ⟨fun h => ?_, fun l r h hn => ?_, fun e h => ?_, ?_⟩
  · unfold getBareQuotedString; split
    · cases h
    · rfl
  · cases q : headIs (· == 34) v with
    | false => rw [run h q]
    | true => cases q0 q h; rw [quote q]; cases v; cases q; rfl
  · cases q : headIs (· == 34) v with
    | false => rw [run h q]
    | true => cases q0 q h
  · cases n with
    | zero => exact .inr (.inl rfl)
    | succ n =>
      cases q : headIs (· == 34) v with
      | true => exact .inr (.inr ⟨_, .stop (.inr q)⟩)
      | false =>
        rcases quo_ex cfg (n + 1) v (qb [] []) with h | h
        · left; rw [body]; split
          · cases q
          · rw [h]
        · exact .inr (.inr h)

/-! ### Wrong functions -/
def vds (r : EPy (Tok × Str)) : List Defect := match r with | .ok (t, _) => t.ds | _ => []
theorem quo_a (r : Str) (h : r = [] ∨ headIs (· == 34) r = true) (h2 : headIs isWsp r = false) : Quo cfgCaught 9 (97 :: r) (.ok ([.tx (.term .val [97] "ptext" [])], r)) :=
  .tx (l := [.c 97]) (lone := false) ⟨by simp, rfl, rfl⟩ (fun h => by simp [S] at h) ⟨rfl, by decide, by rcases h with h | h; exact .inl h; exact .inr (.inr ⟨rfl, h⟩)⟩ (.stop h)
/-- A missing closing quote mark is passed over -/
theorem bq_wrong1 : ¬ BareLaw (fun cfg n v => match getBareQuotedString cfg n v with | .ok (.node c ty ks ds a, r) => .ok (.node c ty ks (ds.filter (· != noQuo)) a, r) | e => e) := by
  intro h; exact absurd (congrArg vds ((h cfgCaught 9 [97]).2.1 _ _ (quo_a [] (.inl rfl) rfl) (by decide))) (by decide +kernel)
/-- A text without the first quote mark is read all the same -/
theorem bq_wrong2 : ¬ BareLaw (fun cfg n v => if headIs (· == 34) v then getBareQuotedString cfg n v else getBareQuotedString cfg n (34 :: v)) := by
  intro h; exact absurd (congrArg view ((h cfgCaught 9 [97]).1 rfl)) (by decide +kernel)
/-- White space at the start is dropped -/
theorem bq_wrong3 : ¬ BareLaw (fun cfg n v => match getBareQuotedString cfg n v with | .ok (.node c ty ks ds a, r) => .ok (.node c ty (ks.dropWhile (·.ty == "fws")) ds a, r) | e => e) := by
  intro h
  have q : Quo cfgCaught 9 [32, 34] (.ok ([.ws [32]], [34])) := .ws rfl (.stop (.inr rfl))
  exact absurd (congrArg view ((h cfgCaught 9 [32, 34]).2.1 _ _ q (by decide))) (by decide +kernel)
def cfgX : Cfg := { dec := fun _ => .ok [120] [] [] [] }
/-- An encoded word has no defect -/
theorem bq_wrong4 : ¬ BareLaw (fun cfg n v => match getBareQuotedString cfg n v with | .ok (.node c ty ks ds a, r) => .ok (.node c ty ks (ds.filter (· != inQuo)) a, r) | e => e) := by
  intro h
  obtain ⟨t, ht⟩ : ∃ t, getEncodedWord cfgX (S "=?u?q?a?=" ++ [34]) "vtext" = .ok (t, [34]) := ⟨_, rfl⟩
  have q : Quo cfgX 9 (S "=?u?q?a?=" ++ [34]) (.ok ([.ew t], [34])) := .ew rfl ht (.stop (.inr rfl))
  have e := congrArg vds ((h cfgX 9 _).2.1 _ _ q (by decide))
  exact absurd (e.trans (rfl : _ = [inQuo])) (by decide +kernel)
/-- White space between two encoded words keeps its text -/
theorem bq_wrong5 : ¬ BareLaw (fun cfg n v => match getBareQuotedString cfg n v with | .ok (.node c ty ks ds a, r) => .ok (.node c ty (ks.map fun k => match k with | .term .ewws s ty d => .term .ws [32] ty d | k => k) ds a, r) | e => e) := by
  intro h
  obtain ⟨t, ht⟩ : ∃ t, getEncodedWord cfgX (S "=?u?q?a?=" ++ [34]) "vtext" = .ok (t, [34]) := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ t, getEncodedWord cfgX (S "=?u?q?a?= =?u?q?a?=" ++ [34]) "vtext" = .ok (t, S " =?u?q?a?=" ++ [34]) := ⟨_, rfl⟩
  have q : Quo cfgX 9 (S "=?u?q?a?= =?u?q?a?=" ++ [34]) (.ok ([.ew u, .ws [32], .ew t], [34])) := .ew rfl hu (.ws rfl (.ew rfl ht (.stop (.inr rfl))))
  have e := congrArg (fun r : EPy (Tok × Str) => match r with | .ok (.node _ _ [_, k, _] _ _, _) => k.str | _ => [1]) ((h cfgX 9 _).2.1 _ _ q (by decide))
  exact absurd (e.trans (rfl : _ = ([] : Str))) (by decide +kernel)

/-! ### `startswith_fws` -/
/-- The result of the method: a terminal whose text is empty gives itself (an empty text), which is no bool -/
inductive Sw | empty (t : Tok) | is (b : Bool)
  deriving Inhabited
def Sw.id : Sw → Option Bool | .empty _ => none | .is b => some b
/-- `x.startswith_fws()`: `TokenList` (:157-158), the terminals (:957-958, :967-968) -/
def swFws : Tok → EPy Sw
  | .term .val _ _ _ => .ok (.is false)
  | .term c [] ty ds => .ok (.empty (.term c [] ty ds))
  | .term _ (x :: _) _ _ => .ok (.is (isWsp x))
  | .node _ _ [] _ _ => .error listIndexError
  | .node _ _ (k :: _) _ _ => swFws k
/-- The first element, its first element and so on: t is reached from the list, and is a terminal or an empty list -/
inductive Down : Tok → Tok → Prop
  | leaf {c s ty ds} : Down (.term c s ty ds) (.term c s ty ds)
  | bare {c ty ds a} : Down (.node c ty [] ds a) (.node c ty [] ds a)
  | step {c ty k ks ds a t} (h : Down k t) : Down (.node c ty (k :: ks) ds a) t
/-- `startswith_fws()` of a token list: the first elements are followed down to the first terminal. A ValueTerminal gives False; a white-space terminal says if its text (not its str()) begins with a blank or tab, and gives itself if the text is empty. An empty list, on whatever level it stands, is an IndexError. Each list leads to exactly one of these. -/
def SwLaw (f : Tok → EPy Sw) : Prop := ∀ x, (∃ t, Down x t) ∧ ∀ t, Down x t →
  (∀ s ty ds, t = .term .val s ty ds → f x = .ok (.is false)) ∧
  (∀ c ty ds, c ≠ .val → t = .term c [] ty ds → f x = .ok (.empty t)) ∧
  (∀ c y s ty ds, c ≠ .val → t = .term c (y :: s) ty ds → f x = .ok (.is (y = 32 ∨ y = 9))) ∧
  (∀ c ty ds a, t = .node c ty [] ds a → f x = .error listIndexError)
theorem down_ex : ∀ x : Tok, ∃ t, Down x t
  | .term .. => ⟨_, .leaf⟩
  | .node _ _ [] _ _ => ⟨_, .bare⟩
  | .node _ _ (k :: _) _ _ => let ⟨t, h⟩ := down_ex k; ⟨t, .step h⟩
theorem down_sw {x t : Tok} (h : Down x t) : swFws x = swFws t := by
  induction h with
  | leaf => rfl
  | bare => rfl
  | step h ih => rw [← ih]; simp [swFws]
theorem swLaw_proven : SwLaw swFws := by
  refine fun x => ⟨down_ex x, fun t h => ⟨fun s ty ds e => ?_, fun c ty ds hc e => ?_, fun c y s ty ds hc e => ?_, fun c ty ds a e => ?_⟩⟩ <;> rw [down_sw h] <;> subst e
  · simp [swFws]
  · cases c <;> first | exact absurd rfl hc | simp [swFws]
  · cases c <;> first | exact absurd rfl hc | (simp [swFws, isWsp]; by_cases a : y = 32 <;> by_cases b : y = 9 <;> simp [a, b])
  · simp [swFws]
def swV (r : EPy Sw) : Option (Option Bool) := match r with | .ok s => some s.id | _ => none
/-- Always an IndexError (the function of the note) -/
theorem sw_wrong1 : ¬ SwLaw (fun _ => .error listIndexError) := by
  intro h; exact absurd (congrArg swV (((h (.term .val [97] "x" [])).2 _ .leaf).1 _ _ _ rfl)) (by decide)
/-- An empty list has no white space at its start -/
theorem sw_wrong2 : ¬ SwLaw (fun x => match swFws x with | .error _ => .ok (.is false) | r => r) := by
  intro h; exact absurd (congrArg swV (((h (.node .plain "x" [] [] [])).2 _ .bare).2.2.2 _ _ _ _ rfl)) (by decide)
/-- The text decides, also for a ValueTerminal -/
theorem sw_wrong3 : ¬ SwLaw (fun x => match x with | .term .val (32 :: _) _ _ => .ok (.is true) | x => swFws x) := by
  intro h; exact absurd (congrArg swV (((h (.term .val [32] "x" [])).2 _ .leaf).1 _ _ _ rfl)) (by decide)
/-- An empty first list is passed over -/
theorem sw_wrong4 : ¬ SwLaw (fun x => match x with | .node _ _ (.node _ _ [] _ _ :: k :: _) _ _ => swFws k | x => swFws x) := by
  intro h
  exact absurd (congrArg swV (((h (.node .plain "x" [.node .plain "y" [] [] [], .term .val [97] "x" []] [] [])).2 _ (.step .bare)).2.2.2 _ _ _ _ rfl)) (by decide)
def BareLawHere : Prop := BareLaw getBareQuotedString
def SwLawHere : Prop := SwLaw swFws
theorem bareLawHere : BareLawHere := bareLaw_proven
theorem swLawHere : SwLawHere := swLaw_proven
end PyLean.TextLibs.Email
