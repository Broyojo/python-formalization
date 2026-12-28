import PyLean.TextLibs.Em.HvParam

/-! `parse_mime_parameters` (Lib/email/_header_value_parser.py:2635-2685) as a list of entries between semicolons -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace PyLean.TextLibs.Email.Mp

def noContent : Defect := invalidHeader (S "parameter entry with no content")
def notOne (t : Tok) : Defect := invalidHeader (S "invalid parameter " ++ t.repr)
def trailing (t : Tok) : Defect := invalidHeader (S "parameter with invalid trailing text " ++ t.repr)
/-- Nothing, or a semicolon -/
def AtEnd (r : Str) : Prop := r = [] ∨ ∃ w, r = 59 :: w
/-- get_parameter refuses r with a HeaderParseError -/
def Refuses (cfg : Cfg) (m : Nat) (r : Str) : Prop := ∃ e, getParameter cfg m r = .error e ∧ e.isHpe = true
/-- What one entry at the start of the text r gives: its elements, its defects and the text behind it, or the exception that leaves the function -/
inductive Entry (cfg : Cfg) (m : Nat) (r : Str) : EPy (List Tok × List Defect × Str) → Prop
  /-- a parameter -/
  | good (t : Tok) (X : Str) : getParameter cfg m r = .ok (t, X) → AtEnd X → Entry cfg m r (.ok ([t], [], X))
  /-- a parameter with other text behind it: it takes the elements of that text and is an invalid-parameter -/
  | trail (t : Tok) (u : Str) (x : Tok) (X : Str) : getParameter cfg m r = .ok (t, u) → ¬ AtEnd u → getInvalidParameter cfg m u = .ok (x, X) → AtEnd X →
      Entry cfg m r (.ok ([(t.setTy "invalid-parameter").pushAll x.kids], [trailing x], X))
  /-- nothing before a semicolon -/
  | empty : Refuses cfg m r → (∃ w, r = 59 :: w) → Entry cfg m r (.ok ([], [noContent], r))
  /-- white space and comments before a semicolon -/
  | blank (l : Tok) (w : Str) : Refuses cfg m r → headIs isCfwsLeader r = true → getCfws m r = .ok (l, 59 :: w) → Entry cfg m r (.ok ([l], [noContent], 59 :: w))
  /-- white space and comments at the end, which are no defect -/
  | last (l : Tok) : Refuses cfg m r → headIs isCfwsLeader r = true → getCfws m r = .ok (l, []) → Entry cfg m r (.ok ([l], [], []))
  /-- text that is no parameter -/
  | bad (x : Tok) (X : Str) : Refuses cfg m r → headIs isCfwsLeader r = false → ¬ AtEnd r → getInvalidParameter cfg m r = .ok (x, X) → AtEnd X → Entry cfg m r (.ok ([x], [notOne x], X))
  /-- such text behind white space and comments, which become its first element -/
  | blankBad (l : Tok) (u : Str) (x : Tok) (X : Str) : Refuses cfg m r → headIs isCfwsLeader r = true → getCfws m r = .ok (l, u) → ¬ AtEnd u → getInvalidParameter cfg m u = .ok (x, X) → AtEnd X →
      Entry cfg m r (.ok ([x.prepend l], [notOne (x.prepend l)], X))
  | raises (e : EExc) : getParameter cfg m r = .error e → e.isHpe = false → Entry cfg m r (.error e)
  | raisesTrail (t : Tok) (u : Str) (e : EExc) : getParameter cfg m r = .ok (t, u) → ¬ AtEnd u → getInvalidParameter cfg m u = .error e → Entry cfg m r (.error e)
  | raisesCfws (e : EExc) : Refuses cfg m r → headIs isCfwsLeader r = true → getCfws m r = .error e → Entry cfg m r (.error e)
  | raisesBad (e : EExc) : Refuses cfg m r → headIs isCfwsLeader r = false → ¬ AtEnd r → getInvalidParameter cfg m r = .error e → Entry cfg m r (.error e)
  | raisesBlank (l : Tok) (u : Str) (e : EExc) : Refuses cfg m r → headIs isCfwsLeader r = true → getCfws m r = .ok (l, u) → ¬ AtEnd u → getInvalidParameter cfg m u = .error e → Entry cfg m r (.error e)
/-- The elements and defects of the whole text: those of its entries in their order, with a token for each semicolon between them. n bounds the number of entries. -/
inductive Entries (cfg : Cfg) : Nat → Str → EPy (List Tok × List Defect) → Prop
  | bound (r : Str) : Entries cfg 0 r (.error .fuel)
  | nil (n : Nat) : Entries cfg (n + 1) [] (.ok ([], []))
  | one (n : Nat) (r : Str) (ts : List Tok) (ds : List Defect) : r ≠ [] → Entry cfg n r (.ok (ts, ds, [])) → Entries cfg (n + 1) r (.ok (ts, ds))
  | more (n : Nat) (r : Str) (ts : List Tok) (ds : List Defect) (w : Str) (R : EPy (List Tok × List Defect)) : r ≠ [] → Entry cfg n r (.ok (ts, ds, 59 :: w)) → Entries cfg n w R →
      Entries cfg (n + 1) r (R.map fun q => (ts ++ Ct.SEP :: q.1, ds ++ q.2))
  | raises (n : Nat) (r : Str) (e : EExc) : r ≠ [] → Entry cfg n r (.error e) → Entries cfg (n + 1) r (.error e)
def mpNode (q : List Tok × List Defect) : Tok := .node .mimeParameters "mime-parameters" q.1 q.2 []
/-- Each text has a reading, and f gives the MimeParameters of it -/
def ParamsLaw (f : Cfg → Nat → Str → EPy Tok) : Prop := ∀ cfg n v, (∃ R, Entries cfg n v R) ∧ ∀ R, Entries cfg n v R → f cfg n v = R.map mpNode

theorem atEnd_iff (r : Str) : AtEnd r ↔ headIs (· != 59) r = false := by
  cases r with
  | nil => simp [AtEnd, headIs]
  | cons c w => simp [AtEnd, headIs]
theorem invLoop_end (cfg : Cfg) : ∀ (n : Nat) (v : Str) (p : Tok) (x : Tok × Str), invalidParameterLoop cfg n v p = .ok x → AtEnd x.2
  | 0, _, _, _, h => by cases h
  | n + 1, v, p, x, h => by
    unfold invalidParameterLoop at h
    split at h
    · cases h; exact .inl rfl
    · split at h
      · rename_i c _ hc; cases h; exact .inr ⟨_, by rw [show c = 59 by simpa using hc]⟩
      · split at h
        · exact invLoop_end cfg n _ _ x h
        · rename_i c rest _ _
          cases hg : getPhrase cfg n (c :: rest) with
          | error e => rw [hg] at h; cases h
          | ok y => rw [hg] at h; exact invLoop_end cfg n _ _ x h
theorem inv_end {cfg : Cfg} {n : Nat} {v : Str} {x : Tok × Str} (h : getInvalidParameter cfg n v = .ok x) : AtEnd x.2 := invLoop_end cfg n v _ x h
theorem entry_total (cfg : Cfg) (m : Nat) (r : Str) (hr : r ≠ []) : ∃ R, Entry cfg m r R := by
  cases h : getParameter cfg m r with
  | ok y =>
    obtain ⟨t, u⟩ := y
    by_cases hu : AtEnd u
    · exact ⟨_, .good t u h hu⟩
    · cases hi : getInvalidParameter cfg m u with
      | error e => exact ⟨_, .raisesTrail t u e h hu hi⟩
      | ok x => exact ⟨_, .trail t u x.1 x.2 h hu hi (inv_end hi)⟩
  | error e =>
    cases he : e.isHpe with
    | false => exact ⟨_, .raises e h he⟩
    | true =>
      have R : Refuses cfg m r := ⟨e, h, he⟩
      cases hc : headIs isCfwsLeader r with
      | true => cases hg : getCfws m r with
        | error e => exact ⟨_, .raisesCfws e R hc hg⟩
        | ok y =>
          obtain ⟨l, u⟩ := y
          by_cases hu : AtEnd u
          · rcases hu with rfl | ⟨w, rfl⟩
            · exact ⟨_, .last l R hc hg⟩
            · exact ⟨_, .blank l w R hc hg⟩
          · cases hi : getInvalidParameter cfg m u with
            | error e => exact ⟨_, .raisesBlank l u e R hc hg hu hi⟩
            | ok x => exact ⟨_, .blankBad l u x.1 x.2 R hc hg hu hi (inv_end hi)⟩
      | false =>
        by_cases hu : AtEnd r
        · rcases hu with rfl | w
          · exact absurd rfl hr
          · exact ⟨_, .empty R w⟩
        · cases hi : getInvalidParameter cfg m r with
          | error e => exact ⟨_, .raisesBad e R hc hu hi⟩
          | ok x => exact ⟨_, .bad x.1 x.2 R hc hu hi (inv_end hi)⟩
theorem entry_end {cfg : Cfg} {m : Nat} {r : Str} {ts : List Tok} {ds : List Defect} {X : Str} (h : Entry cfg m r (.ok (ts, ds, X))) : AtEnd X := by
  cases h with
  | good _ _ _ h => exact h
  | trail _ _ _ _ _ _ _ h => exact h
  | empty _ h => exact .inr h
  | blank l w _ _ _ => exact .inr ⟨w, rfl⟩
  | last _ _ _ _ => exact .inl rfl
  | bad _ _ _ _ _ _ h => exact h
  | blankBad _ _ _ _ _ _ _ _ _ h => exact h
theorem entries_total (cfg : Cfg) : ∀ (n : Nat) (v : Str), ∃ R, Entries cfg n v R
  | 0, v => ⟨_, .bound v⟩
  | n + 1, v => by
    by_cases hv : v = []
    · subst hv; exact ⟨_, .nil n⟩
    · obtain ⟨R, hR⟩ := entry_total cfg n v hv
      cases R with
      | error e => exact ⟨_, .raises n v e hv hR⟩
      | ok q =>
        obtain ⟨ts, ds, X⟩ := q
        rcases entry_end hR with rfl | ⟨w, rfl⟩
        · exact ⟨_, .one n v ts ds hv hR⟩
        · obtain ⟨R', h'⟩ := entries_total cfg n w
          exact ⟨_, .more n v ts ds w R' hv hR h'⟩
def nd (K : List Tok) (D : List Defect) : Tok := .node .mimeParameters "mime-parameters" K D []
/-- One round of the loop -/
theorem round (cfg : Cfg) (n : Nat) (r : Str) (hr : r ≠ []) (R : EPy (List Tok × List Defect × Str)) (h : Entry cfg n r R) (K : List Tok) (D : List Defect) :
    mimeParamsLoop cfg (n + 1) r (nd K D) = R.bind fun q => match q.2.2 with | [] => .ok (nd (K ++ q.1) (D ++ q.2.1)) | _ :: w => mimeParamsLoop cfg n w (nd (K ++ q.1 ++ [Ct.SEP]) (D ++ q.2.1)) := by
  obtain ⟨c, r, rfl⟩ : ∃ c w, r = c :: w := by cases r; exact absurd rfl hr; exact ⟨_, _, rfl⟩
  have hd : ∀ (p : Nat → Bool), headIs p (c :: r) = p c := fun _ => rfl
  conv => lhs; unfold mimeParamsLoop
  cases h with
  | good t X h1 h2 =>
    have h2' := (atEnd_iff X).1 h2
    rcases h2 with rfl | ⟨w, rfl⟩ <;> simp [h1, h2', bind, Except.bind, pure, Except.pure, nd, Tok.push, Ct.SEP]
  | trail t u x X h1 h2 h3 h4 =>
    have h2' : headIs (· != 59) u = true := by rw [atEnd_iff] at h2; simpa using h2
    rcases h4 with rfl | ⟨w, rfl⟩ <;> simp [h1, h2', h3, bind, Except.bind, pure, Except.pure, nd, Tok.push, Tok.setKids, Tok.addDefect, Tok.kids, Ct.SEP, trailing]
  | empty h1 h2 =>
    obtain ⟨e, h1, h3⟩ := h1; obtain ⟨w, h2⟩ := h2; cases h2
    have : isCfwsLeader 59 = false := by decide
    simp [h1, h3, this, headIs, bind, Except.bind, pure, Except.pure, nd, Tok.push, Tok.addDefect, Ct.SEP, noContent]
  | blank l w h1 h2 h3 =>
    obtain ⟨e, h1, h4⟩ := h1; rw [hd] at h2
    simp [h1, h4, h2, h3, headIs, bind, Except.bind, pure, Except.pure, nd, Tok.push, Tok.addDefect, Ct.SEP, noContent]
  | last l h1 h2 h3 =>
    obtain ⟨e, h1, h4⟩ := h1; rw [hd] at h2
    simp [h1, h4, h2, h3, headIs, bind, Except.bind, pure, Except.pure, nd, Tok.push, Tok.addDefect, Ct.SEP, noContent]
  | bad x X h1 h2 h3 h4 h5 =>
    obtain ⟨e, h1, h6⟩ := h1; rw [hd] at h2
    have hc : c ≠ 59 := fun e => h3 (.inr ⟨r, by rw [e]⟩)
    have h5' := (atEnd_iff X).1 h5
    rcases h5 with rfl | ⟨w, rfl⟩ <;> simp [h1, h6, h2, hc, h4, h5', headIs, bind, Except.bind, pure, Except.pure, nd, Tok.push, Tok.addDefect, Ct.SEP, notOne]
  | blankBad l u x X h1 h2 h3 h4 h5 h7 =>
    obtain ⟨e, h1, h6⟩ := h1; rw [hd] at h2
    obtain ⟨c', u, rfl⟩ : ∃ c w, u = c :: w := by cases u; exact absurd (.inl rfl) h4; exact ⟨_, _, rfl⟩
    have hc : c' ≠ 59 := fun e => h4 (.inr ⟨u, by rw [e]⟩)
    have h5' := (atEnd_iff X).1 h7
    rcases h7 with rfl | ⟨w, rfl⟩ <;> simp [h1, h6, h2, h3, hc, h5, h5', headIs, bind, Except.bind, pure, Except.pure, nd, Tok.push, Tok.addDefect, Ct.SEP, notOne]
  | raises e h1 h2 => simp [h1, h2, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
  | raisesTrail t u e h1 h2 h3 =>
    have h2' : headIs (· != 59) u = true := by rw [atEnd_iff] at h2; simpa using h2
    simp [h1, h2', h3, bind, Except.bind, pure, Except.pure, nd, Tok.push, Tok.kids]
  | raisesCfws e h1 h2 h3 => obtain ⟨e', h1, h6⟩ := h1; rw [hd] at h2; simp [h1, h6, h2, h3, bind, Except.bind, pure, Except.pure]
  | raisesBad e h1 h2 h3 h4 =>
    obtain ⟨e', h1, h6⟩ := h1; rw [hd] at h2
    have hc : c ≠ 59 := fun e => h3 (.inr ⟨r, by rw [e]⟩)
    simp [h1, h6, h2, hc, h4, bind, Except.bind, pure, Except.pure]
  | raisesBlank l u e h1 h2 h3 h4 h5 =>
    obtain ⟨e', h1, h6⟩ := h1; rw [hd] at h2
    obtain ⟨c', u, rfl⟩ : ∃ c w, u = c :: w := by cases u; exact absurd (.inl rfl) h4; exact ⟨_, _, rfl⟩
    have hc : c' ≠ 59 := fun e => h4 (.inr ⟨u, by rw [e]⟩)
    simp [h1, h6, h2, h3, hc, h5, bind, Except.bind, pure, Except.pure]
theorem loop_reads (cfg : Cfg) {n : Nat} {v : Str} {R : EPy (List Tok × List Defect)} (h : Entries cfg n v R) : ∀ K D, mimeParamsLoop cfg n v (nd K D) = R.map fun q => nd (K ++ q.1) (D ++ q.2) := by
  induction h with
  | bound r => intro K D; rfl
  | nil n => intro K D; simp [mimeParamsLoop, pure, Except.pure, Except.map]
  | one n r ts ds hr h => intro K D; rw [round cfg n r hr _ h]; rfl
  | more n r ts ds w R hr h _ ih =>
    intro K D; rw [round cfg n r hr _ h]
    show mimeParamsLoop cfg n w _ = _
    rw [ih]; cases R <;> simp [Except.map]
  | raises n r e hr h => intro K D; rw [round cfg n r hr _ h]; rfl
theorem paramsLaw_proven : ParamsLaw parseMimeParameters := fun cfg n v => ⟨entries_total cfg n v, fun R h => by
  have := loop_reads cfg h [] []
  simp only [List.nil_append] at this
  exact this⟩

/-! ### Wrong functions -/
theorem params_eq {f : Cfg → Nat → Str → EPy Tok} (h : ParamsLaw f) (cfg : Cfg) (n : Nat) (v : Str) : f cfg n v = parseMimeParameters cfg n v := by
  obtain ⟨⟨R, hR⟩, a⟩ := h cfg n v
  rw [a R hR, (paramsLaw_proven cfg n v).2 R hR]
def seen (r : EPy Tok) : Option (List (String × Str) × List Defect) := match r with | .ok t => some (t.kids.map fun k => (k.ty, k.repr), t.ds) | _ => none
theorem mpRefute {f : Cfg → Nat → Str → EPy Tok} (v : Str) (hn : seen (f cfgCaught 60 v) ≠ seen (parseMimeParameters cfgCaught 60 v)) : ¬ ParamsLaw f := fun h => hn (congrArg seen (params_eq h cfgCaught 60 v))
def onNode (g : List Tok → List Defect → List Tok × List Defect) (r : EPy Tok) : EPy Tok := r.map fun t => mpNode (g t.kids t.ds)
/-- What is no parameter is dropped, without a defect -/
theorem mp_wrong1 : ¬ ParamsLaw (fun cfg n v => onNode (fun ks ds => (ks.filter fun k => k.ty != "invalid-parameter", [])) (parseMimeParameters cfg n v)) := mpRefute (S "a=b;@x") (by decide +kernel)
/-- An empty entry is no defect -/
theorem mp_wrong2 : ¬ ParamsLaw (fun cfg n v => onNode (fun ks ds => (ks, ds.filter fun d => d != noContent)) (parseMimeParameters cfg n v)) := mpRefute (S "a=b;;c=d") (by decide +kernel)
/-- White space at the end is a defect too -/
theorem mp_wrong3 : ¬ ParamsLaw (fun cfg n v => onNode (fun ks ds => (ks, if (ks.getLast?.map Tok.ty) = some "cfws" then ds ++ [noContent] else ds)) (parseMimeParameters cfg n v)) := mpRefute (S "a=b; ") (by decide +kernel)
/-- The semicolons are left out -/
theorem mp_wrong4 : ¬ ParamsLaw (fun cfg n v => onNode (fun ks ds => (ks.filter fun k => k.ty != "parameter-separator", ds)) (parseMimeParameters cfg n v)) := mpRefute (S "a=b;c=d") (by decide +kernel)

/-! ### Values -/
/-- `a=b; ;@x;c="d"e` has a parameter, an empty entry, an invalid parameter and a parameter with text behind it, and `a=b; ` ends in white space without a defect -/
def ParamsLawAll (f : Cfg → Nat → Str → EPy Tok) : Prop := ParamsLaw f ∧
  ((f cfgCaught 60 (S "a=b; ;@x;c=\"d\"e")).toOption.map fun t => (t.kids.map Tok.ty, t.ds.length)) = some (["parameter", "parameter-separator", "cfws", "parameter-separator", "invalid-parameter", "parameter-separator", "invalid-parameter"], 3) ∧
  ((f cfgCaught 60 (S "a=b; ")).toOption.map fun t => (t.kids.map Tok.ty, t.ds.length)) = some (["parameter", "parameter-separator", "cfws"], 0)
def ParamsLawHere : Prop := ParamsLawAll parseMimeParameters
theorem paramsLawHere : ParamsLawHere := ⟨paramsLaw_proven, by decide +kernel, by decide +kernel⟩
end PyLean.TextLibs.Email.Mp
