import PyLean.TextLibs.ReParseHead

/-!
The recursion of `_parse_sub` and `_parse` (`Lib/re/_parser.py:452-884`): one step of each, by position, and
the proof that the fuel of `parse` is enough for every pattern.
-/

namespace PyLean.TextLibs.Re.Psr

open PyLean PyLean.TextLibs.Re
open PyLean.UnicodeObj (unicodeRepr)

set_option linter.unusedSimpArgs false

/-! ### One step of each function, the recursive calls being parameters -/

/-- `_parse(source, state, verbose, nested, first)` with `subpattern` so far. -/
abbrev SeqF := Bool → Nat → Bool → List Node → St → Seen (List Node)
/-- `_parse_sub(source, state, verbose, nested)`. -/
abbrev SubF := Bool → Nat → St → Seen (List Node)
/-- Its loop, with the alternatives so far. -/
abbrev AltF := Bool → Nat → List (List Node) → St → Seen (List (List Node))
/-- The rest of a group: `verbose`, `nested`, where its `(` is, and what followed that. -/
abbrev BodyF := Bool → Nat → Int → Head → St → Seen (List Node)

/-- `state.flags & SRE_FLAG_VERBOSE`. -/
def verboseNow (s : St) : Bool := decide ((s.gs.flags &&& FLAG_VERBOSE) ≠ 0)

/-- Where the tokenizer stands. -/
def St.pos (s : St) : Nat := s.tk.tell.toNat

theorem pos_at {s : St} {i : Nat} (h : At s.tk i) : s.pos = i := by rw [St.pos, tell_at h]; rfl

/-- `_parse` at `i`. `P` is `_parse` going on, `G` the rest of a group. -/
def seqStep (E : Env) (P : SeqF) (G : BodyF) (verbose : Bool) (nested : Nat) (first : Bool) (sub : List Node)
    (s : St) (i : Nat) : Seen (List Node) :=
  match tokAt s.tk.dec i with
  | none => .ok (unpackGroups sub, s)
  | some x =>
    if x = [124] ∨ x = [41] then .ok (unpackGroups sub, s)
    else
      let j := i + x.length
      let go (sub : List Node) (s : St) := P verbose nested first sub s
      if lone s.tk.dec j then failEnd s
      else if verbose ∧ isWhitespace x then go sub (s.mv j)
      else if verbose ∧ x = [35] then thenS (skipTo 10 s j) fun _ s => go sub s
      else if x.head? = some 92 then
        match escapeSpec E s.gs s.tk j (x.getD 1 0) with
        | .error e => .error (e, s.log)
        | .ok (code, k) => go (sub ++ [code]) (s.mv k)
      else if !isSpecial (x.headD 0) then go (sub ++ [.literal (x.headD 0)]) (s.mv j)
      else if x = [91] then thenS (charSetSpec E nested (s.mv j) j) fun r s => go (sub ++ [r.1]) s
      else if x = [42] ∨ x = [43] ∨ x = [63] ∨ x = [123] then
        thenS (quantSpec E sub x (s.mv j) j) fun r s => go r.1 s
      else if x = [46] then go (sub ++ [.any]) (s.mv j)
      else if x = [40] then
        thenS (headSpec E (first && sub.isEmpty) i (s.mv j) j) fun r s =>
        match r.1 with
        | .flags => P (verboseNow s) nested first sub s
        | head => thenS (G verbose nested i head s) fun items s => go (sub ++ items) s
      else if x = [94] then go (sub ++ [.at_ .beginning]) (s.mv j)
      else go (sub ++ [.at_ .end_]) (s.mv j)

/-- The `)` of the group opened at `start`. -/
def closeS (start : Int) (s : St) : Seen Unit :=
  if tokAt s.tk.dec s.pos = some [41] then
    if lone s.tk.dec (s.pos + 1) then failEnd s else .ok ((), s.mv (s.pos + 1))
  else fail s (lit "missing ), unterminated subpattern") start

/-- `state.opengroup(name)` in `_parse`: its error is at the name; without a name it is a `TypeError`. -/
def openS (name : Option Str) (s : St) : Seen Nat :=
  match opengroup name s.gs with
  | (.ok g, gs) => .ok (g, s.wg gs)
  | (.error (.pat msg _ _), _) =>
    match name with
    | some n => fail s msg ((s.pos : Int) - (n.length + 1))
    | none => .error (.type_ (lit "object of type 'NoneType' has no len()"), s.log)
  | (.error e, _) => .error (e, s.log)

/-- `state.closegroup(group, p)`. -/
def closeGroupS (group : Option Nat) (p : List Node) (s : St) : Seen Unit :=
  match group with
  | none => .ok ((), s)
  | some g =>
    match closegroup g p s.gs with
    | (.ok (), gs) => .ok ((), s.wg gs)
    | (.error e, _) => .error (e, s.log)

/-- The rest of a group. -/
def bodyStep (P : SeqF) (S : SubF) (verbose : Bool) (nested : Nat) (start : Int) (head : Head) (s : St) :
    Seen (List Node) :=
  match head with
  | .item n => .ok ([n], s)
  | .nothing | .flags => .ok ([], s)
  | .look negated dir reset =>
    thenS (S verbose (nested + 1) s) fun p s =>
    thenS (closeS start (if reset then s.wg { s.gs with lookbehindgroups := none } else s)) fun _ s =>
    .ok ([if !negated then .assert_ dir p else if p ≠ [] then .assertNot dir p else .failure], s)
  | .cond g =>
    thenS (P verbose (nested + 1) false [] s) fun yes s =>
    if tokAt s.tk.dec s.pos = some [124] then
      if lone s.tk.dec (s.pos + 1) then failEnd s
      else thenS (P verbose (nested + 1) false [] (s.mv (s.pos + 1))) fun no s =>
        if tokAt s.tk.dec s.pos = some [124] then
          fail s (lit "conditional backref with more than two branches") s.pos
        else thenS (closeS start s) fun _ s => .ok ([.grouprefExists g yes (some no)], s)
    else thenS (closeS start s) fun _ s => .ok ([.grouprefExists g yes none], s)
  | .group capture atomic name add del =>
    thenS (if capture then thenS (openS name s) fun g s => .ok (some g, s) else .ok (none, s)) fun group s =>
    thenS (S ((verbose || (add &&& FLAG_VERBOSE) ≠ 0) && (del &&& FLAG_VERBOSE) = 0) (nested + 1) s) fun p s =>
    thenS (closeS start s) fun _ s =>
    thenS (closeGroupS group p s) fun _ s =>
    .ok ([if atomic then .atomic p else .subpattern group add del p], s)

/-- The loop of `_parse_sub`: one alternative, and at a `|` the next; at the top level `verbose` is read
again, since the alternative may have set it. -/
def altStep (P : SeqF) (A : AltF) (verbose : Bool) (nested : Nat) (items : List (List Node)) (s : St) :
    Seen (List (List Node)) :=
  thenS (P verbose (nested + 1) (nested == 0 && items.isEmpty) [] s) fun item s =>
  if tokAt s.tk.dec s.pos = some [124] then
    if lone s.tk.dec (s.pos + 1) then failEnd s
    else A (if nested == 0 then verboseNow s else verbose) nested (items ++ [item]) (s.mv (s.pos + 1))
  else .ok (items ++ [item], s)

/-! ### The model takes these steps -/

/-- The four functions of the model with a given fuel. -/
def seqN (E : Env) (F : Nat) : SeqF := fun v n f sub s => obsS (parseSeq E F v n f sub s)
def subN (E : Env) (F : Nat) : SubF := fun v n s => obsS (parseSub E F v n s)
def altN (E : Env) (F : Nat) : AltF := fun v n items s => obsS (parseAlts E F v n items s)
def bodyN (E : Env) (F : Nat) : BodyF := fun v n start head s => obsS (groupBody E F v n start head s)

theorem seq_step (E : Env) (F : Nat) (verbose : Bool) (nested : Nat) (first : Bool) (sub : List Node) {s : St}
    {i : Nat} (h : At s.tk i) :
    seqN E (F + 1) verbose nested first sub s = seqStep E (seqN E F) (bodyN E F) verbose nested first sub s i := by
  unfold seqN
  rw [parseSeq, obsS_bind, obsS_snext h, thenS_ok]
  unfold seqStep
  cases hx : tokAt s.tk.dec i with
  | none => rfl
  | some x =>
    obtain ⟨he, hlt, hin⟩ := tokEnd_lt hx
    dsimp only
    rw [obsS_ite]
    by_cases c0 : x = [124] ∨ x = [41]
    · rw [if_pos c0, if_pos c0]; rfl
    rw [if_neg c0, if_neg c0, obsS_bind, obsS_sget h, he]
    by_cases l1 : lone s.tk.dec (i + x.length)
    · rw [if_pos l1, if_pos l1]; rfl
    rw [if_neg l1, if_neg l1, thenS_ok, obsS_ite]
    have h1 := at_mv s l1
    by_cases c1 : verbose = true ∧ isWhitespace x = true
    · rw [if_pos c1, if_pos c1]
    rw [if_neg c1, if_neg c1, obsS_ite]
    by_cases c2 : verbose = true ∧ x = [35]
    · rw [if_pos c2, if_pos c2, obsS_bind, obsS_loopFuel, thenS_ok, obsS_bind, lineComment_law _ _ _ h1 (by omega)]
      have : skipTo 10 (s.mv (i + x.length)) (i + x.length) = skipTo 10 s (i + x.length) := rfl
      rw [this]
      cases skipTo 10 s (i + x.length) <;> rfl
    rw [if_neg c2, if_neg c2, obsS_ite]
    by_cases c3 : x.head? = some 92
    · rw [if_pos c3, if_pos c3]
      rcases tok_shape hx with ⟨c, rfl, hc⟩ | ⟨c, rfl⟩
      · exact absurd c3 (by simpa using hc)
      · rw [obsS_bind, obsS_bind, obsS_get, thenS_ok, obsS_tkM, escapeLaw_proven E _ _ _ c h1]
        have : escapeSpec E (s.mv (i + ([92, c] : Str).length)).gs (s.mv (i + ([92, c] : Str).length)).tk
            (i + ([92, c] : Str).length) c = escapeSpec E s.gs s.tk (i + ([92, c] : Str).length) c := rfl
        rw [this]
        simp only [List.getD_cons_succ, List.getD_cons_zero]
        cases escapeSpec E s.gs s.tk (i + ([92, c] : Str).length) c with
        | error e => rfl
        | ok p => rfl
    rw [if_neg c3, if_neg c3, obsS_ite]
    by_cases c4 : (!isSpecial (x.headD 0)) = true
    · rw [if_pos c4, if_pos c4]
    rw [if_neg c4, if_neg c4, obsS_ite]
    by_cases c5 : x = [91]
    · rw [if_pos c5, if_pos c5, obsS_bind, charSet_law E nested h1]
      cases charSetSpec E nested (s.mv (i + x.length)) (i + x.length) <;> rfl
    rw [if_neg c5, if_neg c5, obsS_ite]
    by_cases c6 : x = [42] ∨ x = [43] ∨ x = [63] ∨ x = [123]
    · rw [if_pos c6, if_pos c6, obsS_bind, quantifier_law E sub x h1]
      cases quantSpec E sub x (s.mv (i + x.length)) (i + x.length) <;> rfl
    rw [if_neg c6, if_neg c6, obsS_ite]
    by_cases c7 : x = [46]
    · rw [if_pos c7, if_pos c7]
    rw [if_neg c7, if_neg c7, obsS_ite]
    by_cases c8 : x = [40]
    · rw [if_pos c8, if_pos c8, obsS_stell_ h1, obsS_bind]
      have e : ((i + x.length : Nat) : Int) - 1 = i := by rw [c8]; simp
      rw [e, groupHead_law E _ _ h1]
      cases headSpec E (first && sub.isEmpty) i (s.mv (i + x.length)) (i + x.length) with
      | error e => rfl
      | ok p =>
        obtain ⟨⟨hd, j⟩, s'⟩ := p
        simp only [dropPos, thenS_ok]
        cases hd <;> first
          | rfl
          | (rw [obsS_bind]; rfl)
    rw [if_neg c8, if_neg c8, obsS_ite]

theorem obsS_closeParen (start : Int) {s : St} {i : Nat} (h : At s.tk i) :
    obsS (closeParen start s) = closeS start s := by
  unfold closeParen closeS
  rw [obsS_bind, obsS_smatch h, pos_at h]
  by_cases c1 : tokAt s.tk.dec i = some [41]
  · rw [if_pos c1, if_pos c1]
    by_cases l1 : lone s.tk.dec (i + 1)
    · rw [if_pos l1, if_pos l1]; rfl
    · rw [if_neg l1, if_neg l1]; rfl
  · rw [if_neg c1, if_neg c1, thenS_ok]
    rw [if_pos (by rfl), obsS_stell_ h, obsS_serr h]
    congr 1; omega

theorem obsS_openGroup (name : Option Str) {s : St} {i : Nat} (h : At s.tk i) :
    obsS (openGroup name s) = openS name s := by
  unfold openGroup openS gsM
  cases hq : opengroup name s.gs with
  | mk r gs =>
    cases r with
    | ok g => rfl
    | error e =>
      cases e with
      | pat msg p q =>
        cases name with
        | none => rfl
        | some n =>
          dsimp only
          have h' : At ({ s with gs := gs } : St).tk i := h
          rw [obsS_serr h', pos_at h]; rfl
      | _ => rfl

theorem obsS_closeGroup (group : Option Nat) (p : List Node) (s : St) :
    obsS ((match group with
      | some g => gsM (closegroup g p)
      | none => pure () : M St Unit) s) = closeGroupS group p s := by
  cases group with
  | none => rfl
  | some g =>
    unfold closeGroupS gsM
    dsimp only
    cases closegroup g p s.gs with
    | mk r gs => cases r <;> rfl

theorem opened_tk {name : Option Str} {s s' : St} {g : Nat} (h : openS name s = .ok (g, s')) : s'.tk = s.tk := by
  unfold openS at h
  split at h
  · cases h; rfl
  · split at h <;> cases h
  · cases h

/-- Two results are the same, and the state left is that of `s` moved to a place at or after `i`. -/
def Same {α : Type} (s : St) (i : Nat) (a b : Seen α) : Prop :=
  a = b ∧ ∀ r s', a = .ok (r, s') → ∃ j, Adv s s' i j

theorem Same.error {α : Type} (s : St) (i : Nat) (e : Exc × Log) : Same (α := α) s i (.error e) (.error e) :=
  ⟨rfl, fun _ _ h => by cases h⟩

theorem Same.ok {α : Type} {s s' : St} {i j : Nat} (a : α) (h : Adv s s' i j) :
    Same s i (.ok (a, s')) (.ok (a, s')) := ⟨rfl, fun _ _ h' => by cases h'; exact ⟨j, h⟩⟩

theorem Same.of {α : Type} {s : St} {i : Nat} {a : Seen α} (h : ∀ r s', a = .ok (r, s') → ∃ j, Adv s s' i j) :
    Same s i a a := ⟨rfl, h⟩

theorem Same.from {α : Type} {s s' : St} {i j : Nat} {a b : Seen α} (h : Adv s s' i j) (h' : Same s' j a b) :
    Same s i a b := ⟨h'.1, fun r t e => by obtain ⟨k, hk⟩ := h'.2 r t e; exact ⟨k, h.trans hk⟩⟩

theorem Same.then {α β : Type} {s : St} {i : Nat} {a b : Seen α} {f g : α → St → Seen β} (h : Same s i a b)
    (h' : ∀ r s' j, a = .ok (r, s') → Adv s s' i j → Same s' j (f r s') (g r s')) :
    Same s i (thenS a f) (thenS b g) := by
  obtain ⟨rfl, h2⟩ := h
  cases a with
  | error e => exact Same.error s i e
  | ok p =>
    obtain ⟨r, s'⟩ := p
    obtain ⟨j, hj⟩ := h2 r s' rfl
    exact Same.from hj (h' r s' j rfl hj)

theorem alt_step (E : Env) (F : Nat) (verbose : Bool) (nested : Nat) (items : List (List Node)) {s : St} {i : Nat}
    (hP : ∀ r s', seqN E F verbose (nested + 1) (nested == 0 && items.isEmpty) [] s = .ok (r, s') →
      ∃ j, Adv s s' i j) :
    altN E (F + 1) verbose nested items s = altStep (seqN E F) (altN E F) verbose nested items s := by
  unfold altN
  rw [parseAlts, obsS_bind]
  unfold altStep
  change thenS (seqN E F verbose (nested + 1) (nested == 0 && items.isEmpty) [] s) _ = _
  cases hq : seqN E F verbose (nested + 1) (nested == 0 && items.isEmpty) [] s with
  | error e => rfl
  | ok p =>
    obtain ⟨item, s'⟩ := p
    obtain ⟨j, hj⟩ := hP _ _ hq
    have h1 := hj.at
    simp only [thenS_ok]
    rw [obsS_bind, obsS_smatch h1, pos_at h1]
    by_cases c1 : tokAt s'.tk.dec j = some [124]
    · rw [if_pos c1, if_pos c1]
      by_cases l1 : lone s'.tk.dec (j + 1)
      · rw [if_pos l1, if_pos l1]; rfl
      · rw [if_neg l1, if_neg l1]; rfl
    · rw [if_neg c1, if_neg c1]; rfl

theorem sub_step (E : Env) (F : Nat) (verbose : Bool) (nested : Nat) (s : St) :
    subN E (F + 1) verbose nested s =
      thenS (altN E F verbose nested [] s) fun items s => .ok (finishSub items, s) := by
  unfold subN
  rw [parseSub, obsS_bind]
  rfl

theorem body_step (E : Env) (F : Nat) (verbose : Bool) (nested : Nat) (start : Int) (head : Head) {s : St} {i : Nat}
    (h : At s.tk i)
    (hP : ∀ v n f sub t k, At t.tk k → i ≤ k → t.tk.dec = s.tk.dec → ∀ r s', seqN E F v n f sub t = .ok (r, s') → ∃ j, Adv t s' k j)
    (hS : ∀ v n t k, At t.tk k → i ≤ k → t.tk.dec = s.tk.dec → ∀ r s', subN E F v n t = .ok (r, s') → ∃ j, Adv t s' k j) :
    bodyN E (F + 1) verbose nested start head s =
      bodyStep (seqN E F) (subN E F) verbose nested start head s := by
  unfold bodyN
  rw [groupBody.eq_def]
  unfold bodyStep
  cases head with
  | item n => rfl
  | nothing => rfl
  | flags => rfl
  | look negated dir reset =>
    dsimp only
    rw [obsS_bind]
    change thenS (subN E F verbose (nested + 1) s) _ = _
    cases hq : subN E F verbose (nested + 1) s with
    | error e => rfl
    | ok p =>
      obtain ⟨p, s1⟩ := p
      obtain ⟨j, hj⟩ := hS _ _ _ _ h (Nat.le_refl _) rfl _ _ hq
      simp only [thenS_ok]
      rw [obsS_bind]
      have : obsS (endLook reset s1) = .ok ((), if reset then s1.wg { s1.gs with lookbehindgroups := none } else s1) := by
        unfold endLook; cases reset <;> rfl
      rw [this, thenS_ok, obsS_bind]
      have hA : At (if reset = true then s1.wg { s1.gs with lookbehindgroups := none } else s1).tk j := by
        cases reset <;> exact hj.at
      rw [obsS_closeParen start hA]
      cases closeS start (if reset = true then s1.wg { s1.gs with lookbehindgroups := none } else s1) <;> rfl
  | cond g =>
    dsimp only
    rw [obsS_bind]
    change thenS (seqN E F verbose (nested + 1) false [] s) _ = _
    cases hq : seqN E F verbose (nested + 1) false [] s with
    | error e => rfl
    | ok p =>
      obtain ⟨yes, s1⟩ := p
      obtain ⟨j, hj⟩ := hP _ _ _ _ _ _ h (Nat.le_refl _) rfl _ _ hq
      have h1 := hj.at
      simp only [thenS_ok]
      rw [obsS_bind, obsS_bind, obsS_smatch h1, pos_at h1]
      by_cases c1 : tokAt s1.tk.dec j = some [124]
      · rw [if_pos c1, if_pos c1]
        by_cases l1 : lone s1.tk.dec (j + 1)
        · rw [if_pos l1, if_pos l1]; rfl
        · rw [if_neg l1, if_neg l1, thenS_ok, if_pos (rfl : true = true), obsS_bind]
          change thenS (thenS (seqN E F verbose (nested + 1) false [] (s1.mv (j + 1))) _) _ = _
          cases hq2 : seqN E F verbose (nested + 1) false [] (s1.mv (j + 1)) with
          | error e => rfl
          | ok p =>
            obtain ⟨no, s2⟩ := p
            obtain ⟨k, hk⟩ := hP _ _ _ _ _ _ (at_mv s1 l1) (by have := hj.1; omega) hj.dec _ _ hq2
            have h2 := hk.at
            simp only [thenS_ok]
            rw [obsS_bind, obsS_snext h2, thenS_ok, obsS_ite, pos_at h2]
            by_cases c2 : tokAt s2.tk.dec k = some [124]
            · rw [if_pos c2, if_pos c2, obsS_serr h2, Int.sub_zero]; rfl
            · rw [if_neg c2, if_neg c2, obsS_pure, thenS_ok, obsS_bind, obsS_closeParen start h2]
              cases closeS start s2 <;> rfl
      · rw [if_neg c1, if_neg c1, thenS_ok, if_neg Bool.false_ne_true, obsS_pure, thenS_ok, obsS_bind,
          obsS_closeParen start h1]
        cases closeS start s1 <;> rfl
  | group capture atomic name add del =>
    dsimp only
    rw [obsS_bind]
    have h0 : obsS ((if capture then some <$> openGroup name else pure none : M St (Option Nat)) s) =
        (if capture then thenS (openS name s) fun g s => .ok (some g, s) else .ok (none, s)) := by
      rw [obsS_ite]
      cases capture with
      | false => rfl
      | true =>
        simp only [if_true]
        rw [← obsS_openGroup name h]
        show obsS ((openGroup name >>= fun g => pure (some g)) s) = _
        rw [obsS_bind]; rfl
    rw [h0]
    cases hq0 : (if capture then thenS (openS name s) fun g s => .ok (some g, s) else .ok (none, s) : Seen (Option Nat)) with
    | error e => rfl
    | ok p =>
      obtain ⟨group, s1⟩ := p
      have ht : s1.tk = s.tk := by
        cases capture with
        | false => simp only [Bool.false_eq_true, if_false] at hq0; cases hq0; rfl
        | true =>
          simp only [if_true] at hq0
          cases ho : openS name s with
          | error e => rw [ho] at hq0; cases hq0
          | ok p => obtain ⟨g, s'⟩ := p; rw [ho] at hq0; cases hq0; exact opened_tk ho
      have h1 : At s1.tk i := by rw [ht]; exact h
      simp only [thenS_ok]
      rw [obsS_bind]
      change thenS (subN E F _ (nested + 1) s1) _ = _
      cases hq : subN E F ((verbose || (add &&& FLAG_VERBOSE) ≠ 0) && (del &&& FLAG_VERBOSE) = 0) (nested + 1) s1 with
      | error e => rfl
      | ok p =>
        obtain ⟨p, s2⟩ := p
        obtain ⟨j, hj⟩ := hS _ _ _ _ h1 (Nat.le_refl _) (by rw [ht]) _ _ hq
        simp only [thenS_ok]
        rw [obsS_bind, obsS_closeParen start hj.at]
        cases closeS start s2 with
        | error e => rfl
        | ok q =>
          obtain ⟨u, s3⟩ := q
          simp only [thenS_ok]
          rw [← obsS_closeGroup]
          cases group with
          | none => rfl
          | some g => rw [obsS_bind]; rfl

/-! ### The fuel does not matter -/

theorem closeS_ok {start : Int} {s s' : St} {i : Nat} {u : Unit} (h : At s.tk i)
    (hq : closeS start s = .ok (u, s')) : ∃ j, Adv s s' i j := by
  unfold closeS at hq
  rw [pos_at h] at hq
  by_cases c1 : tokAt s.tk.dec i = some [41]
  · rw [if_pos c1] at hq
    by_cases l1 : lone s.tk.dec (i + 1)
    · rw [if_pos l1] at hq; cases hq
    · rw [if_neg l1] at hq; cases hq; exact ⟨i + 1, by omega, l1, rfl⟩
  · rw [if_neg c1] at hq; cases hq

theorem closeGroupS_tk {group : Option Nat} {p : List Node} {s s' : St} {u : Unit}
    (hq : closeGroupS group p s = .ok (u, s')) : s'.tk = s.tk := by
  unfold closeGroupS at hq
  cases group with
  | none => cases hq; rfl
  | some g => dsimp only at hq; split at hq <;> cases hq; rfl

theorem Adv.of_tk {s s' : St} {i : Nat} (h : At s.tk i) (e : s'.tk = s.tk) : Adv s s' i i :=
  ⟨Nat.le_refl _, h.1, by rw [e]; exact h.2⟩

theorem seqStep_same (E : Env) {P P' : SeqF} {G G' : BodyF} {s : St} {i : Nat} (h : At s.tk i)
    (hP : i < s.tk.dec.length → ∀ v n f sub t j, At t.tk j → i < j → t.tk.dec = s.tk.dec →
      Same t j (P v n f sub t) (P' v n f sub t))
    (hG : i < s.tk.dec.length → ∀ v n st hd t j, At t.tk j → i < j → t.tk.dec = s.tk.dec →
      Same t j (G v n st hd t) (G' v n st hd t))
    (verbose : Bool) (nested : Nat) (first : Bool) (sub : List Node) :
    Same s i (seqStep E P G verbose nested first sub s i) (seqStep E P' G' verbose nested first sub s i) := by
  unfold seqStep
  cases hx : tokAt s.tk.dec i with
  | none => exact Same.ok _ (Adv.refl h)
  | some x =>
    obtain ⟨he, hlt, hin⟩ := tokEnd_lt hx
    rw [he] at hlt
    have hP := hP hin
    have hG := hG hin
    dsimp only
    by_cases c0 : x = [124] ∨ x = [41]
    · rw [if_pos c0, if_pos c0]; exact Same.ok _ (Adv.refl h)
    rw [if_neg c0, if_neg c0]
    by_cases l1 : lone s.tk.dec (i + x.length)
    · rw [if_pos l1, if_pos l1]; exact Same.error _ _ _
    rw [if_neg l1, if_neg l1]
    have h1 := at_mv s l1
    have a1 : Adv s (s.mv (i + x.length)) i (i + x.length) := ⟨by omega, l1, rfl⟩
    -- going on from a later place
    have go : ∀ {v sub t j}, Adv (s.mv (i + x.length)) t (i + x.length) j →
        Same s i (P v nested first sub t) (P' v nested first sub t) := by
      intro v sub t j ht
      have a := a1.trans ht
      exact Same.from a (hP _ _ _ _ _ j a.at (by have := ht.1; omega) a.dec)
    have go0 : ∀ {v sub}, Same s i (P v nested first sub (s.mv (i + x.length)))
        (P' v nested first sub (s.mv (i + x.length))) := fun {v sub} => go (Adv.refl h1)
    by_cases c1 : verbose = true ∧ isWhitespace x = true
    · rw [if_pos c1, if_pos c1]; exact go0
    rw [if_neg c1, if_neg c1]
    by_cases c2 : verbose = true ∧ x = [35]
    · rw [if_pos c2, if_pos c2]
      cases hk : skipTo 10 s (i + x.length) with
      | error e => exact Same.error _ _ _
      | ok p =>
        obtain ⟨⟨b, j⟩, t⟩ := p
        obtain ⟨k1, k2, rfl⟩ := skipTo_ok hk
        exact go (j := j) ⟨k1, k2, rfl⟩
    rw [if_neg c2, if_neg c2]
    by_cases c3 : x.head? = some 92
    · rw [if_pos c3, if_pos c3]
      cases hq : escapeSpec E s.gs s.tk (i + x.length) (x.getD 1 0) with
      | error e => exact Same.error _ _ _
      | ok p =>
        obtain ⟨code, k⟩ := p
        obtain ⟨k1, k2⟩ := escapeSpec_ok l1 hq
        exact go (j := k) ⟨k1, k2, rfl⟩
    rw [if_neg c3, if_neg c3]
    by_cases c4 : (!isSpecial (x.headD 0)) = true
    · rw [if_pos c4, if_pos c4]; exact go0
    rw [if_neg c4, if_neg c4]
    by_cases c5 : x = [91]
    · rw [if_pos c5, if_pos c5]
      cases hq : charSetSpec E nested (s.mv (i + x.length)) (i + x.length) with
      | error e => exact Same.error _ _ _
      | ok p =>
        obtain ⟨⟨r, j⟩, t⟩ := p
        exact go (charSetSpec_ok h1 hq)
    rw [if_neg c5, if_neg c5]
    by_cases c6 : x = [42] ∨ x = [43] ∨ x = [63] ∨ x = [123]
    · rw [if_pos c6, if_pos c6]
      cases hq : quantSpec E sub x (s.mv (i + x.length)) (i + x.length) with
      | error e => exact Same.error _ _ _
      | ok p =>
        obtain ⟨⟨r, j⟩, t⟩ := p
        exact go (quantSpec_ok h1 hq)
    rw [if_neg c6, if_neg c6]
    by_cases c7 : x = [46]
    · rw [if_pos c7, if_pos c7]; exact go0
    rw [if_neg c7, if_neg c7]
    by_cases c8 : x = [40]
    · rw [if_pos c8, if_pos c8]
      cases hq : headSpec E (first && sub.isEmpty) i (s.mv (i + x.length)) (i + x.length) with
      | error e => exact Same.error _ _ _
      | ok p =>
        obtain ⟨⟨hd, j⟩, t⟩ := p
        have ht := headSpec_ok h1 hq
        have a := a1.trans ht
        have hij : i < j := by have := ht.1; omega
        have hb : ∀ hd, Same s i (thenS (G verbose nested i hd t) fun items s => P verbose nested first (sub ++ items) s)
            (thenS (G' verbose nested i hd t) fun items s => P' verbose nested first (sub ++ items) s) := by
          intro hd
          refine Same.from a ((hG _ _ _ _ _ j a.at hij a.dec).then fun r t' k _ hk => ?_)
          exact hP _ _ _ _ _ k hk.at (by have := hk.1; omega) (by rw [hk.dec, a.dec])
        simp only [thenS_ok]
        cases hd <;> first
          | exact hb _
          | exact go ht
    rw [if_neg c8, if_neg c8]
    by_cases c9 : x = [94]
    · rw [if_pos c9, if_pos c9]; exact go0
    · rw [if_neg c9, if_neg c9]; exact go0

theorem bodyStep_same {P P' : SeqF} {S S' : SubF} {s : St} {i : Nat} (h : At s.tk i)
    (hP : ∀ v n f sub t j, At t.tk j → i ≤ j → t.tk.dec = s.tk.dec → Same t j (P v n f sub t) (P' v n f sub t))
    (hS : ∀ v n t j, At t.tk j → i ≤ j → t.tk.dec = s.tk.dec → Same t j (S v n t) (S' v n t))
    (verbose : Bool) (nested : Nat) (start : Int) (head : Head) :
    Same s i (bodyStep P S verbose nested start head s) (bodyStep P' S' verbose nested start head s) := by
  have close : ∀ {β : Type} {t : St} {j : Nat} (f : Unit → St → Seen β), At t.tk j →
      (∀ u t' k, Adv t t' j k → Same t' k (f u t') (f u t')) → Same t j (thenS (closeS start t) f) (thenS (closeS start t) f) := by
    intro β t j f ht hf
    exact (Same.of fun r t' e => closeS_ok ht e).then fun r t' k _ hk => hf r t' k hk
  unfold bodyStep
  cases head with
  | item n => exact Same.ok _ (Adv.refl h)
  | nothing => exact Same.ok _ (Adv.refl h)
  | flags => exact Same.ok _ (Adv.refl h)
  | look negated dir reset =>
    dsimp only
    refine (hS _ _ _ _ h (Nat.le_refl _) rfl).then fun p t j _ hj => ?_
    have a : Adv t (if reset then t.wg { t.gs with lookbehindgroups := none } else t) j j :=
      Adv.of_tk hj.at (by cases reset <;> rfl)
    exact Same.from a (close _ a.at fun u t' k hk => Same.ok _ (Adv.refl hk.at))
  | cond g =>
    dsimp only
    refine (hP _ _ _ _ _ _ h (Nat.le_refl _) rfl).then fun yes t j _ hj => ?_
    have h1 := hj.at
    rw [pos_at h1]
    by_cases c1 : tokAt t.tk.dec j = some [124]
    · rw [if_pos c1, if_pos c1]
      by_cases l1 : lone t.tk.dec (j + 1)
      · rw [if_pos l1, if_pos l1]; exact Same.error _ _ _
      rw [if_neg l1, if_neg l1]
      have a : Adv t (t.mv (j + 1)) j (j + 1) := ⟨by omega, l1, rfl⟩
      refine Same.from a ((hP _ _ _ _ _ _ a.at (by have := hj.1; omega) hj.dec).then fun no t' k _ hk => ?_)
      rw [pos_at hk.at]
      by_cases c2 : tokAt t'.tk.dec k = some [124]
      · rw [if_pos c2]; exact Same.error _ _ _
      · rw [if_neg c2]; exact close _ hk.at fun u t' k hk => Same.ok _ (Adv.refl hk.at)
    · rw [if_neg c1, if_neg c1]; exact close _ h1 fun u t' k hk => Same.ok _ (Adv.refl hk.at)
  | group capture atomic name add del =>
    dsimp only
    have h0 : ∀ r t, (if capture then thenS (openS name s) fun g s => .ok (some g, s) else .ok (none, s) : Seen (Option Nat)) =
        .ok (r, t) → ∃ j, Adv s t i j := by
      intro r t hq
      cases capture with
      | false => simp only [Bool.false_eq_true, if_false] at hq; cases hq; exact ⟨i, Adv.refl h⟩
      | true =>
        simp only [if_true] at hq
        cases ho : openS name s with
        | error e => rw [ho] at hq; cases hq
        | ok p => obtain ⟨g, s'⟩ := p; rw [ho] at hq; cases hq; exact ⟨i, Adv.of_tk h (opened_tk ho)⟩
    refine (Same.of h0).then fun group t j _ hj => ?_
    refine (hS _ _ _ _ hj.at hj.1 hj.dec).then fun p t' k _ hk => ?_
    refine close _ hk.at fun u t2 l hl => ?_
    exact (Same.of fun r t3 e => ⟨l, Adv.of_tk hl.at (closeGroupS_tk e)⟩).then fun r t3 m _ hm =>
      Same.ok _ (Adv.refl hm.at)

theorem altStep_same {P P' : SeqF} {A A' : AltF} {s : St} {i : Nat} (h : At s.tk i)
    (hP : ∀ v n f sub, Same s i (P v n f sub s) (P' v n f sub s))
    (hA : i < s.tk.dec.length → ∀ v n items t j, At t.tk j → i < j → t.tk.dec = s.tk.dec →
      Same t j (A v n items t) (A' v n items t))
    (verbose : Bool) (nested : Nat) (items : List (List Node)) :
    Same s i (altStep P A verbose nested items s) (altStep P' A' verbose nested items s) := by
  unfold altStep
  refine (hP _ _ _ _).then fun item t j _ hj => ?_
  rw [pos_at hj.at]
  by_cases c1 : tokAt t.tk.dec j = some [124]
  · rw [if_pos c1, if_pos c1]
    by_cases l1 : lone t.tk.dec (j + 1)
    · rw [if_pos l1, if_pos l1]; exact Same.error _ _ _
    · rw [if_neg l1, if_neg l1]
      have a : Adv t (t.mv (j + 1)) j (j + 1) := ⟨by omega, l1, rfl⟩
      have hin := (tokEnd_lt c1).2.2
      rw [hj.dec] at hin
      have := hj.1
      exact Same.from a (hA (by omega) _ _ _ _ _ a.at (by omega) hj.dec)
  · rw [if_neg c1, if_neg c1]; exact Same.ok _ (Adv.refl hj.at)

/-- With enough fuel for the text from `i` on, one more turn changes nothing. -/
theorem enough (E : Env) : ∀ F : Nat,
    (∀ v n f sub s i, At s.tk i → 4 * (s.tk.dec.length - i) + 1 ≤ F →
      Same s i (seqN E F v n f sub s) (seqN E (F + 1) v n f sub s)) ∧
    (∀ v n items s i, At s.tk i → 4 * (s.tk.dec.length - i) + 2 ≤ F →
      Same s i (altN E F v n items s) (altN E (F + 1) v n items s)) ∧
    (∀ v n s i, At s.tk i → 4 * (s.tk.dec.length - i) + 3 ≤ F →
      Same s i (subN E F v n s) (subN E (F + 1) v n s)) ∧
    (∀ v n st hd s i, At s.tk i → 4 * (s.tk.dec.length - i) + 4 ≤ F →
      Same s i (bodyN E F v n st hd s) (bodyN E (F + 1) v n st hd s)) := by
  intro F
  induction F with
  | zero => exact ⟨fun _ _ _ _ _ _ _ h => by omega, fun _ _ _ _ _ _ h => by omega, fun _ _ _ _ _ h => by omega,
      fun _ _ _ _ _ _ _ h => by omega⟩
  | succ F ih =>
    obtain ⟨iP, iA, iS, iG⟩ := ih
    refine ⟨fun v n f sub s i h hF => ?_, fun v n items s i h hF => ?_, fun v n s i h hF => ?_,
      fun v n st hd s i h hF => ?_⟩
    · rw [seq_step E F v n f sub h, seq_step E (F + 1) v n f sub h]
      exact seqStep_same E h
        (fun hin v n f sub t j ht hj hd => iP _ _ _ _ _ j ht (by rw [hd]; omega))
        (fun hin v n st hd' t j ht hj hd => iG _ _ _ _ _ j ht (by rw [hd]; omega)) v n f sub
    · have hP : ∀ v n f sub, Same s i (seqN E F v n f sub s) (seqN E (F + 1) v n f sub s) :=
        fun v n f sub => iP _ _ _ _ _ i h (by omega)
      rw [alt_step E F v n items fun r s' e => (hP _ _ _ _).2 r s' e,
        alt_step E (F + 1) v n items fun r s' e => (hP _ _ _ _).2 r s' ((hP _ _ _ _).1.trans e)]
      exact altStep_same h hP (fun hin v n items t j ht hj hd => iA _ _ _ _ j ht (by rw [hd]; omega)) v n items
    · rw [sub_step, sub_step]
      exact (iA _ _ _ _ i h (by omega)).then fun r t j _ hj => Same.ok _ (Adv.refl hj.at)
    · have hP : ∀ v n f sub t j, At t.tk j → i ≤ j → t.tk.dec = s.tk.dec →
          Same t j (seqN E F v n f sub t) (seqN E (F + 1) v n f sub t) :=
        fun v n f sub t j ht hj hd => iP _ _ _ _ _ j ht (by rw [hd]; omega)
      have hS : ∀ v n t j, At t.tk j → i ≤ j → t.tk.dec = s.tk.dec →
          Same t j (subN E F v n t) (subN E (F + 1) v n t) :=
        fun v n t j ht hj hd => iS _ _ _ j ht (by rw [hd]; omega)
      rw [body_step E F v n st hd h (fun v n f sub t k ht hk hd r s' e => (hP v n f sub t k ht hk hd).2 r s' e)
          (fun v n t k ht hk hd r s' e => (hS v n t k ht hk hd).2 r s' e),
        body_step E (F + 1) v n st hd h
          (fun v n f sub t k ht hk hd r s' e => (hP v n f sub t k ht hk hd).2 r s' ((hP v n f sub t k ht hk hd).1.trans e))
          (fun v n t k ht hk hd r s' e => (hS v n t k ht hk hd).2 r s' ((hS v n t k ht hk hd).1.trans e))]
      exact bodyStep_same h hP hS v n st hd

end PyLean.TextLibs.Re.Psr
