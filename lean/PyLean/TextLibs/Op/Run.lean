import PyLean.TextLibs.Op.Obj

/-! The mirrored bodies of the parsing methods, run in the outside of Op/Obj.lean, compute the functions on texts of Op/Cmd.lean. -/

namespace PyLean.TextLibs.Op

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.Cli (raise tryX cs bind_run pure_run raise_run)

section
variable {S : Type} {E : Env S} {s : CS S}

theorem bindOk {α β : Type} {m : CM S α} {f : α → CM S β} {s s' : CS S} {a : α} (h : m s = (.ok a, s')) : (m >>= f) s = f a s' := by rw [bind_run, h]
theorem bindErr {α β : Type} {m : CM S α} {f : α → CM S β} {s s' : CS S} {e : Ob} (h : m s = (.error e, s')) : (m >>= f) s = (.error e, s') := by rw [bind_run, h]
/-- The next step gives `a` and leaves the state `s'`. -/
macro "step " a:term " | " s:term : tactic => `(tactic| (refine Eq.trans (bindOk (a := $a) (s' := $s) ?_) ?_; · rfl))
macro "step " a:term " | " s:term " by " t:tacticSeq : tactic => `(tactic| (refine Eq.trans (bindOk (a := $a) (s' := $s) ?_) ?_; · $t))
/-- Two states that differ only in the iterators -/
def Same (s s' : CS S) : Prop := s'.rargs = s.rargs ∧ s'.largs = s.largs ∧ s'.vals = s.vals
theorem p_in (t : T) : (prim E).test "_ in _" [.str t, .long] = pure (decide (t ∈ E.keys)) := by rcases t with _ | ⟨c, _ | _⟩ <;> rfl
/-- A loop over the texts of an iterator with a body that only computes -/
theorem for_texts {β : Type} {W : World (CS S) Ob} (hW : W.next = (prim E).next) {body : β → Ob → CM S β} {f : β → T → β} (hb : ∀ b t s, body b (.str t) s = (.ok (f b t), s)) (k : Nat) :
    ∀ (l : List T) (n : Nat) (b : β) (s : CS S), s.its k = l → l.length < n → ∃ s', forX W body (.it k) n b s = (.ok (l.foldl f b), s') ∧ Same s s' := by
  intro l; induction l with
  | nil =>
    intro n b s h hn; obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    refine ⟨s, ?_, rfl, rfl, rfl⟩; unfold forX whileX; rw [hW]
    have : (prim E).next (.it k) s = (.ok none, s) := by show (match s.its k with | [] => _ | _ :: _ => _ : CM S _) s = _; rw [h]; rfl
    rw [bindOk (s' := s) (a := .inr b)]
    · rfl
    · rw [bindOk this]; rfl
  | cons t l ih =>
    intro n b s h hn; obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    let s1 : CS S := { s with its := fun j => if j = k then l else s.its j }
    have : (prim E).next (.it k) s = (.ok (some (.str t)), s1) := by show (match s.its k with | [] => _ | _ :: _ => _ : CM S _) s = _; rw [h]; rfl
    obtain ⟨s2, h2, e⟩ := ih n (f b t) s1 (by show (if k = k then l else _) = l; rw [if_pos rfl]) (by simp at hn; omega)
    refine ⟨s2, ?_, e⟩; unfold forX whileX; rw [hW]
    rw [bindOk (s' := s1) (a := .inl (f b t))]
    · rw [← hW]; exact h2
    · rw [bindOk this]; dsimp only; rw [bindOk (hb b t s1)]; rfl
theorem foldl_filter (p : T → Bool) (l : List T) (b : List Ob) : l.foldl (fun r t => if p t then r ++ [.str t] else r) b = b ++ (l.filter p).map .str := by
  induction l generalizing b with
  | nil => simp
  | cons t l ih => rw [List.foldl_cons, ih]; by_cases h : p t = true <;> simp [h]
theorem strs_map (l : List T) : (prim E).lst (l.map .str) = .strs l := by
  show Ob.strs _ = _; rw [List.filterMap_map]; congr 1; exact List.filterMap_some
/-- `_match_abbrev` gives the option string that `matchT` gives, or raises what it raises. -/
theorem match_run (t : T) (s : CS S) : ∃ s', matchAbbrev (prim E) (E.long.length + 1) (.str t, .long) s = ((matchT E t).map .str, s') ∧ Same s s' := by
  unfold matchAbbrev matchT; dsimp only; rw [p_in, bindOk (pure_run _ _)]
  by_cases h : t ∈ E.keys
  · rw [if_pos h, if_pos (decide_eq_true h)]; exact ⟨s, rfl, rfl, rfl, rfl⟩
  · rw [if_neg h, if_neg (by simpa using h)]
    let s1 : CS S := { s with its := fun k => if k = s.top then E.keys else s.its k, top := s.top + 1 }
    obtain ⟨s2, h2, e⟩ := for_texts (E := E) (W := prim E) rfl (body := fun r w => do if (← asks (prim E) "_.startswith(_)" [w, .str t]) = true then return r ++ [w] else return r)
      (f := fun r w => if t.isPrefixOf w then r ++ [.str w] else r) (fun b w s => by
        show (if t.isPrefixOf w = true then pure (b ++ [.str w]) else pure b : CM S _) s = _; split <;> rfl)
      s.top E.keys (E.long.length + 1) [] s1 (by show (if s.top = s.top then _ else _) = _; rw [if_pos rfl]) (by unfold Env.keys; simp)
    rw [foldl_filter, List.nil_append] at h2
    refine ⟨s2, ?_, e⟩
    step (Ob.strs E.keys) | s
    step ((E.keys.filter (t.isPrefixOf ·)).map Ob.str) | s2 by
      unfold over
      step (Ob.it s.top) | s1
      exact h2
    match hf : E.keys.filter (t.isPrefixOf ·) with
    | [] => rfl
    | [w] => rfl
    | a :: b :: r =>
      dsimp only [List.map]; unfold onlyOne; dsimp only
      step (Ob.strs (sortT (a :: b :: r))) | s2 by
        have := strs_map (E := E) (a :: b :: r); dsimp only [List.map] at this; rw [this]; rfl
      rfl
/-- `_match_long_opt` too -/
theorem matchLong_run (t : T) (s : CS S) : ∃ s', (lev2 E).call "_._match_long_opt(_)" [.self, .str t] s = ((matchT E t).map .str, s') ∧ Same s s' := match_run t s

/-! ### The value of an option -/

theorem values_run (o : T) (i n : Nat) (hn : E.nargs i = some n) (s : CS S) :
    values_ (lev2 E) .self .rargs (.str o) (.opt i) s = match takeT o n s.rargs with
      | .ok (v, r) => (.ok (some (ofVal v)), { s with rargs := r })
      | .error e => (.error e, s) := by
  unfold values_ takeT quit
  step (Ob.int n) | s by
    show (pure (match E.nargs i with | some n => Ob.int n | none => .none) : CM S _) s = _; rw [hn]; rfl
  step (s.rargs.length : Int) | s
  step (decide ((s.rargs.length : Int) < n)) | s
  by_cases h : s.rargs.length < n
  · rw [if_pos h, if_pos (by simpa using h)]
    step (Ob.str (if (n : Int) = 1 then cs "%(option)s option requires %(number)d argument" else cs "%(option)s option requires %(number)d arguments")) | s
    step (Ob.str (needs o n)) | s by
      show ((Except.ok (Ob.str (o ++ cs " option requires " ++ dig 30 (n : Int).toNat ++ (if (n : Int) = 1 then cs "%(option)s option requires %(number)d argument" else cs "%(option)s option requires %(number)d arguments").drop _)), s) : Except Ob Ob × CS S) = _
      unfold needs; by_cases h1 : n = 1
      · subst h1; rfl
      · rw [if_neg h1, if_neg (by omega)]; rfl
    exact bindErr rfl
  · rw [if_neg h, if_neg (by simpa using h)]
    step ((n : Int) == 1) | s
    by_cases h1 : n = 1
    · subst h1; rw [if_pos rfl, if_pos (by rfl)]
      cases hr : s.rargs with
      | nil => rw [hr] at h; simp at h
      | cons t r => step (Ob.str t) | { s with rargs := r } by
                      show (match s.rargs with | [] => _ | _ :: _ => _ : CM S _) s = _; rw [hr]; rfl
                    rfl
    · rw [if_neg h1, if_neg (by simp; omega)]
      step (Ob.strs (s.rargs.take n)) | s
      step (Ob.strs (s.rargs.take n)) | s
      step () | { s with rargs := s.rargs.drop n }
      rfl
/-- `process` in this outside -/
theorem process_run (i : Nat) (o : T) (v : Val) (s : CS S) :
    do_ (lev2 E) "_.process(_, _, _, _)" [.opt i, .str o, ofVal v, .vals, .self] s = match E.act i o v s.vals with | .ok x => (.ok (), { s with vals := x }) | .error e => (.error e, s) := by
  have hv : toVal (ofVal v) = v := by cases v <;> rfl
  show ((do let x ← lift_ (E.act i o (toVal (ofVal v)) s.vals); put_ { s with vals := x }; return Ob.int 1 : CM S Ob) >>= fun _ => pure ()) s = _
  rw [hv]; cases E.act i o v s.vals <;> rfl
/-- What `takes_value` says -/
theorem takes_run (i : Nat) (s : CS S) : asks (lev2 E) "_.takes_value()" [.opt i] s = (.ok (E.nargs i).isSome, s) := by
  show ((takesValue (prim E) (.opt i)) >>= (prim E).truth) s = _
  unfold takesValue lacks
  have : (prim E).attr "type" (.opt i) = pure (match E.nargs i with | some _ => .str (cs "string") | none => .none) := rfl
  rw [this]; cases E.nargs i <;> rfl

/-! ### `_process_long_opt` -/

theorem has_eq (x : T) (s : CS S) : (lev2 E).test "_ in _" [(lev2 E).s "=", .str x] s = (.ok (halves x).isSome, s) := by
  show ((Except.ok (x.contains 61), s) : Except Ob Bool × CS S) = _
  congr 2; cases h : halves x with
  | none => have := halves_none.1 h; simpa using this
  | some p => obtain ⟨a, b⟩ := p; have := (halves_some.1 h).1; simp [this]
/-- What `longT` does after the name is cut off -/
def longRest (E : Env S) (name : T) (r : List T) (had : Bool) (s : S) : Except Ob (List T × S) :=
  match matchT E name with
  | .error e => .error e
  | .ok w => match look E.long w with
    | none => .error (.exc "KeyError" [.str w])
    | some i => match E.nargs i with
      | some n => match takeT w n r with
        | .error e => .error e
        | .ok (v, r) => (E.act i w v s).map (r, ·)
      | none => if had = true then quit (w ++ cs " option does not take a value") else (E.act i w .none s).map (r, ·)
theorem longT_eq (x : T) (r : List T) (s : S) : longT E x r s = match halves x with | some (a, b) => longRest E a (b :: r) true s | none => longRest E x r false s := by
  unfold longT longRest; cases halves x <;> rfl
theorem seen_map {α : Type} {a : Except Ob (List T × S)} {l : List T} {m : CM S α} {s : CS S} (h : (∃ e s', a = .error e ∧ m s = (.error e, s')) ∨ ∃ r v x s', a = .ok (r, v) ∧ m s = (.ok x, s') ∧ s'.rargs = r ∧ s'.largs = l ∧ s'.vals = v) :
    seen (m s) = a.map fun p => (p.1, l, p.2) := by
  rcases h with ⟨e, s', h1, h2⟩ | ⟨r, v, x, s', h1, h2, h3, h4, h5⟩
  · rw [h1, h2]; rfl
  · rw [h1, h2]; unfold seen Except.map; dsimp only; rw [h3, h4, h5]
/-- The outcome of `m` is that of `a`, and the left-over arguments stay `l`. -/
def Does {α : Type} (m : CM S α) (s : CS S) (a : Except Ob (List T × S)) : Prop :=
  match a with
  | .error e => ∃ s', m s = (.error e, s')
  | .ok (r, v) => ∃ x s', m s = (.ok x, s') ∧ s'.rargs = r ∧ s'.largs = s.largs ∧ s'.vals = v
theorem Does.step {α β : Type} {m : CM S β} {f : β → CM S α} {s s' : CS S} {b : β} {a : Except Ob (List T × S)} (h : m s = (.ok b, s')) (hl : s'.largs = s.largs) (k : Does (f b) s' a) : Does (m >>= f) s a := by
  unfold Does at *; cases a with
  | error e => obtain ⟨s2, k⟩ := k; exact ⟨s2, (bindOk h).trans k⟩
  | ok p => obtain ⟨x, s2, k, k'⟩ := k; exact ⟨x, s2, (bindOk h).trans k, k'.1, k'.2.1.trans hl, k'.2.2⟩
theorem Does.stop {α β : Type} {m : CM S β} {f : β → CM S α} {s s' : CS S} {e : Ob} (h : m s = (.error e, s')) : Does (m >>= f) s (.error e) := ⟨s', bindErr h⟩
theorem process_does (i : Nat) (o : T) (v : Val) (s : CS S) : Does (do_ (lev2 E) "_.process(_, _, _, _)" [.opt i, .str o, ofVal v, .vals, .self]) s ((E.act i o v s.vals).map (s.rargs, ·)) := by
  unfold Does; rw [process_run]; cases E.act i o v s.vals with
  | error e => exact ⟨s, rfl⟩
  | ok x => exact ⟨(), _, rfl, rfl, rfl, rfl⟩
/-- The body after the name is cut off -/
def longBody (E : Env S) (opt : Ob) (explicit : Bool) : CM S Unit := do
  let W := lev2 E
  let opt ← W.call "_._match_long_opt(_)" [.self, opt]
  let option ← W.call "_[_]" [← W.attr "_long_opt" .self, opt]
  giveValue W .self option opt .vals (← longValue W .self .rargs opt option explicit)
theorem longBody_does (x : T) (had : Bool) (s : CS S) : Does (longBody E (.str x) had) s (longRest E x s.rargs had s.vals) := by
  obtain ⟨s1, h1, e1, e2, e3⟩ := matchLong_run (E := E) x s
  unfold longBody longRest; cases hm : matchT E x with
  | error e => rw [hm] at h1; exact .stop h1
  | ok w =>
    rw [hm] at h1; rw [← e1, ← e3]; dsimp only
    refine .step h1 e2 (.step (b := .long) (s' := s1) rfl rfl ?_)
    cases hl : look E.long w with
    | none =>
      refine .stop (s' := s1) ?_
      show (match look E.long w with | some i => pure (.opt i) | none => raise (.exc "KeyError" [.str w]) : CM S Ob) s1 = _; rw [hl]; rfl
    | some i =>
      refine .step (b := .opt i) (s' := s1) ?_ rfl ?_
      · show (match look E.long w with | some i => pure (.opt i) | none => raise (.exc "KeyError" [.str w]) : CM S Ob) s1 = _; rw [hl]; rfl
      dsimp only; cases hn : E.nargs i with
      | some n =>
        have hv := values_run w i n hn s1
        have ha : longValue (lev2 E) .self .rargs (.str w) (.opt i) had s1 = values_ (lev2 E) .self .rargs (.str w) (.opt i) s1 := by
          unfold longValue; rw [bindOk (takes_run i s1), hn]; rfl
        dsimp only; cases ht : takeT w n s1.rargs with
        | error e => rw [ht] at hv; exact .stop (ha.trans hv)
        | ok p => obtain ⟨v, r⟩ := p; rw [ht] at hv; exact .step (ha.trans hv) rfl (process_does i w v { s1 with rargs := r })
      | none =>
        dsimp only; cases had with
        | false =>
          refine .step (b := some (ofVal .none)) (s' := s1) ?_ rfl (process_does (E := E) i w .none s1)
          unfold longValue; rw [bindOk (takes_run i s1), hn]; rfl
        | true =>
          refine .stop (s' := s1) ?_
          unfold longValue; rw [bindOk (takes_run i s1), hn]; rfl
/-- `_process_long_opt` computes `longT`. -/
theorem long_does (x : T) (r : List T) (s : CS S) (hr : s.rargs = x :: r) : Does (processLong (lev2 E) (.self, .rargs, .vals)) s (longT E x r s.vals) := by
  rw [longT_eq]; unfold processLong; dsimp only
  refine .step (b := .str x) (s' := { s with rargs := r }) ?_ rfl ?_
  · show (match s.rargs with | [] => _ | _ :: _ => _ : CM S _) s = _; rw [hr]; rfl
  cases hh : halves x with
  | none =>
    refine .step (b := (.str x, false)) (s' := { s with rargs := r }) ?_ rfl (longBody_does x false _)
    rw [bindOk (has_eq x _), hh]; rfl
  | some p =>
    obtain ⟨a, b⟩ := p
    refine .step (b := (.str a, true)) (s' := { s with rargs := b :: r }) ?_ rfl (longBody_does a true _)
    rw [bindOk (has_eq x _), hh]
    show ((do
      let (opt, next) ← (lev2 E).pair (← (lev2 E).call "_.split(_, _)" [.str x, .str (cs "="), .int 1])
      do_ (lev2 E) "_.insert(_, _)" [.rargs, .int 0, next]
      return (opt, true) : CM S (Ob × Bool)) { s with rargs := r }) = _
    step (Ob.strs [a, b]) | { s with rargs := r } by
      show ((Except.ok (Ob.strs (match halves x with | some (a, b) => [a, b] | none => [x])), _) : Except Ob Ob × CS S) = _; rw [hh]
    rfl

/-! ### `_process_short_opts` -/

/-- One character: the three outcomes. `l` is what stands after it in the argument. -/
theorem char_run (y : T) (k : Nat) (c : Nat) (l : T) (b : Int × Option Ob) (s : CS S) (h : s.its k = [c] :: l.map ([·])) (hb : 0 ≤ b.1) (hd : (45 :: y).drop b.1.toNat = c :: l) :
    let s1 : CS S := { s with its := fun j => if j = k then l.map ([·]) else s.its j }
    let run := processChar (lev2 E) .self .rargs .vals (.str (45 :: y)) (.it k) b s
    match look E.short [45, c] with
    | none => run = (.error (.exc "BadOptionError" [.str [45, c]]), s1)
    | some i => match E.nargs i with
      | none => run = match E.act i [45, c] .none s.vals with | .ok x => (.ok (.inl (b.1 + 1, some .none)), { s1 with vals := x }) | .error e => (.error e, s1)
      | some n => match takeT [45, c] n (if l = [] then s.rargs else l :: s.rargs) with
        | .error e => ∃ s', run = (.error e, s')
        | .ok (v, r) => run = match E.act i [45, c] v s.vals with
          | .ok x => (.ok (if l = [] then .inl (b.1 + 1, some (ofVal v)) else .inr ()), { s1 with rargs := r, vals := x })
          | .error e => (.error e, { s1 with rargs := r }) := by
  intro s1 run
  have hn : (lev2 E).next (.it k) s = (.ok (some (.str [c])), s1) := by
    show (match s.its k with | [] => _ | _ :: _ => _ : CM S _) s = _; rw [h]; rfl
  have hg : (lev2 E).call "_.get(_)" [.short, .str [45, c]] s1 = (.ok (match look E.short [45, c] with | some i => .opt i | none => .none), s1) := rfl
  have hrun : run = (do
      let option ← (lev2 E).call "_.get(_)" [.short, .str [45, c]]
      if (← (lev2 E).truth option) = false then raise (.exc "BadOptionError" [.str [45, c]]) else
      let (stop, v) ← (do
        if (← asks (lev2 E) "_.takes_value()" [option]) = true then
          let more := decide (b.1 + 1 < (← (lev2 E).num "len(_)" [.str (45 :: y)]))
          if more = true then do_ (lev2 E) "_.insert(_, _)" [.rargs, .int 0, ← (lev2 E).call "_[_:]" [.str (45 :: y), .int (b.1 + 1)]]
          let v ← values_ (lev2 E) .self .rargs (.str [45, c]) option
          return (more, v.or b.2)
        else return (false, some .none))
      giveValue (lev2 E) .self option (.str [45, c]) .vals v
      if stop = true then return .inr () else return .inl (b.1 + 1, v) : CM S ((Int × Option Ob) ⊕ Unit)) s1 := by
    show processChar _ _ _ _ _ _ _ _ = _; unfold processChar; rw [bindOk hn]; rfl
  rw [hrun, bindOk hg]
  cases hl : look E.short [45, c] with
  | none => rfl
  | some i =>
    dsimp only; rw [bindOk (show (lev2 E).truth (.opt i) s1 = (.ok true, s1) from rfl)]
    rw [if_neg (by decide)]
    cases ha : E.nargs i with
    | none =>
      dsimp only
      rw [bindOk (a := (false, some Ob.none)) (s' := s1) (by rw [bindOk (takes_run i s1), ha]; rfl)]
      dsimp only
      have hp := process_run (E := E) i [45, c] .none s1
      show (do_ (lev2 E) "_.process(_, _, _, _)" [.opt i, .str [45, c], ofVal .none, .vals, .self] >>= _) s1 = _
      cases hx : E.act i [45, c] .none s.vals with
      | ok x => rw [show s1.vals = s.vals from rfl, hx] at hp; rw [bindOk hp]; rfl
      | error e => rw [show s1.vals = s.vals from rfl, hx] at hp; rw [bindErr hp]
    | some n =>
      dsimp only
      have hlen : (45 :: y).length = b.1.toNat + 1 + l.length := by
        have := congrArg List.length hd; simp only [List.length_drop, List.length_cons] at this ⊢; omega
      have hdrop : (45 :: y).drop (b.1 + 1).toNat = l := by
        have : (b.1 + 1).toNat = b.1.toNat + 1 := by omega
        rw [this, ← List.drop_drop, hd]; rfl
      let s2 : CS S := { s1 with rargs := if l = [] then s.rargs else l :: s.rargs }
      have hv := values_run [45, c] i n ha s2
      have key : ∀ r : Except Ob (Option Ob) × CS S, values_ (lev2 E) .self .rargs (.str [45, c]) (.opt i) s2 = r → (do
          if (← asks (lev2 E) "_.takes_value()" [.opt i]) = true then
            let more := decide (b.1 + 1 < (← (lev2 E).num "len(_)" [.str (45 :: y)]))
            if more = true then do_ (lev2 E) "_.insert(_, _)" [.rargs, .int 0, ← (lev2 E).call "_[_:]" [.str (45 :: y), .int (b.1 + 1)]]
            let v ← values_ (lev2 E) .self .rargs (.str [45, c]) (.opt i)
            return (more, v.or b.2)
          else return (false, some .none) : CM S (Bool × Option Ob)) s1 = match r with | (.ok v, s) => (.ok (decide (l ≠ []), v.or b.2), s) | (.error e, s) => (.error e, s) := by
        intro r hr
        rw [bindOk (takes_run i s1), ha, if_pos Option.isSome_some]
        rw [bindOk (show (lev2 E).num "len(_)" [.str (45 :: y)] s1 = (.ok ((45 :: y).length : Int), s1) from rfl)]
        by_cases h0 : l = []
        · subst h0
          have hm : decide (b.1 + 1 < ((45 :: y).length : Int)) = false := by rw [hlen]; simp; omega
          dsimp only; rw [hm, if_neg (by decide)]
          have : s2 = s1 := rfl
          rw [this] at hr
          show ((values_ (lev2 E) .self .rargs (.str [45, c]) (.opt i)) >>= fun v => pure (false, v.or b.2)) s1 = _
          rw [bind_run, hr]; rcases r with ⟨_ | _, _⟩ <;> rfl
        · have hm : decide (b.1 + 1 < ((45 :: y).length : Int)) = true := by
            have : 0 < l.length := List.length_pos_iff.2 h0
            rw [hlen]; simp; omega
          have hs : s2 = { s1 with rargs := l :: s.rargs } := by show ({ s1 with rargs := if l = [] then _ else _ } : CS S) = _; rw [if_neg h0]
          dsimp only; rw [hm, if_pos rfl]
          show ((do do_ (lev2 E) "_.insert(_, _)" [.rargs, .int 0, .str ((45 :: y).drop (b.1 + 1).toNat)]) >>= fun _ => (values_ (lev2 E) .self .rargs (.str [45, c]) (.opt i)) >>= fun v => pure (true, v.or b.2)) s1 = _
          rw [hdrop, bindOk (show do_ (lev2 E) "_.insert(_, _)" [.rargs, .int 0, .str l] s1 = (.ok (), { s1 with rargs := l :: s.rargs }) from rfl), ← hs, bind_run, hr]
          rcases r with ⟨_ | _, _⟩ <;> simp [h0] <;> rfl
      have key := key _ hv
      cases ht : takeT [45, c] n (if l = [] then s.rargs else l :: s.rargs) with
      | error e => rw [show s2.rargs = _ from rfl, ht] at key; exact ⟨_, bindErr key⟩
      | ok p =>
        obtain ⟨v, r⟩ := p; rw [show s2.rargs = _ from rfl, ht] at key; dsimp only at key ⊢; rw [bindOk key]; dsimp only
        have hp := process_run (E := E) i [45, c] v { s2 with rargs := r }
        show (do_ (lev2 E) "_.process(_, _, _, _)" [.opt i, .str [45, c], ofVal v, .vals, .self] >>= _) { s2 with rargs := r } = _
        cases hx : E.act i [45, c] v s.vals with
        | ok x =>
          rw [show ({ s2 with rargs := r } : CS S).vals = s.vals from rfl, hx] at hp; rw [bindOk hp]
          by_cases h0 : l = []
          · simp [h0]; rfl
          · simp [h0]; rfl
        | error e => rw [show ({ s2 with rargs := r } : CS S).vals = s.vals from rfl, hx] at hp; rw [bindErr hp]
/-- What the loop does with the characters `l`, which stand at the end of the argument -/
theorem chars_does (y : T) (k : Nat) : ∀ (l : T) (n : Nat) (b : Int × Option Ob) (s : CS S), s.its k = l.map ([·]) → l.length < n → 0 ≤ b.1 → (45 :: y).drop b.1.toNat = l →
    Does (whileX (lev2 E) (processChar (lev2 E) .self .rargs .vals (.str (45 :: y)) (.it k)) n b) s (shortT E l s.rargs s.vals) := by
  intro l; induction l with
  | nil =>
    intro n b s h hn _ _; obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    unfold whileX shortT; refine .step (b := .inr ()) (s' := s) ?_ rfl ⟨(), s, rfl, rfl, rfl, rfl⟩
    unfold processChar
    step (none : Option Ob) | s by
      show (match s.its k with | [] => _ | _ :: _ => _ : CM S _) s = _; rw [h]; rfl
    rfl
  | cons c l ih =>
    intro n b s h hn hb hd; obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hdrop : (45 :: y).drop (b.1 + 1).toNat = l := by
      have : (b.1 + 1).toNat = b.1.toNat + 1 := by omega
      rw [this, ← List.drop_drop, hd]; rfl
    have hc := char_run (E := E) y k c l b s h hb hd
    unfold whileX shortT
    cases hl : look E.short [45, c] with
    | none => rw [hl] at hc; exact .stop hc
    | some i =>
      rw [hl] at hc; dsimp only at hc ⊢
      cases ha : E.nargs i with
      | none =>
        rw [ha] at hc; dsimp only at hc ⊢
        cases hx : E.act i [45, c] .none s.vals with
        | error e => rw [hx] at hc; exact .stop hc
        | ok x => rw [hx] at hc; exact .step hc rfl (ih n _ _ (by show (if k = k then _ else _) = _; rw [if_pos rfl]) (by simp at hn; omega) (by show 0 ≤ b.1 + 1; omega) hdrop)
      | some m =>
        rw [ha] at hc; dsimp only at hc ⊢
        cases ht : takeT [45, c] m (if l = [] then s.rargs else l :: s.rargs) with
        | error e => rw [ht] at hc; obtain ⟨s', hc⟩ := hc; exact .stop hc
        | ok p =>
          obtain ⟨v, r⟩ := p; rw [ht] at hc; dsimp only at hc ⊢
          cases hx : E.act i [45, c] v s.vals with
          | error e => rw [hx] at hc; exact .stop hc
          | ok x =>
            rw [hx] at hc; dsimp only at hc
            by_cases h0 : l = []
            · subst h0; rw [if_pos rfl] at hc
              exact .step hc rfl (ih n _ _ (by show (if k = k then _ else _) = _; rw [if_pos rfl]) (by simp at hn; omega) (by show 0 ≤ b.1 + 1; omega) hdrop)
            · rw [if_neg h0] at hc; exact .step hc rfl ⟨(), _, rfl, rfl, rfl, rfl⟩
/-- `_process_short_opts` computes `shortT`. -/
theorem short_does (y : T) (r : List T) (n : Nat) (hn : y.length < n) (s : CS S) (hr : s.rargs = (45 :: y) :: r) : Does (processShort (lev2 E) n (.self, .rargs, .vals)) s (shortT E y r s.vals) := by
  unfold processShort; dsimp only
  let s1 : CS S := { s with rargs := r }
  refine .step (b := .str (45 :: y)) (s' := s1) ?_ rfl ?_
  · show (match s.rargs with | [] => _ | _ :: _ => _ : CM S _) s = _; rw [hr]; rfl
  refine .step (b := .str y) (s' := s1) rfl rfl ?_
  let s2 : CS S := { s1 with its := fun k => if k = s1.top then y.map ([·]) else s1.its k, top := s1.top + 1 }
  refine .step (b := .it s1.top) (s' := s2) rfl rfl ?_
  exact chars_does y s1.top y n (1, none) s2 (by show (if s1.top = s1.top then _ else _) = _; rw [if_pos rfl]) hn (by decide) rfl

/-! ### `_process_args` -/

theorem Does.err {α β : Type} {m : CM S β} {f : β → CM S α} {s : CS S} {e : Ob} (h : Does m s (.error e)) : Does (m >>= f) s (.error e) := by obtain ⟨s', h⟩ := h; exact ⟨s', bindErr h⟩
/-- The outcome with the left-over arguments -/
def Ends {α : Type} (m : CM S α) (s : CS S) (a : Except Ob (List T × List T × S)) : Prop :=
  match a with
  | .error e => ∃ s', m s = (.error e, s')
  | .ok (r, l, v) => ∃ x s', m s = (.ok x, s') ∧ s'.rargs = r ∧ s'.largs = l ∧ s'.vals = v
theorem Ends.step {α β : Type} {m : CM S β} {f : β → CM S α} {s s' : CS S} {b : β} {a : Except Ob (List T × List T × S)} (h : m s = (.ok b, s')) (k : Ends (f b) s' a) : Ends (m >>= f) s a := by
  unfold Ends at *; cases a with
  | error e => obtain ⟨s2, k⟩ := k; exact ⟨s2, (bindOk h).trans k⟩
  | ok p => obtain ⟨x, s2, k, k'⟩ := k; exact ⟨x, s2, (bindOk h).trans k, k'⟩
theorem Ends.stop {α β : Type} {m : CM S β} {f : β → CM S α} {s s' : CS S} {e : Ob} (h : m s = (.error e, s')) : Ends (m >>= f) s (.error e) := ⟨s', bindErr h⟩
def andThen {α : Type} (c : α) : Except Ob Ob × CS S → Except Ob α × CS S | (.ok _, s) => (.ok c, s) | (.error e, s) => (.error e, s)
/-- A call whose value is not used, and then `c` -/
theorem do_run {α : Type} {W : World (CS S) Ob} {n : String} {a : List Ob} {c : α} {s : CS S} {r : Except Ob Ob × CS S} (h : W.call n a s = r) :
    (do_ W n a >>= fun _ => pure c) s = andThen c r := by
  subst h; unfold do_; rw [bind_run, bind_run]; generalize W.call n a s = r; rcases r with ⟨_ | _, _⟩ <;> rfl
theorem args_ends (n : Nat) : ∀ s : CS S, Ends (processArgs (lev3 E) n (.self, .largs, .rargs, .vals)) s (parseT E n s.rargs s.largs s.vals) := by
  unfold processArgs; dsimp only
  induction n with
  | zero => intro s; exact ⟨s, rfl⟩
  | succ n ih =>
    intro s; unfold whileX
    cases hr : s.rargs with
    | nil =>
      refine .step (b := .inr ()) (s' := s) ?_ ⟨(), s, rfl, hr, rfl, rfl⟩
      unfold processArg
      step false | s by
        show ((Except.ok (!s.rargs.isEmpty), s) : Except Ob Bool × CS S) = _; rw [hr]; rfl
      rfl
    | cons x r =>
      have h0 : (lev3 E).truth .rargs s = (.ok true, s) := by show ((Except.ok (!s.rargs.isEmpty), s) : Except Ob Bool × CS S) = _; rw [hr]; rfl
      have h1 : (lev3 E).call "_[_]" [.rargs, (lev3 E).int 0] s = (.ok (.str x), s) := by show (match s.rargs with | [] => _ | _ :: _ => _ : CM S _) s = _; rw [hr]; rfl
      have h2 : ∀ (a : T) (b : String) (s : CS S), (lev3 E).test "_ == _" [.str a, (lev3 E).s b] s = (.ok (a == cs b), s) := fun _ _ _ => rfl
      have hdel : (lev3 E).call "del _[_]" [.rargs, (lev3 E).int 0] s = (.ok .none, { s with rargs := r }) := by show ((Except.ok Ob.none, { s with rargs := s.rargs.tail }) : Except Ob Ob × CS S) = _; rw [hr]; rfl
      unfold parseT
      by_cases c1 : x = dd
      · rw [if_pos c1]
        refine .step (b := .inr ()) (s' := { s with rargs := r }) ?_ ⟨(), { s with rargs := r }, rfl, rfl, rfl, rfl⟩
        unfold processArg; rw [bindOk h0, if_neg (by decide), bindOk h1, bindOk (h2 _ _ _), if_pos (by rw [c1]; rfl)]
        exact do_run hdel
      · rw [if_neg c1]
        have t1 : (x == cs "--") = false := beq_eq_false_iff_ne.2 c1
        by_cases c2 : x.take 2 = dd
        · rw [if_pos c2]
          have hp : ∀ a, (lev3 E).call "_._process_long_opt(_, _)" [.self, .rargs, .vals] s = a → processArg (lev3 E) .self .largs .rargs .vals s = andThen (.inl ()) a := by
            intro a h; unfold processArg; rw [bindOk h0, if_neg (by decide), bindOk h1, bindOk (h2 _ _ _), t1, if_neg (by decide)]
            rw [bindOk (show (lev3 E).call "_[_:_]" [.str x, (lev3 E).int 0, (lev3 E).int 2] s = (.ok (.str (x.take 2)), s) from rfl), bindOk (h2 _ _ _), if_pos (by rw [c2]; rfl)]
            exact do_run h
          have hd := long_does (E := E) x r s hr
          have hc : ∀ a s', processLong (lev2 E) (.self, .rargs, .vals) s = (a, s') → (lev3 E).call "_._process_long_opt(_, _)" [.self, .rargs, .vals] s = (a.map fun _ => .none, s') := by
            intro a s' h; show (processLong (lev2 E) (.self, .rargs, .vals) >>= fun _ => pure Ob.none) s = _; rw [bind_run, h]; cases a <;> rfl
          cases hl : longT E x r s.vals with
          | error e => rw [hl] at hd; obtain ⟨s', h⟩ := hd; exact .stop (hp _ (hc _ _ h))
          | ok p => obtain ⟨r', v⟩ := p; rw [hl] at hd; obtain ⟨_, s', h, e1, e2, e3⟩ := hd
                    refine .step (hp _ (hc _ _ h)) ?_; have := ih s'; rw [e1, e2, e3] at this; exact this
        · rw [if_neg c2]
          have t2 : (x.take 2 == cs "--") = false := beq_eq_false_iff_ne.2 c2
          have hshort : isShort (lev3 E) (.str x) s = (.ok (decide (x.take 1 = [45] ∧ 1 < x.length)), s) := by
            unfold isShort
            rw [bindOk (show (lev3 E).call "_[:_]" [.str x, (lev3 E).int 1] s = (.ok (.str (x.take 1)), s) from rfl), bindOk (h2 _ _ _)]
            by_cases h : x.take 1 = [45]
            · rw [if_pos (by rw [h]; decide), bindOk (show (lev3 E).num "len(_)" [.str x] s = (.ok (x.length : Int), s) from rfl)]; simp [h, pure_run]; omega
            · rw [if_neg (by rw [beq_iff_eq]; exact h)]; simp [h, pure_run]
          by_cases c3 : x.take 1 = [45] ∧ 1 < x.length
          · rw [if_pos c3]
            have hp : ∀ a, (lev3 E).call "_._process_short_opts(_, _)" [.self, .rargs, .vals] s = a → processArg (lev3 E) .self .largs .rargs .vals s = andThen (.inl ()) a := by
              intro a h; unfold processArg; rw [bindOk h0, if_neg (by decide), bindOk h1, bindOk (h2 _ _ _), t1, if_neg (by decide)]
              rw [bindOk (show (lev3 E).call "_[_:_]" [.str x, (lev3 E).int 0, (lev3 E).int 2] s = (.ok (.str (x.take 2)), s) from rfl), bindOk (h2 _ _ _), t2, if_neg (by decide), bindOk hshort, if_pos (decide_eq_true c3)]
              exact do_run h
            obtain ⟨y, rfl⟩ : ∃ y, x = 45 :: y := by
              cases x with
              | nil => simp at c3
              | cons a y => simp at c3; exact ⟨y, by rw [c3.1]⟩
            have hd := short_does (E := E) y r ((45 :: y).length.succ) (by simp; omega) s hr
            have hc : ∀ a s', processShort (lev2 E) (45 :: y).length.succ (.self, .rargs, .vals) s = (a, s') → (lev3 E).call "_._process_short_opts(_, _)" [.self, .rargs, .vals] s = (a.map fun _ => .none, s') := by
              intro a s' h
              show (processShort (lev2 E) (s.rargs.headD []).length.succ (.self, .rargs, .vals) >>= fun _ => pure Ob.none) s = _
              rw [hr]; show (processShort (lev2 E) (45 :: y).length.succ (.self, .rargs, .vals) >>= fun _ => pure Ob.none) s = _
              rw [bind_run, h]; cases a <;> rfl
            rw [List.tail_cons]
            cases hl : shortT E y r s.vals with
            | error e => rw [hl] at hd; obtain ⟨s', h⟩ := hd; exact .stop (hp _ (hc _ _ h))
            | ok p => obtain ⟨r', v⟩ := p; rw [hl] at hd; obtain ⟨_, s', h, e1, e2, e3⟩ := hd
                      refine .step (hp _ (hc _ _ h)) ?_; have := ih s'; rw [e1, e2, e3] at this; exact this
          · rw [if_neg c3]
            have hp : processArg (lev3 E) .self .largs .rargs .vals s = if E.inter = true then (.ok (.inl ()), { s with rargs := r, largs := s.largs ++ [x] }) else (.ok (.inr ()), s) := by
              unfold processArg; rw [bindOk h0, if_neg (by decide), bindOk h1, bindOk (h2 _ _ _), t1, if_neg (by decide)]
              rw [bindOk (show (lev3 E).call "_[_:_]" [.str x, (lev3 E).int 0, (lev3 E).int 2] s = (.ok (.str (x.take 2)), s) from rfl), bindOk (h2 _ _ _), t2, if_neg (by decide), bindOk hshort, if_neg (by simpa using c3)]
              rw [bindOk (show (lev3 E).attr "allow_interspersed_args" .self s = (.ok (.bool E.inter), s) from rfl), bindOk (show (lev3 E).truth (.bool E.inter) s = (.ok E.inter, s) from rfl)]
              cases E.inter with
              | true => rw [if_pos rfl, if_pos rfl]
                        show ((Except.ok (Sum.inl ()), { s with rargs := s.rargs.tail, largs := s.largs ++ [x] }) : Except Ob (Unit ⊕ Unit) × CS S) = _; rw [hr]; rfl
              | false => rfl
            by_cases c4 : E.inter = true
            · rw [if_pos c4]; rw [if_pos c4] at hp; exact .step hp (ih _)
            · rw [if_neg c4]; rw [if_neg c4] at hp; exact .step hp ⟨(), s, rfl, hr, rfl, rfl⟩
end
end PyLean.TextLibs.Op
