import PyLean.CoreLibs.Cli.Argparse

/-!
What `parse_args` gives, for every parser of the class of Argparse.lean and every list of arguments: the loop ends; which values
the namespace can hold; at most one of the mutually exclusive options is used; and the result for arguments that are no options.
-/

namespace PyLean.CoreLibs.Cli.Argparse

open PyLean PyLean.CoreLibs.Cli

section
variable {F : Type}

/-! ### The loop ends -/

theorem loop_total (V : Env F) (P : Parser F) : ∀ (n : Nat) (l : List (Tok F)) (st : St F), l.length < n →
    (loop V P n l st).isSome = true
  | 0, _, _, h => by omega
  | n + 1, l, st, h => by
    unfold loop
    split
    · rename_i hO
      have hl : l ≠ [] := by rintro rfl; simp at hO
      have hpos : 0 < l.length := List.length_pos_iff.2 hl
      dsimp only
      split
      · rfl
      · exact loop_total V P n _ _ (by simp only [List.length_drop]; omega)
      · split
        · rename_i s ts rest hd
          have hr : rest.length < l.length := by
            have := congrArg List.length hd
            simp only [List.length_drop, List.length_cons] at this
            omega
          split
          · rfl
          · exact loop_total V P n _ _ (by simp only [List.length_drop]; omega)
        · rename_i hno
          -- the first argument that is no positional is an option
          exfalso
          have key : ∀ m : List (Tok F), m.any (·.2.isO) = true →
              ∃ s ts rest, m.drop (m.takeWhile fun t => !t.2.isO).length = (s, Cls.O ts) :: rest := by
            intro m
            induction m with
            | nil => simp
            | cons t m ih =>
              intro hm
              rcases t with ⟨s, c⟩
              cases c with
              | O ts => exact ⟨s, ts, m, by simp⟩
              | A => simpa using ih (by simpa using hm)
              | D => simpa using ih (by simpa using hm)
          obtain ⟨s, ts, rest, he⟩ := key l hO
          exact hno s ts rest he
    · rfl

theorem classify_length (V : Env F) (P : Parser F) (l : List PStr) : (classify V P l).length = l.length := by
  induction l with
  | nil => rfl
  | cons s l ih => unfold classify; split <;> simp [ih]

/-- `parse_args` always ends. -/
theorem parse_total (V : Env F) (P : Parser F) (args : List PStr) : (parse? V P args).isSome = true := by
  unfold parse?
  rw [Option.isSome_map]
  exact loop_total V P _ _ _ (by rw [classify_length]; omega)

/-! ### An invariant of the loop -/

/-- The interpretations are actions of the parser. -/
def TupsOk (P : Parser F) (ts : List (Tup F)) : Prop := ∀ t ∈ ts, ∀ a, t.act = some a → a ∈ P.acts ∧ a.opts ≠ []
def ToksOk (P : Parser F) (l : List (Tok F)) : Prop :=
  (∀ t ∈ l, ∀ ts, t.2 = .O ts → TupsOk P ts) ∧ (∀ t ∈ l, t.2.isD = true → t.1 = [45, 45]) ∧ (l.filter (·.2.isD)).length ≤ 1

theorem ToksOk.drop {P : Parser F} {l : List (Tok F)} (h : ToksOk P l) (k : Nat) : ToksOk P (l.drop k) :=
  ⟨fun t ht => h.1 t (List.mem_of_mem_drop ht), fun t ht => h.2.1 t (List.mem_of_mem_drop ht),
    Nat.le_trans (List.Sublist.length_le ((List.drop_sublist k l).filter _)) h.2.2⟩

/-- `args` is as long as the `nargs` of `a` allows. -/
def Fits (a : Act F) (args : List PStr) : Prop :=
  match a.nargs with
  | .one => args.length = 1
  | .opt => args.length ≤ 1
  | .star => True
  | .plus => args ≠ []
  | .zero => args = []

theorem mem_optMap {P : Parser F} {o : PStr} {a : Act F} (h : (o, a) ∈ P.optMap) : a ∈ P.acts ∧ a.opts ≠ [] := by
  simp only [Parser.optMap, List.mem_flatMap, List.mem_map, Prod.mk.injEq] at h
  obtain ⟨b, hb, o', ho, rfl, rfl⟩ := h
  exact ⟨hb, List.ne_nil_of_mem ho⟩

theorem mem_of_lookup' {o : PStr} {a : Act F} : ∀ {l : List (PStr × Act F)}, l.lookup o = some a → (o, a) ∈ l
  | [], h => by simp at h
  | (q, b) :: l, h => by
    rw [List.lookup_cons] at h
    split at h
    · rename_i hq
      simp only [beq_iff_eq] at hq
      simp only [Option.some.injEq] at h
      simp [hq, h]
    · exact List.mem_cons_of_mem _ (mem_of_lookup' h)

theorem byOpt_mem {P : Parser F} {o : PStr} {a : Act F} (h : P.byOpt o = some a) : a ∈ P.acts ∧ a.opts ≠ [] :=
  mem_optMap (mem_of_lookup' h)

theorem optionTuples_ok (P : Parser F) (s : PStr) : TupsOk P (optionTuples P s) := by
  intro t ht a ha
  simp only [optionTuples] at ht
  split at ht <;> simp only [List.mem_filterMap, Prod.exists] at ht <;> obtain ⟨o, b, hm, h⟩ := ht
  · split at h
    · simp only [Option.some.injEq] at h; subst h; simp only [Option.some.injEq] at ha; subst ha; exact mem_optMap hm
    · simp at h
  · split at h
    · simp only [Option.some.injEq] at h; subst h; simp only [Option.some.injEq] at ha; subst ha; exact mem_optMap hm
    · split at h
      · simp only [Option.some.injEq] at h; subst h; simp only [Option.some.injEq] at ha; subst ha; exact mem_optMap hm
      · simp at h

theorem parseOptional_ok (V : Env F) (P : Parser F) (s : PStr) (ts : List (Tup F)) (h : parseOptional V P s = some ts) :
    TupsOk P ts := by
  have one (t : Tup F) (ht : ∀ a, t.act = some a → a ∈ P.acts ∧ a.opts ≠ []) : TupsOk P [t] := by
    intro u hu; simp only [List.mem_singleton] at hu; subst hu; exact ht
  unfold parseOptional at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · split at h
      · rename_i a ha
        simp only [Option.some.injEq] at h; subst h
        exact one _ fun b hb => by simp only [Option.some.injEq] at hb; subst hb; exact byOpt_mem ha
      · split at h
        · simp at h
        · dsimp only at h
          split at h
          · rename_i a _ ha
            simp only [Option.some.injEq] at h; subst h
            exact one _ fun b hb => by simp only [Option.some.injEq] at hb; subst hb; exact byOpt_mem ha
          · split at h
            · rename_i t ts' he
              simp only [Option.some.injEq] at h; subst h
              exact he ▸ optionTuples_ok P _
            · split at h
              · simp at h
              · split at h
                · simp at h
                · simp only [Option.some.injEq] at h; subst h
                  exact one _ fun b hb => by simp at hb

theorem classify_ok (V : Env F) (P : Parser F) : ∀ l : List PStr, ToksOk P (classify V P l)
  | [] => ⟨by simp [classify], by simp [classify], by simp [classify]⟩
  | s :: l => by
    unfold classify
    split
    · rename_i hs
      refine ⟨fun t ht ts hts => ?_, fun t ht hD => ?_, ?_⟩
      · simp only [List.mem_cons, List.mem_map] at ht
        rcases ht with rfl | ⟨x, _, rfl⟩ <;> simp at hts
      · simp only [List.mem_cons, List.mem_map] at ht
        rcases ht with rfl | ⟨x, _, rfl⟩
        · exact hs
        · simp at hD
      · have : (l.map fun s => ((s, .A) : Tok F)).filter (·.2.isD) = [] := by simp
        rw [List.filter_cons, this]; simp
    · obtain ⟨h1, h2, h3⟩ := classify_ok V P l
      have hc : (clsOf (parseOptional V P s)).isD = false := by cases parseOptional V P s <;> rfl
      refine ⟨fun t ht ts hts => ?_, fun t ht hD => ?_, ?_⟩
      · rcases List.mem_cons.1 ht with rfl | ht
        · dsimp only at hts
          cases h : parseOptional V P s with
          | none => rw [h] at hts; simp [clsOf] at hts
          | some ts' =>
            rw [h] at hts
            simp only [clsOf] at hts
            simp only [Cls.O.injEq] at hts; subst hts
            exact parseOptional_ok V P s _ h
        · exact h1 t ht ts hts
      · rcases List.mem_cons.1 ht with rfl | ht
        · dsimp only at hD; rw [hc] at hD; simp at hD
        · exact h2 t ht hD
      · rw [List.filter_cons]; dsimp only; rw [hc]; exact h3

theorem except_bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β} (h : (x >>= f) = .ok b) :
    ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

/-- What `take_action` gets for an option: an option of the parser with arguments that fit it. -/
def PairOk (P : Parser F) (p : Act F × List PStr) : Prop := (p.1 ∈ P.acts ∧ p.1.opts ≠ []) ∧ Fits p.1 p.2

theorem takeWhile_le (p : Tok F → Bool) (l : List (Tok F)) : (l.takeWhile p).length ≤ l.length :=
  (List.takeWhile_sublist p).length_le

theorem matchArgument_fits {a : Act F} {l : List (Tok F)} {n : Nat} (h : matchArgument a l = .ok n) :
    Fits a ((l.take n).map (·.1)) := by
  have hl := takeWhile_le (·.2.isA) l
  unfold matchArgument at h
  unfold Fits
  split <;> rename_i hn <;> rw [hn] at h <;> dsimp only at h
  · split at h
    · simp [argErr] at h
    · simp only [Except.ok.injEq] at h; subst h; simp only [List.length_map, List.length_take]; omega
  · simp only [Except.ok.injEq] at h; subst h; simp only [List.length_map, List.length_take]; omega
  · trivial
  · split at h
    · simp [argErr] at h
    · simp only [Except.ok.injEq] at h; subst h
      intro h0
      have := congrArg List.length h0
      simp only [List.length_map, List.length_take, List.length_nil] at this
      omega
  · simp only [Except.ok.injEq] at h; subst h; simp

theorem chainEnd_ok {P : Parser F} {todo : List (Act F × List PStr)} {a : Act F} {l : List (Tok F)} {c : Chain F}
    (ht : ∀ p ∈ todo, PairOk P p) (ha : a ∈ P.acts ∧ a.opts ≠ []) (h : chainEnd todo a l = .ok c) : ∀ p ∈ c.todo, PairOk P p := by
  obtain ⟨n, hn, hc⟩ := except_bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at hc
  subst hc
  simp only [List.mem_append, List.mem_singleton]
  rintro p (hp | rfl)
  · exact ht p hp
  · exact ⟨ha, matchArgument_fits hn⟩

theorem fits_single {a : Act F} (h : a.nargs ≠ .zero) (x : PStr) : Fits a [x] := by
  unfold Fits; cases hn : a.nargs <;> simp_all

theorem chain_ok (P : Parser F) (l : List (Tok F)) (n : Nat) : ∀ (e : PStr), e.length ≤ n →
    ∀ (todo : List (Act F × List PStr)) (a : Act F) (os : PStr) (sep : Bool) (c : Chain F), (∀ p ∈ todo, PairOk P p) → a ∈ P.acts ∧ a.opts ≠ [] →
      chain P l todo a os sep e = .ok c → ∀ p ∈ c.todo, PairOk P p := by
  have app {todo : List (Act F × List PStr)} {a : Act F} (x : List PStr) (hx : Fits a x) (ht : ∀ p ∈ todo, PairOk P p)
      (ha : a ∈ P.acts ∧ a.opts ≠ []) : ∀ p ∈ todo ++ [(a, x)], PairOk P p := by
    simp only [List.mem_append, List.mem_singleton]
    rintro p (hp | rfl)
    · exact ht p hp
    · exact ⟨ha, hx⟩
  have nil {a : Act F} (h : a.nargs = .zero) : Fits a [] := by unfold Fits; rw [h]
  have base (todo : List (Act F × List PStr)) (a : Act F) (os : PStr) (sep : Bool) (c : Chain F) (ht : ∀ p ∈ todo, PairOk P p)
      (ha : a ∈ P.acts ∧ a.opts ≠ []) (h : chain P l todo a os sep [] = .ok c) : ∀ p ∈ c.todo, PairOk P p := by
    unfold chain at h
    split at h
    · simp [ignored, argErr] at h
    · rename_i hz
      simp only [Except.ok.injEq] at h; subst h; exact app _ (fits_single hz _) ht ha
  induction n with
  | zero =>
    intro e he
    obtain rfl : e = [] := List.length_eq_zero_iff.1 (by omega)
    exact base
  | succ n ih =>
    intro e he todo a os sep c ht ha h
    match e, he, h with
    | [], _, h => exact base todo a os sep c ht ha h
    | x :: e, he, h =>
      unfold chain at h
      split at h
      · rename_i hz
        simp only [Except.ok.injEq] at h; subst h; exact app _ (fits_single hz _) ht ha
      · rename_i hz
        have hz : a.nargs = .zero := Decidable.not_not.1 hz
        split at h
        · simp [ignored, argErr] at h
        · split at h
          · simp [ignored, argErr] at h
          · dsimp only at h
            split at h
            · simp only [Except.ok.injEq] at h; subst h; exact app _ (nil hz) ht ha
            · rename_i b hb
              split at h
              · exact chainEnd_ok (app _ (nil hz) ht ha) (byOpt_mem hb) h
              · rename_i d e'
                simp only [List.length_cons] at he
                split at h
                · exact ih e' (by omega) _ _ _ _ _ (app _ (nil hz) ht ha) (byOpt_mem hb) h
                · exact ih (d :: e') (by simp only [List.length_cons]; omega) _ _ _ _ _ (app _ (nil hz) ht ha) (byOpt_mem hb) h

/-- The arguments of the positional: `(-*A?-*)` holds one `--` at most, which is dropped, so one argument is left. -/
theorem positional_fits {P : Parser F} {a : Act F} {l : List (Tok F)} (hl : ToksOk P l) (hn : a.nargs = .opt ∨ a.nargs = .star) :
    let m := matchPositional a l
    Fits a (if (l.take m).any (·.2.isD) then ((l.take m).map (·.1)).erase [45, 45] else (l.take m).map (·.1)) := by
  intro m
  rcases hn.symm with hn | hn
  · unfold Fits; rw [hn]; trivial
  have tw (p : Tok F → Bool) : ∀ l : List (Tok F), l.take (l.takeWhile p).length = l.takeWhile p := by
    intro l; induction l with
    | nil => rfl
    | cons t l ih => rw [List.takeWhile_cons]; split <;> simp [ih]
  have allD : ∀ l : List (Tok F), ((l.takeWhile (·.2.isD)).filter (·.2.isD)).length = (l.takeWhile (·.2.isD)).length := by
    intro l; induction l with
    | nil => rfl
    | cons t l ih =>
      rw [List.takeWhile_cons]
      split
      · rename_i ht; rw [List.filter_cons, ite_eq_left ht, List.length_cons, List.length_cons, ih]
      · rfl
  have hlen : (l.take m).length ≤ ((l.take m).filter (·.2.isD)).length + 1 := by
    have hm : m = (l.takeWhile (·.2.isD)).length + (min ((l.drop (l.takeWhile (·.2.isD)).length).takeWhile (·.2.isA)).length 1 +
        (((l.drop (l.takeWhile (·.2.isD)).length).drop
          (min ((l.drop (l.takeWhile (·.2.isD)).length).takeWhile (·.2.isA)).length 1)).takeWhile (·.2.isD)).length) := by
      show matchPositional a l = _
      unfold matchPositional; rw [hn]; dsimp only; omega
    rw [hm, List.take_add, List.take_add, tw, tw]
    simp only [List.filter_append, List.length_append, allD, List.length_take]
    omega
  have hD : ((l.take m).filter (·.2.isD)).length ≤ 1 :=
    Nat.le_trans (List.Sublist.length_le ((List.take_sublist m l).filter _)) hl.2.2
  unfold Fits; rw [hn]; dsimp only
  by_cases h : (l.take m).any (·.2.isD) = true
  · rw [ite_eq_left h]
    simp only [List.any_eq_true] at h
    obtain ⟨t, ht, htD⟩ := h
    have hmem : [45, 45] ∈ (l.take m).map (·.1) := by
      rw [← hl.2.1 t (List.mem_of_mem_take ht) htD]; exact List.mem_map_of_mem ht
    have := List.length_erase_of_mem hmem
    rw [this]; simp only [List.length_map]; omega
  · rw [ite_eq_right h]
    have : (l.take m).filter (·.2.isD) = [] := by
      rw [List.filter_eq_nil_iff]; intro t ht htD
      exact h (List.any_eq_true.2 ⟨t, ht, htD⟩)
    rw [this] at hlen
    rw [List.length_map]; exact hlen

/-- `I` holds of the namespace, the options seen, and whether the positional is still to come, after every action, whatever its
arguments. -/
def Kept (V : Env F) (P : Parser F) (I : NS F → List String → Bool → Prop) : Prop :=
  ∀ a ∈ P.acts, ∀ args st st', Fits a args → takeAction V P a args st = .ok st' →
    (a.opts ≠ [] → I st.ns st.seen st.pos → I st'.ns st'.seen st'.pos) ∧
    (a.opts = [] → I st.ns st.seen true → I st'.ns st'.seen false)

theorem fold_kept {V : Env F} {P : Parser F} {I : NS F → List String → Bool → Prop} (hI : Kept V P I) :
    ∀ (todo : List (Act F × List PStr)), (∀ p ∈ todo, PairOk P p) → ∀ st st', I st.ns st.seen st.pos →
      todo.foldlM (fun st p => takeAction V P p.1 p.2 st) st = .ok st' → I st'.ns st'.seen st'.pos
  | [], _, st, st', h, e => by simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at e; subst e; exact h
  | p :: todo, ht, st, st', h, e => by
    rw [List.foldlM_cons] at e
    obtain ⟨st1, h1, h2⟩ := except_bind_ok e
    have hp := ht p (List.mem_cons_self ..)
    exact fold_kept hI todo (fun q hq => ht q (List.mem_cons_of_mem _ hq)) st1 st' ((hI _ hp.1.1 _ _ _ hp.2 h1).1 hp.1.2 h) h2

theorem positional_mem {P : Parser F} {a : Act F} (h : P.positional = some a) : a ∈ P.acts ∧ a.opts = [] :=
  ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

/-- The positional has `nargs` `'?'` or `'*'`. -/
def Parser.PosOk (P : Parser F) : Prop := ∀ a, P.positional = some a → a.nargs = .opt ∨ a.nargs = .star

theorem consumePositionals_kept {V : Env F} {P : Parser F} {I : NS F → List String → Bool → Prop} (hI : Kept V P I) (hP : P.PosOk)
    {l : List (Tok F)} {st st' : St F} {n : Nat} (hl : ToksOk P l) (h : I st.ns st.seen st.pos) (e : consumePositionals V P l st = .ok (n, st')) :
    I st'.ns st'.seen st'.pos := by
  unfold consumePositionals at e
  split at e
  · rename_i a ha
    split at e
    · rename_i hpos
      dsimp only at e
      split at e
      · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at e; obtain ⟨_, rfl⟩ := e; exact h
      · obtain ⟨st1, h1, h2⟩ := except_bind_ok e
        simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h2; obtain ⟨_, rfl⟩ := h2
        rw [hpos] at h
        have := (hI a (positional_mem ha).1 _ _ _ (positional_fits hl (hP a ha)) h1).2 (positional_mem ha).2 h
        exact this
    · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at e; obtain ⟨_, rfl⟩ := e; exact h
  · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at e; obtain ⟨_, rfl⟩ := e; exact h

theorem consumeOptional_kept {V : Env F} {P : Parser F} {I : NS F → List String → Bool → Prop} (hI : Kept V P I)
    {s : PStr} {ts : List (Tup F)} {l : List (Tok F)} {st st' : St F} {n : Nat} (hts : TupsOk P ts) (h : I st.ns st.seen st.pos)
    (e : consumeOptional V P s ts l st = .ok (n, st')) : I st'.ns st'.seen st'.pos := by
  unfold consumeOptional at e
  split at e
  · simp only [Except.ok.injEq, Prod.mk.injEq] at e; obtain ⟨_, rfl⟩ := e; exact h
  · rename_i a os sep ex
    have ha := hts _ (List.mem_singleton.2 rfl) a rfl
    obtain ⟨c, h1, h2⟩ := except_bind_ok e
    dsimp only at h2
    obtain ⟨st1, h3, h4⟩ := except_bind_ok h2
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h4; obtain ⟨_, rfl⟩ := h4
    have hc : ∀ p ∈ c.todo, PairOk P p := by
      cases ex with
      | none => exact chainEnd_ok (by simp) ha h1
      | some x => exact chain_ok P l x.length x (Nat.le_refl _) _ _ _ _ _ (by simp) ha h1
    exact fold_kept hI c.todo hc _ _ (by exact h) h3
  · simp at e

theorem loop_kept {V : Env F} {P : Parser F} {I : NS F → List String → Bool → Prop} (hI : Kept V P I) (hP : P.PosOk) :
    ∀ (n : Nat) (l : List (Tok F)) (st st' : St F), ToksOk P l → I st.ns st.seen st.pos → loop V P n l st = some (.ok st') →
      I st'.ns st'.seen (st'.pos && P.positional.isNone)
  | 0, _, _, _, _, _, e => by simp [loop] at e
  | n + 1, l, st, st', hl, h, e => by
    unfold loop at e
    split at e
    · dsimp only at e
      split at e
      · simp at e
      · rename_i k st1 h1
        refine loop_kept hI hP n _ st1 st' (hl.drop _) ?_ e
        split at h1
        · exact consumePositionals_kept hI hP hl h h1
        · simp at h1
      · rename_i st1 h1
        have h1' : I st1.ns st1.seen st1.pos := by
          split at h1
          · exact consumePositionals_kept hI hP hl h h1
          · simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at h1; exact h1 ▸ h
        split at e
        · rename_i s ts rest hd
          have hm := hl.drop (l.takeWhile fun t => !t.2.isO).length
          rw [hd] at hm
          split at e
          · simp at e
          · rename_i k st2 h2
            have h3 := consumeOptional_kept hI (hm.1 _ (List.mem_cons_self ..) ts rfl) (by exact h1') h2
            exact loop_kept hI hP n _ st2 st' ((hm.drop 1).drop k) h3 e
        · simp at e
    · simp only [Option.some.injEq] at e
      obtain ⟨⟨k, st1⟩, h1, h2⟩ := except_bind_ok e
      simp only [pure, Except.pure, Except.ok.injEq] at h2
      subst h2
      have hk := consumePositionals_kept hI hP hl h h1
      -- with no option left, the positional has been taken
      have hpos : P.positional.isSome = true → st1.pos = false := by
        intro hs
        obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 hs
        unfold consumePositionals at h1
        rw [ha] at h1
        dsimp only at h1
        split at h1
        · split at h1
          · rename_i hno _ hh
            exfalso
            cases l with
            | nil => simp at hh
            | cons t l => exact hno (by have := hh.2; simp only [List.head?_cons, Option.any_some] at this; simp [this])
          · obtain ⟨st2, _, h3⟩ := except_bind_ok h1
            simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h3
            rw [← h3.2]
        · rename_i hf
          simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h1
          rw [← h1.2]; simpa using hf
      dsimp only
      cases hp : P.positional with
      | none => rw [Option.isNone_none, Bool.and_true]; exact hk
      | some a =>
        rw [Option.isNone_some, Bool.and_false]
        rw [hpos (by rw [hp]; rfl)] at hk
        exact hk

/-- What every action keeps holds of the result. -/
theorem parse_kept {V : Env F} {P : Parser F} {I : NS F → List String → Bool → Prop} (hI : Kept V P I) (hP : P.PosOk) (h0 : I P.start.ns [] true)
    {args : List PStr} {ns : NS F} (h : parse V P args = .ok ns) : 
    ∃ seen pos, I ns seen (pos && P.positional.isNone) := by
  have ht := parse_total V P args
  unfold parse at h
  unfold parse? at h ht
  cases hl : loop V P (args.length + 1) (classify V P args) P.start with
  | none => rw [hl] at ht; simp at ht
  | some r =>
    rw [hl] at h
    simp only [Option.map_some, Option.getD_some] at h
    obtain ⟨st, rfl, h2⟩ := except_bind_ok h
    split at h2
    · simp only [pure, Except.pure, Except.ok.injEq] at h2; subst h2
      exact ⟨st.seen, st.pos, loop_kept hI hP _ _ _ _ (classify_ok V P args) h0 hl⟩
    · simp at h2

/-! ### What the namespace holds -/

/-- The values that `a` can leave in the namespace: its default, its constant, or a value made from arguments. -/
def Possible (V : Env F) (a : Act F) (v : AVal F) : Prop :=
  v = a.dflt ∨ (∃ b, a.kind = .const b ∧ v = .bool b) ∨ (a.kind = .store ∧ ∃ args, Fits a args ∧ getValues V a args = .ok v)

/-- No two actions share a `dest`. -/
def Parser.Distinct (P : Parser F) : Prop := ∀ a ∈ P.acts, ∀ b ∈ P.acts, a.dest = b.dest → a = b

/-- There is one positional at most. -/
def Parser.OnePos (P : Parser F) : Prop := ∀ a ∈ P.acts, a.opts = [] → ∀ b ∈ P.acts, b.opts = [] → a = b

/-- The namespace is `val` on the actions that store, each value is possible, an option whose value is not its default was seen,
no two mutually exclusive options were seen, and once the positional is taken its value is made from arguments. -/
def Good (V : Env F) (P : Parser F) (ns : NS F) (seen : List String) (pos : Bool) : Prop :=
  ∃ val : String → AVal F,
    ns = P.acts.filterMap (fun a => if a.kind = .help then none else some (a.dest, val a.dest)) ∧
    (∀ a ∈ P.acts, Possible V a (val a.dest)) ∧
    (∀ a ∈ P.acts, a.opts ≠ [] → val a.dest = a.dflt ∨ a.dest ∈ seen) ∧
    (∀ a ∈ P.acts, ∀ b ∈ P.acts, a.mutex = true → b.mutex = true → a.dest ∈ seen → b.dest ∈ seen → a = b) ∧
    (pos = false → ∀ a ∈ P.acts, a.opts = [] → a.kind = .store → ∃ args, Fits a args ∧ getValues V a args = .ok (val a.dest))

theorem takeAction_pos {V : Env F} {P : Parser F} {a : Act F} {args : List PStr} {st st' : St F}
    (e : takeAction V P a args st = .ok st') : st'.pos = st.pos := by
  unfold takeAction at e
  obtain ⟨v, _, e⟩ := except_bind_ok e
  obtain ⟨st1, h1, e⟩ := except_bind_ok e
  have : st1.pos = st.pos := by
    split at h1
    · split at h1
      · simp [argErr] at h1
      · simp only [Except.ok.injEq] at h1; subst h1; rfl
    · simp only [Except.ok.injEq] at h1; subst h1; rfl
  split at e
  · simp only [pure, Except.pure, Except.ok.injEq] at e; subst e; exact this
  · simp only [pure, Except.pure, Except.ok.injEq] at e; subst e; exact this
  · simp at e

theorem good_step (V : Env F) (P : Parser F) (hd : P.Distinct) (h1p : P.OnePos) {a : Act F} (ha : a ∈ P.acts) {args : List PStr} {st st' : St F}
    (hfit : Fits a args) (e : takeAction V P a args st = .ok st') {p : Bool} (hg : Good V P st.ns st.seen p) :
    Good V P st'.ns st'.seen (if a.opts = [] then false else p) := by
  obtain ⟨val, hns, hp, hs, hm, hq⟩ := hg
  unfold takeAction at e
  obtain ⟨v, hv, e⟩ := except_bind_ok e
  obtain ⟨st1, h1, e⟩ := except_bind_ok e
  have hns1 : st1.ns = st.ns := by
    split at h1
    · split at h1
      · simp [argErr] at h1
      · simp only [Except.ok.injEq] at h1; subst h1; rfl
    · simp only [Except.ok.injEq] at h1; subst h1; rfl
  have hsub : ∀ d ∈ st.seen, d ∈ st1.seen := by
    split at h1
    · split at h1
      · simp [argErr] at h1
      · simp only [Except.ok.injEq] at h1; subst h1; intro d hd; simp [hd]
    · simp only [Except.ok.injEq] at h1; subst h1; exact fun d hd => hd
  have hself : a.opts ≠ [] → a.dest ∈ st1.seen := by
    intro ho
    rw [ite_eq_left (Or.inl ho)] at h1
    split at h1
    · simp [argErr] at h1
    · simp only [Except.ok.injEq] at h1; subst h1; simp
  have hm1 : ∀ x ∈ P.acts, ∀ y ∈ P.acts, x.mutex = true → y.mutex = true → x.dest ∈ st1.seen → y.dest ∈ st1.seen → x = y := by
    split at h1
    · split at h1
      · simp [argErr] at h1
      · rename_i hno
        simp only [Except.ok.injEq] at h1; subst h1
        have other : ∀ y ∈ P.acts, a.mutex = true → y.mutex = true → y.dest ∈ st.seen → a = y := by
          intro y hy ham hym hys
          rw [ite_eq_left ham, List.find?_eq_none] at hno
          have := hno y hy
          simp only [hym, Bool.true_and, Bool.and_eq_true, bne_iff_ne, ne_eq, List.contains_eq_mem, decide_eq_true_eq, not_and] at this
          exact hd a ha y hy (Decidable.byContradiction fun h => this (fun h' => h h'.symm) hys)
        intro x hx y hy hxm hym hxs hys
        simp only [List.mem_cons] at hxs hys
        rcases hxs with hxs | hxs <;> rcases hys with hys | hys
        · exact hd x hx y hy (hxs.trans hys.symm)
        · have := hd x hx a ha hxs; subst this; exact other y hy hxm hym hys
        · have := hd y hy a ha hys; subst this; exact (other x hx hym hxm hxs).symm
        · exact hm x hx y hy hxm hym hxs hys
    · simp only [Except.ok.injEq] at h1; subst h1; exact hm
  -- the new value is `w`
  have store : ∀ w : AVal F, Possible V a w → (a.kind = .store → w = v) →
      Good V P (st1.ns.set a.dest w) st1.seen (if a.opts = [] then false else p) := by
    intro w hw hwv
    refine ⟨fun d => if d = a.dest then w else val d, ?_, ?_, ?_, hm1, ?_⟩
    · rw [hns1, hns, NS.set]
      generalize P.acts = l
      induction l with
      | nil => rfl
      | cons b l ih =>
        simp only [List.filterMap_cons]
        by_cases hb : b.kind = .help
        · simp only [hb, ite_true]; exact ih
        · simp only [hb, ite_false, List.map_cons, ih]
          by_cases hba : b.dest = a.dest <;> simp [hba]
    · intro b hb
      dsimp only
      split
      · rename_i h; rw [hd b hb a ha h]; exact hw
      · exact hp b hb
    · intro b hb ho
      dsimp only
      split
      · rename_i h; exact .inr (h ▸ hself (hd b hb a ha h ▸ ho))
      · exact (hs b hb ho).imp id (hsub _)
    · intro hp0 b hb ho hk
      dsimp only
      split
      · rename_i h
        obtain rfl := hd b hb a ha h
        rw [hwv hk]; exact ⟨args, hfit, hv⟩
      · rename_i h
        refine hq ?_ b hb ho hk
        split at hp0
        · -- `a` and `b` are both positional: the parser has one
          rename_i hao
          exact absurd (congrArg Act.dest (h1p b hb ho a ha hao)) h
        · exact hp0
  split at e
  · rename_i hk
    simp only [pure, Except.pure, Except.ok.injEq] at e; subst e
    exact store v (.inr (.inr ⟨hk, args, hfit, hv⟩)) fun _ => rfl
  · rename_i b hk
    simp only [pure, Except.pure, Except.ok.injEq] at e; subst e
    exact store _ (.inr (.inl ⟨b, hk, rfl⟩)) fun h => by rw [hk] at h; cases h
  · simp at e

theorem good_kept (V : Env F) (P : Parser F) (hd : P.Distinct) (h1p : P.OnePos) : Kept V P (Good V P) := by
  intro a ha args st st' hfit e
  have main : ∀ p : Bool, Good V P st.ns st.seen p → Good V P st'.ns st'.seen (if a.opts = [] then false else p) := by
    intro p hg
    exact good_step V P hd h1p ha hfit e hg
  constructor
  · intro ho hg
    have := main _ hg
    rw [ite_eq_right ho] at this
    have hp : st'.pos = st.pos := takeAction_pos e
    rw [hp]; exact this
  · intro ho hg
    have := main _ hg
    rwa [ite_eq_left ho] at this

/-- The result of `parse_args`, for every list of arguments: a value for every action that stores, in the order of the
`add_argument` calls, each of them possible;
at most one mutually exclusive option with a value that is not its default; the value of the positional is made from arguments. -/
theorem parse_good (V : Env F) (P : Parser F) (hd : P.Distinct) (h1p : P.OnePos) (hP : P.PosOk) {args : List PStr} {ns : NS F} (h : parse V P args = .ok ns) :
    ∃ val : String → AVal F,
      ns = P.acts.filterMap (fun a => if a.kind = .help then none else some (a.dest, val a.dest)) ∧
      (∀ a ∈ P.acts, Possible V a (val a.dest)) ∧
      (∀ a ∈ P.acts, ∀ b ∈ P.acts, a.mutex = true → b.mutex = true → a.opts ≠ [] → b.opts ≠ [] →
        val a.dest ≠ a.dflt → val b.dest ≠ b.dflt → a = b) ∧
      ∀ a ∈ P.acts, a.opts = [] → a.kind = .store → ∃ args, Fits a args ∧ getValues V a args = .ok (val a.dest) := by
  have h0 : Good V P P.start.ns [] true := by
    refine ⟨fun d => ((P.acts.find? (·.dest = d)).map (·.dflt)).getD .none, ?_, ?_, ?_, by simp, by simp⟩
    all_goals
      have hv : ∀ a ∈ P.acts, ((P.acts.find? (·.dest = a.dest)).map (·.dflt)).getD .none = a.dflt := by
        intro a ha
        cases hf : P.acts.find? (·.dest = a.dest) with
        | none => rw [List.find?_eq_none] at hf; exact absurd (hf a ha) (by simp)
        | some b =>
          have hb := List.mem_of_find?_eq_some hf
          have := List.find?_some hf
          simp only [decide_eq_true_eq] at this
          rw [hd b hb a ha this]; rfl
    · show P.acts.filterMap _ = _
      have cong : ∀ l : List (Act F), (∀ a ∈ l, a ∈ P.acts) → l.filterMap (fun a => if a.kind = .help then none else some (a.dest, a.dflt)) =
          l.filterMap (fun a => if a.kind = .help then none else
            some (a.dest, ((P.acts.find? (·.dest = a.dest)).map (·.dflt)).getD .none)) := by
        intro l
        induction l with
        | nil => intro _; rfl
        | cons b l ih =>
          intro hl
          rw [List.filterMap_cons, List.filterMap_cons, ih fun a ha => hl a (List.mem_cons_of_mem _ ha), hv b (hl b (List.mem_cons_self ..))]
      exact cong _ fun _ h => h
    · intro a ha; exact .inl (hv a ha)
    · intro a ha _; exact .inl (hv a ha)
  obtain ⟨seen, pos, val, h1, h2, h3, h4, h5⟩ := parse_kept (good_kept V P hd h1p) hP h0 h
  exact ⟨val, h1, h2, fun a ha b hb ham hbm hao hbo hav hbv =>
    h4 a ha b hb ham hbm ((h3 a ha hao).resolve_left hav) ((h3 b hb hbo).resolve_left hbv), fun a ha ho hk => h5 (by
      have : P.positional.isSome = true := List.find?_isSome.2 ⟨a, ha, by simpa using ho⟩
      cases hp : P.positional with
      | none => rw [hp] at this; simp at this
      | some b => simp) a ha ho hk⟩

/-! ### Arguments that are no options -/

/-- An argument that is no option for any parser: it does not start with a dash, or is the dash alone. -/
def Plain (s : PStr) : Prop := s.head? ≠ some 45 ∨ s = [45]

theorem plain_positional (V : Env F) (P : Parser F) (h1 : P.byOpt [45] = none) {s : PStr} (h : Plain s) :
    parseOptional V P s = none := by
  match s, h with
  | [], _ => rfl
  | c :: l, h =>
    unfold parseOptional
    by_cases hc : c = 45
    · subst hc
      rcases h with h | h
      · simp at h
      · simp only [List.cons.injEq, true_and] at h; subst h; simp [h1]
    · simp [hc]

theorem classify_plain (V : Env F) (P : Parser F) (h1 : P.byOpt [45] = none) : ∀ (l : List PStr), (∀ s ∈ l, Plain s) →
    classify V P l = l.map (·, .A)
  | [], _ => rfl
  | s :: l, h => by
    unfold classify
    have hs := h s (by simp)
    rw [ite_eq_right (by rintro rfl; rcases hs with h | h <;> simp at h), plain_positional V P h1 hs,
      classify_plain V P h1 l fun t ht => h t (by simp [ht])]
    rfl

/-- With plain arguments only, the outcome is that of the positional alone, on as many arguments as it takes. -/
theorem parse_plain (V : Env F) (P : Parser F) (h1 : P.byOpt [45] = none) (a : Act F) (ha : P.positional = some a)
    (hk : a.kind = .store) (args : List PStr) (h : ∀ s ∈ args, Plain s) :
    let n := if a.nargs = .opt then min args.length 1 else args.length
    parse V P args = (do
      let v ← getValues V a (args.take n)
      if args.drop n = [] then .ok (P.start.ns.set a.dest v)
      else .error (.error (cs "unrecognized arguments: " ++ join [32] (args.drop n)))) := by
  have ho := (positional_mem ha).2
  have tw : ∀ l : List PStr, (l.map (fun s => ((s, .A) : Tok F))).takeWhile (fun t => !t.2.isO) = l.map (·, .A) := by
    intro l; induction l with
    | nil => rfl
    | cons s l ih => simp [ih]
  have twA : ∀ l : List PStr, (l.map (fun s => ((s, .A) : Tok F))).takeWhile (fun t => t.2.isA) = l.map (·, .A) := by
    intro l; induction l with
    | nil => rfl
    | cons s l ih => rw [List.map_cons, List.takeWhile_cons, ih]; rfl
  have twD : ∀ l : List PStr, (l.map (fun s => ((s, .A) : Tok F))).takeWhile (fun t => t.2.isD) = [] := by
    intro l; cases l <;> simp
  have hn : matchPositional a (args.map (·, .A)) = if a.nargs = .opt then min args.length 1 else args.length := by
    unfold matchPositional
    cases a.nargs <;> simp [tw, twA, twD, ← List.map_drop]
  have hO : (args.map fun s => ((s, .A) : Tok F)).any (·.2.isO) = false := by simp
  have hD : ∀ m : List PStr, (m.map fun s => ((s, .A) : Tok F)).any (·.2.isD) = false := by
    intro m; simp
  have hhd : (args.map fun s => ((s, .A) : Tok F)).head?.any (·.2.isO) = false := by cases args <;> simp
  intro n
  unfold parse parse?
  rw [classify_plain V P h1 args h]
  simp only [loop, hO, Bool.false_eq_true, ite_false, consumePositionals, ha, hhd, and_false, hD, hn,
    Option.map_some, Option.getD_some, show P.start.pos = true from rfl, ite_true, ← List.map_take, List.map_map, ← List.map_drop]
  have hid : ((fun t : Tok F => t.1) ∘ fun s => ((s, .A) : Tok F)) = id := rfl
  simp only [hid, List.map_id]
  simp only [show (if a.nargs = .opt then min args.length 1 else args.length) = n from rfl]
  have hfind : (if a.mutex = true then P.acts.find? fun c => c.mutex && c.dest != a.dest && P.start.seen.contains c.dest else none)
      = none := by
    split
    · rw [List.find?_eq_none]; intro x _; simp [Parser.start]
    · rfl
  unfold takeAction
  simp only [hfind, hk]
  cases getValues V a (args.take n) with
  | error e => rfl
  | ok v =>
    by_cases hne : a.opts ≠ [] ∨ args.take n ≠ []
    · simp only [bind, Except.bind, hne, ite_true, pure, Except.pure]
      simp only [show P.start.extras = [] from rfl, List.nil_append]
    · simp only [bind, Except.bind, hne, ite_false, pure, Except.pure]
      simp only [show P.start.extras = [] from rfl, List.nil_append]

end
end PyLean.CoreLibs.Cli.Argparse
