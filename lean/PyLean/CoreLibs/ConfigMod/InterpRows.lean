import PyLean.CoreLibs.ConfigMod.ProxyRows

/-! The interpolations. -/

namespace PyLean.CoreLibs.ConfigMod

open PyLean PyLean.CoreLibs.Cli
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

section
variable {ω U F I α β : Type} [DecidableEq U] (W : World ω U F I) (C : Conf U)

/-- The text up to the first `c`, and the rest from it on. -/
theorem cut_law (c : Nat) (s a r : PStr) : cutAt c s = (a, r) ↔ s = a ++ r ∧ c ∉ a ∧ ∀ d ∈ r.head?, d = c := by
  constructor
  · intro h; unfold cutAt at h; cases h
    refine ⟨List.takeWhile_append_dropWhile.symm, ?_, ?_⟩
    · intro m
      have := List.all_takeWhile (p := fun x => x != c) (l := s)
      rw [List.all_eq_true] at this; simpa using this c m
    · intro d hd
      have := List.head?_dropWhile_not (p := fun x => x != c) (l := s)
      cases e : (s.dropWhile fun x => x != c).head? with
      | none => rw [e] at hd; cases hd
      | some x => rw [e] at hd this; cases hd; simpa using this
  · rintro ⟨rfl, h1, h2⟩
    have ht : a.all (fun x => x != c) = true := by
      rw [List.all_eq_true]; intro x hx; simp; rintro rfl; exact h1 hx
    unfold cutAt
    cases r with
    | nil =>
      rw [List.append_nil]
      have e1 := List.takeWhile_append_of_pos (p := fun x => x != c) (l₁ := a) (l₂ := []) (List.all_eq_true.1 ht)
      have e2 := List.dropWhile_append_of_pos (p := fun x => x != c) (l₁ := a) (l₂ := []) (List.all_eq_true.1 ht)
      simp only [List.append_nil, List.takeWhile_nil, List.dropWhile_nil] at e1 e2
      rw [e1, e2]
    | cons d r =>
      obtain rfl := h2 d rfl
      rw [List.takeWhile_append_of_pos (List.all_eq_true.1 ht), List.dropWhile_append_of_pos (List.all_eq_true.1 ht)]; simp
/-- The next piece of a value: its end, a text to the end, or a text before the character `c` and what follows that. -/
inductive Piece where
  | done
  | last (text : PStr)
  | twice (before rest : PStr)
  | open_ (before whole : PStr)
  | wrong (before whole : PStr)
def pieceOf (c o : Nat) (s : PStr) : Piece :=
  if s = [] then .done else match cutAt c s with
    | (a, []) => .last a
    | (a, r) => match r.drop 1 with
      | [] => .wrong a r
      | d :: t => if d = c then .twice a t else if d = o then .open_ a r else .wrong a r
def synExc (opt sec : Obj U) (msg : PStr) : Exc U := .cfg (interpolationError .syntax opt sec (.str msg))
theorem then_syn (opt sec : Obj U) (msg : PStr) (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : α → St ω U → Prop) :
    Then ((syntaxError opt sec msg : M ω U α) s) R k ↔ R = (.error (synExc opt sec msg), s) := then_raise _ _ _ _
/-- The loop of BasicInterpolation: a text without `%` ends it; `%%` is a `%`; after `%(` there must be a name and `)s`; its name goes through `optionxform` and
is looked for in the dicts; a value with a `%` in it is interpolated in its turn. -/
def BasicLoopIs (rec : Obj U → List (Obj U) → M ω U (List (Obj U))) (opt sec rawval : Obj U) (map : List (Dict U)) :
    Nat → PStr → List (Obj U) → St ω U → Out (Exc U) (St ω U) β → (List (Obj U) → St ω U → Prop) → Prop
  | 0, _, _, s, R, _ => R = (.error (.py .modelFuel), s)
  | n + 1, rest, acc, s, R, k => match pieceOf 37 40 rest with
    | .done => k acc s
    | .last a => k (acc ++ [.str a]) s
    | .twice a t => BasicLoopIs rec opt sec rawval map n t (addText acc a ++ [.str [37]]) s R k
    | .wrong _ r => R = (.error (synExc opt sec (cs "'%' must be followed by '%' or '(', found: " ++ UnicodeObj.unicodeRepr r)), s)
    | .open_ a r => match basicKey.matchEnd r with
      | none => R = (.error (synExc opt sec (cs "bad interpolation variable reference " ++ UnicodeObj.unicodeRepr r)), s)
      | some (g, t) => Then (run (W.xform (.str ((g.lookup "1").getD []))) s) R fun var s => match getKey map var with
        | none => Then (missingOptionError W opt sec rawval (.str var) s) R fun e s => R = (.error (.cfg e), s)
        | some v => Then (contains W 37 v s) R fun b s =>
          let k1 : List (Obj U) → St ω U → Prop := fun acc s => BasicLoopIs rec opt sec rawval map n t acc s R k
          if b then Then (rec v (addText acc a) s) R k1 else k1 (addText acc a ++ [v]) s
theorem basicLoop_iff (rec : Obj U → List (Obj U) → M ω U (List (Obj U))) (opt sec rawval : Obj U) (map : List (Dict U)) : ∀ (n : Nat) (rest : PStr) (acc : List (Obj U))
    (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : List (Obj U) → St ω U → Prop), BasicLoopIs W rec opt sec rawval map n rest acc s R k ↔ Then (basicLoop W rec opt sec rawval map n rest acc s) R k
  | 0, _, _, _, _, _ => by unfold BasicLoopIs basicLoop; steps
  | n + 1, rest, acc, s, R, k => by
    unfold BasicLoopIs basicLoop pieceOf
    by_cases h : rest = []
    · simp only [h, ite_true]; steps
    · simp only [h, ite_false]
      rcases hc : cutAt 37 rest with ⟨a, _ | ⟨c, r⟩⟩
      · dsimp only; steps
      · simp only [List.drop_succ_cons, List.drop_zero]
        rcases r with _ | ⟨d, t⟩
        · dsimp only; exact (then_syn ..).symm
        · by_cases h1 : d = 37
          · subst h1; simp only [ite_true]; exact basicLoop_iff rec opt sec rawval map n t _ s R k
          · by_cases h2 : d = 40
            · subst h2; simp only [h1, ite_true, ite_false]
              cases basicKey.matchEnd (c :: 40 :: t) with
              | none => dsimp only; exact (then_syn ..).symm
              | some p =>
                obtain ⟨g, t⟩ := p
                dsimp only; steps
                refine then_congr fun var s => ?_
                cases getKey map var with
                | none => dsimp only; steps
                | some v =>
                  dsimp only; steps
                  exact then_congr fun b s => then_if (fun _ => then_congr fun acc s => basicLoop_iff rec opt sec rawval map n t acc s R k) fun _ => basicLoop_iff rec opt sec rawval map n t _ s R k
            · simp only [h1, h2, ite_false]
              have hw : ∀ (X : Type) (A B : PStr → X) (Z : X), (match d :: t with | 37 :: t => A t | 40 :: u => B u | _ => Z) = Z := by
                intro X A B Z
                split
                · next e => simp only [List.cons.injEq] at e; exact absurd e.1 h1
                · next e => simp only [List.cons.injEq] at e; exact absurd e.1 h2
                · rfl
              refine Iff.trans (then_syn (α := List (Obj U)) _ _ _ s R k).symm ?_
              exact iff_of_eq (congrArg (fun m : M ω U (List (Obj U)) => Then (m s) R k) (hw (M ω U (List (Obj U))) _ _ _).symm)
/-- A value that is no str: a false one gives nothing; a true one has no `find`. -/
def NotStrIs (acc : List (Obj U)) (v : Obj U) (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : List (Obj U) → St ω U → Prop) : Prop :=
  Then (truth W v s) R fun b s => if b then R = (.error (attrExc W v "find"), s) else k acc s
theorem notStr_iff (acc : List (Obj U)) (v : Obj U) (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : List (Obj U) → St ω U → Prop) : NotStrIs W acc v s R k ↔ Then (notStr W acc v s) R k := by
  unfold NotStrIs notStr; steps
/-- `BasicInterpolation._interpolate_some` with `j` levels left: the raw value of the option is asked for at each level, for the messages; without a level left it
is a depth error. -/
def BasicIs (getRaw : Obj U → Obj U → Obj U → M ω U (Obj U)) (opt sec : Obj U) (map : List (Dict U)) (j : Nat) (rest : Obj U) (acc : List (Obj U)) (s : St ω U)
    (R : Out (Exc U) (St ω U) β) (k : List (Obj U) → St ω U → Prop) : Prop :=
  Then (getRaw sec opt rest s) R fun rawval s => match j with
    | 0 => Then (depthError W opt sec rawval s) R fun e s => R = (.error (.cfg e), s)
    | j + 1 => match rest with
      | .str t => BasicLoopIs W (basicSome W getRaw opt sec map j) opt sec rawval map (t.length + 1) t acc s R k
      | v => NotStrIs W acc v s R k
theorem basic_iff (getRaw : Obj U → Obj U → Obj U → M ω U (Obj U)) (opt sec : Obj U) (map : List (Dict U)) (j : Nat) (rest : Obj U) (acc : List (Obj U)) (s : St ω U)
    (R : Out (Exc U) (St ω U) β) (k : List (Obj U) → St ω U → Prop) : BasicIs W getRaw opt sec map j rest acc s R k ↔ Then (basicSome W getRaw opt sec map j rest acc s) R k := by
  unfold BasicIs
  cases j with
  | zero => unfold basicSome; steps
  | succ j =>
    unfold basicSome; rw [then_bind]
    refine then_congr fun rawval s => ?_
    cases rest <;> dsimp only <;> first | exact basicLoop_iff .. | exact notStr_iff ..

/-! ### ExtendedInterpolation -/

/-- What `${path}` stands for: `option` in the dicts, `section:option` by `get` of the parser with `raw`. A KeyError, NoSectionError or NoOptionError, of these or of
`optionxform`, is the missing option error with the path as it was written. -/
def PathIs (getRaw2 : Obj U → Obj U → M ω U (Obj U)) (opt sec rawval : Obj U) (map : List (Dict U)) (path : List PStr) (rest : PStr) (s : St ω U)
    (R : Out (Exc U) (St ω U) β) (k : Obj U × Obj U × Obj U → St ω U → Prop) : Prop :=
  let err : Exc U → St ω U → Prop := fun e s => if isA W "KeyError" e ∨ isA W "NoSectionError" e ∨ isA W "NoOptionError" e then
      Then (missingOptionError W opt sec rawval (.str (List.intercalate [58] path)) s) R fun e s => R = (.error (.cfg e), s)
    else R = (.error e, s)
  match path with
  | [p] => Tries (run (W.xform (.str p)) s) (fun o s => match getKey map o with
      | some v => k (v, sec, .str o) s
      | none => err (.key (.str o)) s) err
  | [p, q] => Tries (run (W.xform (.str q)) s) (fun o s => Tries (getRaw2 (.str p) (.str o) s) (fun v s => k (v, .str p, .str o) s) err) err
  | _ => err (synExc opt sec (cs "More than one ':' found: " ++ UnicodeObj.unicodeRepr rest)) s
local macro "path_err" : tactic => `(tactic| (try unfold synExc) <;> (split <;> first | exact (then_cfg ..).symm | exact Iff.rfl))
theorem path_iff (getRaw2 : Obj U → Obj U → M ω U (Obj U)) (opt sec rawval : Obj U) (map : List (Dict U)) (path : List PStr) (rest : PStr) (s : St ω U)
    (R : Out (Exc U) (St ω U) β) (k : Obj U × Obj U × Obj U → St ω U → Prop) : PathIs W getRaw2 opt sec rawval map path rest s R k ↔ Then (pathValue W getRaw2 opt sec rawval map path rest s) R k := by
  unfold pathValue PathIs
  rw [then_try]
  dsimp only
  rcases path with _ | ⟨p, _ | ⟨q, _ | ⟨x, l⟩⟩⟩
  · dsimp only; unfold syntaxError raise; rw [tries_error]; path_err
  · dsimp only; rw [tries_bind]
    refine tries_iff (fun o s => ?_) fun e s => by path_err
    cases getKey map o with
    | none => dsimp only; unfold keyError raise; rw [tries_error]; path_err
    | some v => dsimp only; rw [tries_pure]
  · dsimp only; rw [tries_bind]
    refine tries_iff (fun o s => ?_) fun e s => by path_err
    rw [tries_bind]
    exact tries_iff (fun v s => (tries_pure ..).symm) fun e s => by path_err
  · dsimp only; unfold syntaxError raise; rw [tries_error]; path_err
def ExtLoopIs (rec : Obj U → Obj U → List (Dict U) → Obj U → List (Obj U) → M ω U (List (Obj U)))
    (getRaw2 : Obj U → Obj U → M ω U (Obj U)) (itemsRaw : Obj U → M ω U (Dict U)) (opt sec rawval : Obj U) (map : List (Dict U)) :
    Nat → PStr → List (Obj U) → St ω U → Out (Exc U) (St ω U) β → (List (Obj U) → St ω U → Prop) → Prop
  | 0, _, _, s, R, _ => R = (.error (.py .modelFuel), s)
  | n + 1, rest, acc, s, R, k => match pieceOf 36 123 rest with
    | .done => k acc s
    | .last a => k (acc ++ [.str a]) s
    | .twice a t => ExtLoopIs rec getRaw2 itemsRaw opt sec rawval map n t (addText acc a ++ [.str [36]]) s R k
    | .wrong _ r => R = (.error (synExc opt sec (cs "'$' must be followed by '$' or '{', found: " ++ UnicodeObj.unicodeRepr r)), s)
    | .open_ a r => match extendedKey.matchEnd r with
      | none => R = (.error (synExc opt sec (cs "bad interpolation variable reference " ++ UnicodeObj.unicodeRepr r)), s)
      | some (g, t) => PathIs W getRaw2 opt sec rawval map (splitColon ((g.lookup "1").getD [])) t s R fun p s =>
        let k1 : List (Obj U) → St ω U → Prop := fun acc s => ExtLoopIs rec getRaw2 itemsRaw opt sec rawval map n t acc s R k
        if p.1 = .none then k1 (addText acc a) s else Then (contains W 36 p.1 s) R fun b s =>
          if b then Then (itemsRaw p.2.1 s) R fun d s => Then (rec p.2.2 p.2.1 [d] p.1 (addText acc a) s) R k1 else k1 (addText acc a ++ [p.1]) s
theorem extLoop_iff (rec : Obj U → Obj U → List (Dict U) → Obj U → List (Obj U) → M ω U (List (Obj U)))
    (getRaw2 : Obj U → Obj U → M ω U (Obj U)) (itemsRaw : Obj U → M ω U (Dict U)) (opt sec rawval : Obj U) (map : List (Dict U)) : ∀ (n : Nat) (rest : PStr) (acc : List (Obj U))
    (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : List (Obj U) → St ω U → Prop),
    ExtLoopIs W rec getRaw2 itemsRaw opt sec rawval map n rest acc s R k ↔ Then (extendedLoop W rec getRaw2 itemsRaw opt sec rawval map n rest acc s) R k
  | 0, _, _, _, _, _ => by unfold ExtLoopIs extendedLoop; steps
  | n + 1, rest, acc, s, R, k => by
    have ih := extLoop_iff rec getRaw2 itemsRaw opt sec rawval map n
    unfold ExtLoopIs extendedLoop pieceOf
    by_cases h : rest = []
    · simp only [h, ite_true]; steps
    · simp only [h, ite_false]
      rcases hc : cutAt 36 rest with ⟨a, _ | ⟨c, r⟩⟩
      · dsimp only; steps
      · simp only [List.drop_succ_cons, List.drop_zero]
        rcases r with _ | ⟨d, t⟩
        · dsimp only; exact (then_syn ..).symm
        · by_cases h1 : d = 36
          · subst h1; simp only [ite_true]; exact ih t _ s R k
          · by_cases h2 : d = 123
            · subst h2; simp only [h1, ite_true, ite_false]
              cases extendedKey.matchEnd (c :: 123 :: t) with
              | none => dsimp only; exact (then_syn ..).symm
              | some p =>
                obtain ⟨g, t⟩ := p
                dsimp only; rw [path_iff, then_bind]
                refine then_congr fun p s => ?_
                obtain ⟨v, sect, o⟩ := p
                dsimp only; steps
                refine then_if (fun _ => ih _ _ s R k) fun _ => then_congr fun b s => then_if (fun _ => then_congr fun d s => then_congr fun acc s => ih _ _ s R k) fun _ => ih _ _ s R k
            · simp only [h1, h2, ite_false]
              have hw : ∀ (X : Type) (A B : PStr → X) (Z : X), (match d :: t with | 36 :: t => A t | 123 :: u => B u | _ => Z) = Z := by
                intro X A B Z
                split
                · next e => simp only [List.cons.injEq] at e; exact absurd e.1 h1
                · next e => simp only [List.cons.injEq] at e; exact absurd e.1 h2
                · rfl
              refine Iff.trans (then_syn (α := List (Obj U)) _ _ _ s R k).symm ?_
              exact iff_of_eq (congrArg (fun m : M ω U (List (Obj U)) => Then (m s) R k) (hw (M ω U (List (Obj U))) _ _ _).symm)
def ExtIs (getRaw : Obj U → Obj U → Obj U → M ω U (Obj U)) (getRaw2 : Obj U → Obj U → M ω U (Obj U)) (itemsRaw : Obj U → M ω U (Dict U)) (j : Nat)
    (opt sec : Obj U) (map : List (Dict U)) (rest : Obj U) (acc : List (Obj U)) (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : List (Obj U) → St ω U → Prop) : Prop :=
  Then (getRaw sec opt rest s) R fun rawval s => match j with
    | 0 => Then (depthError W opt sec rawval s) R fun e s => R = (.error (.cfg e), s)
    | j + 1 => match rest with
      | .str t => ExtLoopIs W (extendedSome W getRaw getRaw2 itemsRaw j) getRaw2 itemsRaw opt sec rawval map (t.length + 1) t acc s R k
      | v => NotStrIs W acc v s R k
theorem ext_iff (getRaw : Obj U → Obj U → Obj U → M ω U (Obj U)) (getRaw2 : Obj U → Obj U → M ω U (Obj U)) (itemsRaw : Obj U → M ω U (Dict U)) (j : Nat)
    (opt sec : Obj U) (map : List (Dict U)) (rest : Obj U) (acc : List (Obj U)) (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : List (Obj U) → St ω U → Prop) :
    ExtIs W getRaw getRaw2 itemsRaw j opt sec map rest acc s R k ↔ Then (extendedSome W getRaw getRaw2 itemsRaw j opt sec map rest acc s) R k := by
  unfold ExtIs
  cases j with
  | zero => unfold extendedSome; steps
  | succ j =>
    unfold extendedSome; rw [then_bind]
    refine then_congr fun rawval s => ?_
    cases rest <;> dsimp only <;> first | exact extLoop_iff .. | exact notStr_iff ..

/-! ### `before_get` and `before_set` -/

/-- `''.join(l)`: a piece that is no str is a TypeError with its place. -/
def JoinsTo (l : List (Obj U)) (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : PStr → St ω U → Prop) : Prop :=
  (∀ ts : List PStr, l = ts.map .str → k ts.flatten s) ∧
  ∀ (ts : List PStr) (o : Obj U) (r : List (Obj U)), l = ts.map .str ++ o :: r → (∀ t, o ≠ .str t) →
    R = (.error (excOf "TypeError" ("sequence item " ++ toString ts.length ++ ": expected str instance, " ++ typeName W o ++ " found")), s)
theorem joins_iff : ∀ (l : List (Obj U)) (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : PStr → St ω U → Prop), JoinsTo W l s R k ↔ Then (joinAll W 0 l s) R k := by
  have key : ∀ (l : List (Obj U)) (i : Nat) (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : PStr → St ω U → Prop), ((∀ ts : List PStr, l = ts.map .str → k ts.flatten s) ∧
      ∀ (ts : List PStr) (o : Obj U) (r : List (Obj U)), l = ts.map .str ++ o :: r → (∀ t, o ≠ .str t) →
        R = (.error (excOf "TypeError" ("sequence item " ++ toString (i + ts.length) ++ ": expected str instance, " ++ typeName W o ++ " found")), s)) ↔ Then (joinAll W i l s) R k := by
    intro l
    induction l with
    | nil =>
      intro i s R k; unfold joinAll; steps
      constructor
      · intro h; exact h.1 [] rfl
      · intro h; refine ⟨fun ts e => ?_, fun ts o r e => by simp at e⟩
        cases ts with
        | nil => exact h
        | cons _ _ => simp at e
    | cons o l ih =>
      intro i s R k
      by_cases ho : ∃ t, o = .str t
      · obtain ⟨t, rfl⟩ := ho
        unfold joinAll; steps
        rw [← ih (i + 1) s R]
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨fun ts e => h1 (t :: ts) (by simp [e]), fun ts o r e ho => ?_⟩
          have := h2 (t :: ts) o r (by simp [e]) ho
          rw [this, show i + (t :: ts).length = i + 1 + ts.length by simp; omega]
        · rintro ⟨h1, h2⟩
          refine ⟨fun ts e => ?_, fun ts o r e ho => ?_⟩
          · cases ts with
            | nil => simp at e
            | cons t' ts => simp only [List.map_cons, List.cons.injEq, Obj.str.injEq] at e; obtain ⟨rfl, e⟩ := e; exact h1 ts e
          · cases ts with
            | nil => simp only [List.map_nil, List.nil_append, List.cons.injEq] at e; exact absurd e.1.symm (ho t)
            | cons t' ts =>
              simp only [List.map_cons, List.cons_append, List.cons.injEq] at e
              rw [h2 ts o r e.2 ho, show i + (t' :: ts).length = i + 1 + ts.length by simp; omega]
      · have : Then (joinAll W i (o :: l) s) R k ↔ R = (.error (excOf "TypeError" ("sequence item " ++ toString i ++ ": expected str instance, " ++ typeName W o ++ " found")), s) := by
          cases o with
          | str t => exact absurd ⟨t, rfl⟩ ho
          | _ => exact then_fail ..
        rw [this]
        constructor
        · rintro ⟨_, h2⟩; simpa using h2 [] o l rfl fun t e => ho ⟨t, e⟩
        · intro h
          refine ⟨fun ts e => ?_, fun ts o' r e ho' => ?_⟩
          · cases ts with
            | nil => simp at e
            | cons t ts => simp only [List.map_cons, List.cons.injEq] at e; exact absurd ⟨t, e.1⟩ ho
          · cases ts with
            | nil => simp only [List.map_nil, List.nil_append, List.cons.injEq] at e; obtain ⟨rfl, rfl⟩ := e; simpa using h
            | cons t ts => simp only [List.map_cons, List.cons_append, List.cons.injEq] at e; exact absurd ⟨t, e.1⟩ ho
  intro l s R k; unfold JoinsTo; simpa using key l 0 s R k
def BasicGetIs (getRaw : Obj U → Obj U → Obj U → M ω U (Obj U)) (sec opt v : Obj U) (map : List (Dict U)) (s : St ω U) (R : Out (Exc U) (St ω U) (Obj U)) : Prop :=
  BasicIs W getRaw opt sec map 10 v [] s R fun l s => JoinsTo W l s R fun t s => R = (.ok (.str t), s)
theorem basicGet_iff (getRaw : Obj U → Obj U → Obj U → M ω U (Obj U)) (sec opt v : Obj U) (map : List (Dict U)) (s : St ω U) (R : Out (Exc U) (St ω U) (Obj U)) :
    BasicGetIs W getRaw sec opt v map s R ↔ R = basicGet W getRaw sec opt v map s := by
  unfold BasicGetIs basicGet; refine Iff.trans ?_ (then_last ..); steps; rw [basic_iff]; simp only [joins_iff]; exact Iff.rfl
def ExtGetIs (getRaw : Obj U → Obj U → Obj U → M ω U (Obj U)) (getRaw2 : Obj U → Obj U → M ω U (Obj U)) (itemsRaw : Obj U → M ω U (Dict U)) (sec opt v : Obj U)
    (map : List (Dict U)) (s : St ω U) (R : Out (Exc U) (St ω U) (Obj U)) : Prop :=
  ExtIs W getRaw getRaw2 itemsRaw 10 opt sec map v [] s R fun l s => JoinsTo W l s R fun t s => R = (.ok (.str t), s)
theorem extGet_iff (getRaw : Obj U → Obj U → Obj U → M ω U (Obj U)) (getRaw2 : Obj U → Obj U → M ω U (Obj U)) (itemsRaw : Obj U → M ω U (Dict U)) (sec opt v : Obj U)
    (map : List (Dict U)) (s : St ω U) (R : Out (Exc U) (St ω U) (Obj U)) : ExtGetIs W getRaw getRaw2 itemsRaw sec opt v map s R ↔ R = extendedGet W getRaw getRaw2 itemsRaw sec opt v map s := by
  unfold ExtGetIs extendedGet; refine Iff.trans ?_ (then_last ..); steps; rw [ext_iff]; simp only [joins_iff]; exact Iff.rfl
end
end PyLean.CoreLibs.ConfigMod
