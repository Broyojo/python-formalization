import PyLean.CoreLibs.ConfigMod.ErrRows
import PyLean.CoreLibs.ConfigMod.KeyLaws

/-! The rows of the exceptions, of `_Line` and `_CommentSpec`, and of the expressions. -/

namespace PyLean.CoreLibs.ConfigMod

open PyLean PyLean.CoreLibs.Cli
set_option linter.unusedSectionVars false

/-! ### The exceptions with a text that is given -/

section
variable {U : Type}
/-- The exceptions whose text is an argument: message, args, and the attributes; nothing else is set. -/
structure GivenAre (mk : Cls → Obj U → Err U) (mkI : Cls → Obj U → Obj U → Obj U → Err U) (mkW : Obj U → Err U) : Prop where
  base : ∀ c m, (mk c m).cls = c ∧ (mk c m).message = m ∧ (mk c m).args = [m] ∧ (mk c m).attrs = [] ∧ (mk c m).errors = []
  interp : ∀ c o s m, (mkI c o s m).cls = c ∧ (mkI c o s m).message = m ∧ (mkI c o s m).args = [o, s, m] ∧ (mkI c o s m).attrs = [("option", o), ("section", s)] ∧ (mkI c o s m).errors = []
  write : ∀ m, (mkW m).cls = .invalidWrite ∧ (mkW m).message = m ∧ (mkW m).args = [m] ∧ (mkW m).attrs = [] ∧ (mkW m).errors = []
theorem err_ext {a b : Err U} (h1 : a.cls = b.cls) (h2 : a.message = b.message) (h3 : a.args = b.args) (h4 : a.attrs = b.attrs) (h5 : a.errors = b.errors) : a = b := by
  cases a; cases b; cases h1; cases h2; cases h3; cases h4; cases h5; rfl
end
def GivenRow : Prop := ∀ (U : Type) (mk : Cls → Obj U → Err U) (mkI : Cls → Obj U → Obj U → Obj U → Err U) (mkW : Obj U → Err U),
  GivenAre mk mkI mkW ↔ mk = errInit ∧ mkI = interpolationError ∧ mkW = invalidWriteError
theorem givenRow_proven : GivenRow := by
  intro U mk mkI mkW
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · funext c m; obtain ⟨a, b, c', d, e⟩ := h.base c m; exact err_ext a b c' d e
    · funext c o s m; obtain ⟨a, b, c', d, e⟩ := h.interp c o s m; exact err_ext a b c' d e
    · funext m; obtain ⟨a, b, c', d, e⟩ := h.write m; exact err_ext a b c' d e
  · rintro ⟨rfl, rfl, rfl⟩
    exact ⟨fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩⟩

def ErrorsRow : Prop := ∀ (ω U F I : Type) [DecidableEq U] (W : World ω U F I) (s : St ω U) (R : Out (Exc U) (St ω U) (Err U)), ErrorsAre W s R
theorem errorsRow_proven : ErrorsRow := fun _ _ _ _ _ W s R => errorsAre W s R

/-- Wrong: `message` also for the args of an interpolation error; `args` empty; the option and the section exchanged; the class of InvalidWriteError lost. -/
theorem given_not (U : Type) : ¬ GivenAre (U := U) errInit (fun c o s m => { interpolationError c o s m with args := [m] }) invalidWriteError ∧
    ¬ GivenAre (U := U) (fun c m => { errInit c m with args := [] }) interpolationError invalidWriteError ∧
    ¬ GivenAre (U := U) errInit (fun c o s m => interpolationError c s o m) invalidWriteError ∧
    ¬ GivenAre (U := U) errInit interpolationError (fun m => errInit .error m) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := (h.interp .syntax .none .none .none).2.2.1; simp at this
  · have := (h.base .error .none).2.2.1; simp at this
  · have := (h.interp .syntax .none (.bool true) .none).2.2.1; simp [interpolationError, Err.withArgs] at this
  · have := (h.write .none).1; simp [errInit] at this
def GivenBoth : Prop := GivenRow ∧ ∀ U : Type, ¬ GivenAre (U := U) errInit (fun c o s m => { interpolationError c o s m with args := [m] }) invalidWriteError ∧
    ¬ GivenAre (U := U) (fun c m => { errInit c m with args := [] }) interpolationError invalidWriteError ∧
    ¬ GivenAre (U := U) errInit (fun c o s m => interpolationError c s o m) invalidWriteError ∧
    ¬ GivenAre (U := U) errInit interpolationError (fun m => errInit .error m)
theorem givenBoth_proven : GivenBoth := ⟨givenRow_proven, given_not⟩

/-! ### ParsingError -/

section
variable {ω U F I J : Type} [DecidableEq U] (W : World ω U F I)
/-- The outcome `r` of making the text of one pair: `\n\t[line NN]: LINE`, the number first. -/
def TextOf (n l : Obj U) (s : St ω U) (r : Out (Exc U) (St ω U) PStr) : Prop := LineTextIs W n l s r fun t s => r = (.ok t, s)
theorem textOf (n l : Obj U) (s : St ω U) (r : Out (Exc U) (St ω U) PStr) : TextOf W n l s r ↔ r = lineText W n l s := by
  unfold TextOf; rw [lineText_iff, then_last]
/-- `append`: the pair is in `errors` even if its text cannot be made; then the message is as before. -/
def AppendIs (n l : Obj U) (e : Err U) (m : PStr) (s : St ω U) (R : Out (Exc U) (Err U × St ω U) Unit) : Prop :=
  ∃ r, TextOf W n l s r ∧ match r with
    | (.error x, s) => R = (.error x, ({ e with errors := e.errors ++ [(n, l)] }, s))
    | (.ok t, s) => R = (.ok (), ({ e with errors := e.errors ++ [(n, l)], message := .str (m ++ t) }, s))
theorem append_iff (n l : Obj U) (e : Err U) (m : PStr) (h : e.message = .str m) (s : St ω U) (R : Out (Exc U) (Err U × St ω U) Unit) :
    AppendIs W n l e m s R ↔ R = appendErr W n l (e, s) := by
  unfold AppendIs appendErr; simp only [textOf, exists_eq_left]
  rcases lineText W n l s with ⟨_ | _, _⟩ <;> simp [h]
/-- The exception before `append`. -/
def freshParsing (source : Obj U) (r : PStr) : Err U :=
  { cls := .parsing, message := .str (cs "Source contains parsing errors: " ++ r), args := [source], attrs := [("source", source)], errors := [] }
def ParsingIs (source : Obj U) (args : Option (Obj U × Obj U)) (s : St ω U) (R : Out (Exc U) (St ω U) (Err U)) : Prop :=
  Then (reprM W source s) R fun r s => match args with
    | none => R = (.ok (freshParsing source r), s)
    | some (n, l) => ∃ q, AppendIs W n l (freshParsing source r) (cs "Source contains parsing errors: " ++ r) s q ∧ match q with
      | (.error x, (_, s)) => R = (.error x, s)
      | (.ok _, (e, s)) => R = (.ok e, s)
theorem parsing_iff (source : Obj U) (args : Option (Obj U × Obj U)) (s : St ω U) (R : Out (Exc U) (St ω U) (Err U)) :
    ParsingIs W source args s R ↔ R = parsingError W source args s := by
  rw [← then_last]; unfold ParsingIs parsingError; simp only [then_bind]
  refine then_congr fun r s => ?_
  cases args with
  | none => rw [then_pure]; rfl
  | some p =>
    obtain ⟨n, l⟩ := p
    rw [then_last]
    simp only [append_iff W n l (freshParsing source r) _ rfl, exists_eq_left]
    show _ ↔ R = (match appendErr W n l (freshParsing source r, s) with | (.error x, (_, s)) => (.error x, s) | (.ok _, (e, s)) => (.ok e, s))
    rcases appendErr W n l (freshParsing source r, s) with ⟨_ | _, _, _⟩ <;> rfl
/-- The pairs of one exception are added one by one; `msgs` are the texts so far. -/
def AddPairs : List (Obj U × Obj U) → List PStr → Err U → St ω U → Out (Exc U) (Err U × St ω U) (List PStr) → Prop
  | [], msgs, e, s, R => R = (.ok msgs, (e, s))
  | (n, l) :: ps, msgs, e, s, R => ∃ r, TextOf W n l s r ∧ match r with
    | (.error x, s) => R = (.error x, ({ e with errors := e.errors ++ [(n, l)] }, s))
    | (.ok t, s) => AddPairs ps (msgs ++ [t]) { e with errors := e.errors ++ [(n, l)] } s R
theorem addPairs_iff : ∀ (ps : List (Obj U × Obj U)) (msgs : List PStr) (e : Err U) (s : St ω U) (R : Out (Exc U) (Err U × St ω U) (List PStr)),
    AddPairs W ps msgs e s R ↔ R = combineOne W ps msgs (e, s)
  | [], _, _, _, _ => Iff.rfl
  | (n, l) :: ps, msgs, e, s, R => by
    unfold AddPairs combineOne; simp only [textOf, exists_eq_left]
    rcases lineText W n l s with ⟨_ | t, s'⟩
    · exact Iff.rfl
    · exact addPairs_iff ps _ _ s' R
/-- The exceptions of the iterator, one by one. -/
def AddAll (next : J → M ω U (Option (Err U × J))) : Nat → J → List PStr → Err U → St ω U → Out (Exc U) (Err U × St ω U) (List PStr) → Prop
  | 0, _, _, e, s, R => R = (.error (.py .modelFuel), (e, s))
  | n + 1, it, msgs, e, s, R => match next it s with
    | (.error x, s) => R = (.error x, (e, s))
    | (.ok none, s) => R = (.ok msgs, (e, s))
    | (.ok (some (o, it)), s) => ∃ r, AddPairs W o.errors msgs e s r ∧ match r with
      | (.error x, p) => R = (.error x, p)
      | (.ok msgs, (e, s)) => AddAll next n it msgs e s R
theorem addAll_iff (next : J → M ω U (Option (Err U × J))) : ∀ (n : Nat) (it : J) (msgs : List PStr) (e : Err U) (s : St ω U) (R : Out (Exc U) (Err U × St ω U) (List PStr)),
    AddAll W next n it msgs e s R ↔ R = combineAll W next n it msgs (e, s)
  | 0, _, _, _, _, _ => Iff.rfl
  | n + 1, it, msgs, e, s, R => by
    unfold AddAll combineAll
    dsimp only
    generalize next it s = o
    obtain ⟨x | _ | ⟨o, it⟩, s'⟩ := o
    · exact Iff.rfl
    · exact Iff.rfl
    · simp only [addPairs_iff, exists_eq_left]
      show _ ↔ R = (combineOne W o.errors msgs >>= combineAll W next n it) (e, s')
      refine Iff.trans ?_ ((then_bind ..).symm.trans (then_last ..) |>.trans Iff.rfl)
      generalize combineOne W o.errors msgs (e, s') = q
      obtain ⟨x | m, e', s''⟩ := q
      · exact (then_error _ _ _ _).symm
      · refine Iff.trans ?_ (then_ok _ _ _ _).symm
        exact (addAll_iff next n it m e' s'' R).trans (then_last ..).symm
def CombineIs (next : J → M ω U (Option (Err U × J))) (n : Nat) (it : J) (m : PStr) (e : Err U) (s : St ω U) (R : Out (Exc U) (Err U × St ω U) Unit) : Prop :=
  ∃ r, AddAll W next n it [m] e s r ∧ match r with
    | (.error x, p) => R = (.error x, p)
    | (.ok msgs, (e, s)) => R = (.ok (), ({ e with message := .str msgs.flatten }, s))
theorem combine_iff (next : J → M ω U (Option (Err U × J))) (n : Nat) (it : J) (m : PStr) (e : Err U) (s : St ω U) (R : Out (Exc U) (Err U × St ω U) Unit) :
    CombineIs W next n it m e s R ↔ R = combine W next n it m (e, s) := by
  unfold CombineIs; simp only [addAll_iff, exists_eq_left]
  refine Iff.trans ?_ (then_last ..)
  unfold combine
  refine Iff.trans ?_ (then_bind ..).symm
  generalize combineAll W next n it [m] (e, s) = q
  obtain ⟨x | m, e', s''⟩ := q
  · exact (then_error _ _ _ _).symm
  · refine Iff.trans ?_ (then_ok _ _ _ _).symm
    refine Iff.trans ?_ (then_last ..).symm
    exact Iff.rfl
/-- `_raise_all`: the first exception with the pairs of all is raised; a StopIteration, of whatever call, ends the block without an exception. -/
def RaiseAllIs (next : J → M ω U (Option (Err U × J))) (n : Nat) (it : J) (s : St ω U) (R : Out (Exc U) (St ω U) Unit) : Prop :=
  ∃ r : Out (Exc U) (St ω U) Unit, (match next it s with
    | (.error x, s) => r = (.error x, s)
    | (.ok none, s) => r = (.ok (), s)
    | (.ok (some (e, it)), s) => ∃ q, CombineIs W next n it (msgOf e) e s q ∧ match q with
      | (.error x, (_, s)) => r = (.error x, s)
      | (.ok _, (e, s)) => r = (.error (.cfg e), s)) ∧
  match r with
    | (.error x, s) => R = if isA W "StopIteration" x then (.ok (), s) else (.error x, s)
    | (.ok _, s) => R = (.ok (), s)
theorem raiseAll_iff (next : J → M ω U (Option (Err U × J))) (n : Nat) (it : J) (s : St ω U) (R : Out (Exc U) (St ω U) Unit) :
    RaiseAllIs W next n it s R ↔ R = raiseAll W next n it s := by
  have inner : ∀ r : Out (Exc U) (St ω U) Unit, (match next it s with
    | (.error x, s) => r = (.error x, s)
    | (.ok none, s) => r = (.ok (), s)
    | (.ok (some (e, it)), s) => ∃ q, CombineIs W next n it (msgOf e) e s q ∧ match q with
      | (.error x, (_, s)) => r = (.error x, s)
      | (.ok _, (e, s)) => r = (.error (.cfg e), s)) ↔ r = (do
        match ← next it with
        | none => return ()
        | some (e, it) => raiseCombined W next n it e : M ω U Unit) s := by
    intro r
    refine Iff.trans ?_ (then_last ..)
    refine Iff.trans ?_ (then_bind ..).symm
    generalize next it s = o
    obtain ⟨x | _ | ⟨e, it⟩, s'⟩ := o
    · exact (then_error _ _ _ _).symm
    · refine Iff.trans ?_ (then_ok _ _ _ _).symm
      show r = (.ok (), s') ↔ _
      exact (then_ok () s' r fun a s => r = (.ok a, s)).symm
    · refine Iff.trans ?_ (then_ok _ _ _ _).symm
      refine Iff.trans ?_ (then_last ..).symm
      simp only [combine_iff, exists_eq_left]
      unfold raiseCombined
      generalize combine W next n it (msgOf e) (e, s') = q
      obtain ⟨x | m, e', s''⟩ := q <;> exact Iff.rfl
  unfold RaiseAllIs raiseAll
  simp only [inner, exists_eq_left]
  unfold tryX
  generalize (do
        match ← next it with
        | none => return ()
        | some (e, it) => raiseCombined W next n it e : M ω U Unit) s = r
  rcases r with ⟨x | u, s'⟩
  · by_cases h : isA W "StopIteration" x = true <;> simp [h] <;> exact Iff.rfl
  · exact Iff.rfl

/-! For a list of exceptions whose pairs have a text -/

/-- The text of a pair, if `repr` and the format give it and change nothing. -/
def Shows (txt : Obj U × Obj U → PStr) (s : St ω U) (ps : List (Obj U × Obj U)) : Prop := ∀ p ∈ ps, lineText W p.1 p.2 s = (.ok (txt p), s)
theorem one_shows (txt : Obj U × Obj U → PStr) (s : St ω U) : ∀ (ps : List (Obj U × Obj U)) (msgs : List PStr) (e : Err U), Shows W txt s ps →
    combineOne W ps msgs (e, s) = (.ok (msgs ++ ps.map txt), ({ e with errors := e.errors ++ ps }, s))
  | [], msgs, e, _ => by unfold combineOne; simp only [List.map_nil, List.append_nil]; rfl
  | (n, l) :: ps, msgs, e, h => by
    unfold combineOne
    simp only [h (n, l) (by simp), one_shows txt s ps _ _ fun p m => h p (by simp [m])]
    simp
theorem all_shows (txt : Obj U × Obj U → PStr) (s : St ω U) : ∀ (n : Nat) (es : List (Err U)) (msgs : List PStr) (e : Err U), es.length < n → Shows W txt s (es.flatMap (·.errors)) →
    combineAll W nextErr n es msgs (e, s) = (.ok (msgs ++ (es.flatMap (·.errors)).map txt), ({ e with errors := e.errors ++ es.flatMap (·.errors) }, s))
  | 0, _, _, _, h, _ => by omega
  | n + 1, [], msgs, e, _, _ => by
    unfold combineAll
    show (Except.ok msgs, e, s) = _
    simp
  | n + 1, o :: es, msgs, e, h, g => by
    unfold combineAll
    show (combineOne W o.errors msgs >>= combineAll W nextErr n es) (e, s) = _
    have h1 := one_shows W txt s o.errors msgs e fun p m => g p (by simp [m])
    have h2 := all_shows txt s n es (msgs ++ o.errors.map txt) { e with errors := e.errors ++ o.errors } (by simp at h; omega) fun p m => g p (by
      rw [List.flatMap_cons]; exact List.mem_append_right _ m)
    symm
    rw [← then_last, then_bind, h1, then_ok, h2, then_last]
    simp
theorem raise_list (hs : ∀ e : Err U, e.cls = .parsing ∨ e.cls = .missingHeader ∨ e.cls = .multiline → isA W "StopIteration" (.cfg e) = false)
    (txt : Obj U × Obj U → PStr) (s : St ω U) (e : Err U) (es : List (Err U)) (m : PStr) (hm : e.message = .str m) (hc : e.cls = .parsing ∨ e.cls = .missingHeader ∨ e.cls = .multiline)
    (n : Nat) (hn : es.length < n) (h : Shows W txt s (es.flatMap (·.errors))) :
    raiseAll W nextErr n (e :: es) s = (.error (.cfg { e with errors := e.errors ++ es.flatMap (·.errors), message := .str (m ++ ((es.flatMap (·.errors)).map txt).flatten) }), s) := by
  symm
  rw [← raiseAll_iff]
  refine ⟨(.error (.cfg { e with errors := e.errors ++ es.flatMap (·.errors), message := .str (m ++ ((es.flatMap (·.errors)).map txt).flatten) }), s), ?_, ?_⟩
  · show ∃ q, CombineIs W nextErr n es (msgOf e) e s q ∧ _
    refine ⟨_, (combine_iff ..).2 rfl, ?_⟩
    have : combine W nextErr n es (msgOf e) (e, s) = (.ok (), ({ e with errors := e.errors ++ es.flatMap (·.errors), message := .str (m ++ ((es.flatMap (·.errors)).map txt).flatten) }, s)) := by
      symm
      rw [← combine_iff]
      refine ⟨_, (addAll_iff ..).2 rfl, ?_⟩
      rw [all_shows W txt s n es _ e hn h]
      simp [msgOf, hm]
    rw [this]
  · dsimp only
    rw [show isA W "StopIteration" (.cfg { e with errors := e.errors ++ es.flatMap (·.errors), message := .str (m ++ ((es.flatMap (·.errors)).map txt).flatten) }) = false from hs _ hc]; rfl
end

def ParsingRow : Prop := ∀ (ω U F I J : Type) [DecidableEq U] (W : World ω U F I),
  (∀ source args s R, ParsingIs W source args s R ↔ R = parsingError W source args s) ∧
  (∀ n l e m s R, e.message = .str m → (AppendIs W n l e m s R ↔ R = appendErr W n l (e, s))) ∧
  (∀ (next : J → M ω U (Option (Err U × J))) n it m e s R, CombineIs W next n it m e s R ↔ R = combine W next n it m (e, s)) ∧
  ∀ (next : J → M ω U (Option (Err U × J))) n it s R, RaiseAllIs W next n it s R ↔ R = raiseAll W next n it s
theorem parsingRow_proven : ParsingRow := fun _ _ _ _ _ _ W => ⟨parsing_iff W, fun n l e m s R h => append_iff W n l e m h s R, combine_iff W, raiseAll_iff W⟩
/-- Without an exception nothing is raised; else the first one is, with the pairs of all in their order and the text of each at the end of its message. -/
def RaiseAllLaw : Prop := ∀ (ω U F I : Type) [DecidableEq U] (W : World ω U F I) (s : St ω U) (n : Nat), raiseAll W nextErr n [] s = (.ok (), s) ∧
  ∀ (txt : Obj U × Obj U → PStr) (e : Err U) (es : List (Err U)) (m : PStr), e.message = .str m → e.cls = .parsing ∨ e.cls = .missingHeader ∨ e.cls = .multiline →
    es.length < n → Shows W txt s (es.flatMap (·.errors)) →
    raiseAll W nextErr n (e :: es) s = (.error (.cfg { e with errors := e.errors ++ es.flatMap (·.errors), message := .str (m ++ ((es.flatMap (·.errors)).map txt).flatten) }), s)
theorem raiseAllLaw_proven : RaiseAllLaw := by
  intro ω U F I _ W s n
  refine ⟨?_, fun txt e es m hm hc hn h => raise_list W ?_ txt s e es m hm hc n hn h⟩
  · symm; rw [← raiseAll_iff]; exact ⟨(.ok (), s), rfl, rfl⟩
  · intro e h
    show e.cls.bases.contains "StopIteration" = false
    rcases h with h | h | h <;> rw [h] <;> decide

/-! ### `_Line` and `_CommentSpec` -/

/-- `t` is `s` without the white space at both ends. -/
def Trimmed (s t : PStr) : Prop := ∃ a b, s = a ++ t ++ b ∧ (∀ c ∈ a ++ b, isS c = true) ∧ (∀ c ∈ t.head?, isS c = false) ∧ ∀ c ∈ t.getLast?, isS c = false
theorem head_drop : ∀ s : PStr, ∀ c ∈ (s.dropWhile isS).head?, isS c = false
  | [], c, h => by simp at h
  | a :: s, c, h => by
    by_cases g : isS a = true
    · rw [List.dropWhile_cons_of_pos g] at h; exact head_drop s c h
    · rw [List.dropWhile_cons_of_neg g] at h; simp at h; subst h; simpa using g
theorem trimmed_trim (s : PStr) : Trimmed s (trim s) := by
  obtain ⟨w, h1, h2⟩ := rstrip_split (lstrip s)
  refine ⟨s.takeWhile isS, w, ?_, ?_, ?_, ?_⟩
  · show s = s.takeWhile isS ++ rstrip (lstrip s) ++ w
    rw [List.append_assoc, ← h1]; exact List.takeWhile_append_dropWhile.symm
  · intro c hc
    rcases List.mem_append.1 hc with hc | hc
    · have := List.all_takeWhile (p := isS) (l := s)
      rw [List.all_eq_true] at this; exact this c hc
    · exact h2 c hc
  · intro c hc
    have q := head_drop s
    change ∀ c ∈ (lstrip s).head?, _ at q
    refine q c ?_
    rw [h1]; unfold trim at hc
    cases e : rstrip (lstrip s) with
    | nil => rw [e] at hc; simp at hc
    | cons a t => rw [e] at hc; simpa using hc
  · intro c hc
    unfold trim rstrip at hc
    rw [List.getLast?_reverse] at hc
    exact head_drop _ c hc
theorem dropWhile_white (a t : PStr) (h : ∀ c ∈ a, isS c = true) (g : ∀ c ∈ t.head?, isS c = false) : (a ++ t).dropWhile isS = t := by
  rw [List.dropWhile_append, (dropWhile_nil _ _).2 h]
  cases t with
  | nil => rfl
  | cons c t => have := g c (by simp); simp [this]
theorem trimmed_iff (s t : PStr) : Trimmed s t ↔ t = trim s := by
  constructor
  · rintro ⟨a, b, rfl, h, h1, h2⟩
    unfold trim lstrip rstrip
    by_cases ne : t = []
    · subst ne
      rw [List.append_nil, (dropWhile_nil _ _).2 h]; rfl
    · rw [List.append_assoc, dropWhile_white a (t ++ b) (fun c m => h c (by simp [m])) (by
        cases t with
        | nil => exact absurd rfl ne
        | cons c t => simpa using h1), List.reverse_append, dropWhile_white b.reverse t.reverse (fun c m => h c (by simp at m; simp [m])) (by
        rw [List.head?_reverse]; exact h2), List.reverse_reverse]
  · rintro rfl; exact trimmed_trim s
/-- A line: the str itself; `clean`, the str without the white space at its ends, then without its comment, then without white space at the end;
`has_comments`, whether the comment took something away. -/
def LineIs (full inline : List PStr) (val : PStr) (l : Line) : Prop := ∃ t, Trimmed val t ∧ l.val = val ∧
  l.clean = (if begins full t then [] else rstrip (cutInline inline true t)) ∧ (l.hasComments = true ↔ l.clean ≠ t)
theorem line_iff (full inline : List PStr) (val : PStr) (l : Line) (h : 10 ∉ trim val) :
    LineIs full inline val l ↔ l = wrapLine (commentStrip full inline) val := by
  unfold LineIs wrapLine; simp only [trimmed_iff, exists_eq_left, ← comment_law full inline _ h]
  obtain ⟨v, c, b⟩ := l
  dsimp only
  rw [Line.mk.injEq]
  have : ∀ x y : PStr, (b = true ↔ x ≠ y) ↔ b = decide (y ≠ x) := by
    intro x y; rw [ne_comm]; by_cases h : y = x <;> cases b <;> simp [h]
  rw [this]
  constructor
  · rintro ⟨rfl, h1, h2⟩; exact ⟨rfl, h1, by rw [h2, h1]⟩
  · rintro ⟨rfl, h1, h2⟩; exact ⟨rfl, h1, by rw [h2, h1]⟩
/-- `_CommentSpec(full, inline).wrap(val)` is exactly this line, for every line without a newline inside; and `strip` is the cut. -/
def CommentRow : Prop := ∀ (full inline : List PStr),
  (∀ s, 10 ∉ s → commentStrip full inline s = if begins full s then [] else rstrip (cutInline inline true s)) ∧
  ∀ val l, 10 ∉ trim val → (LineIs full inline val l ↔ l = wrapLine (commentStrip full inline) val)
theorem commentRow_proven : CommentRow := fun full inline => ⟨comment_law full inline, fun val l h => line_iff full inline val l h⟩

/-! ### The expressions -/

/-- What `SECTCRE`, `OPTCRE`, `OPTCRE_NV` and the ones made for other delimiters, the two `_KEYCRE` and `GETTERCRE` match, each said without an expression. -/
def PatternLaw : Prop := (∀ s h, sectMatch s = some h ↔ IsHeader s h) ∧
  (∀ (ds : List PStr) (nv : Bool) (s : PStr), 10 ∉ s → (nv = true → rstrip s = s) →
    (∀ opt vi value, optMatch ds nv s = some (opt, some vi, some value) ↔ IsOption ds s opt vi value) ∧
    ((∃ t, t <:+ s ∧ delimAt ds t = true) → ∃ opt vi value, optMatch ds nv s = some (opt, some vi, some value)) ∧
    ((∀ t, t <:+ s → delimAt ds t = false) → optMatch ds nv s = if nv then some (s, none, none) else none)) ∧
  (∀ s t g, basicKey.matchEnd s = some (g, t) ↔ ∃ name, g = [("1", name)] ∧ name ≠ [] ∧ 41 ∉ name ∧ s = cs "%(" ++ name ++ cs ")s" ++ t) ∧
  (∀ s t g, extendedKey.matchEnd s = some (g, t) ↔ ∃ name, g = [("1", name)] ∧ name ≠ [] ∧ 125 ∉ name ∧ s = cs "${" ++ name ++ cs "}" ++ t) ∧
  ∀ s name, getterMatch s = some name ↔ name ≠ [] ∧ 10 ∉ name ∧ (s = cs "get" ++ name ∨ s = cs "get" ++ name ++ [10])
theorem patternLaw_proven : PatternLaw :=
  ⟨sect_law, opt_law, fun s t g => key_law (cs "%(") [115] 41 s t g, fun s t g => key_law (cs "${") [] 125 s t g, getter_law⟩
end PyLean.CoreLibs.ConfigMod
