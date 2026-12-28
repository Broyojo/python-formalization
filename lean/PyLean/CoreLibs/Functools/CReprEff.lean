import PyLean.Core

/-! # `partial_repr` (`Modules/_functoolsmodule.c:704-782`) with code that changes the keywords while they are shown -/

namespace PyLean.CoreLibs.Functools.CReprEff

/-- What is asked outside. `W` is the world, in which are the partial object and its dictionary of keywords; `E` exceptions, `O` objects, `D` dictionaries. -/
structure Env (W E O D : Type) where
  /-- `Py_ReprEnter(self)`: true if the repr of this object runs already in this thread -/
  enter : W → Except E Bool × W
  leave : W → W
  fn : W → O
  args : W → List O
  kw : W → D
  /-- `PyDict_Next(kw, &i, &key, &value)`: the first entry of the table at the place `i` or after it, and the place behind it; the table is that of the moment. -/
  next : D → Nat → W → Option (O × O × Nat)
  str : O → W → Except E String × W
  repr : O → W → Except E String × W
  /-- `PyType_GetModuleName`, which may be any object, and `PyType_GetQualName` of the type -/
  mod : W → Except E O × W
  qual : W → Except E String × W
variable {W E O D : Type}

/-! ## The body -/

/-- `:734-742` -/
def packArgs (V : Env W E O D) : List O → String → W → Except E String × W
  | [], s, w => (.ok s, w)
  | a :: l, s, w => match V.repr a w with | (.error e, w) => (.error e, w) | (.ok t, w) => packArgs V l (s ++ ", " ++ t) w
/-- `:743-760`; none if `n` rounds were not enough: code that adds a keyword in every round makes it go on for ever. -/
def packKw (V : Env W E O D) (d : D) : Nat → Nat → String → W → Option (Except E String × W)
  | 0, _, _, _ => none
  | n + 1, i, s, w => match V.next d i w with
    | none => some (.ok s, w)
    | some (k, v, i) => match V.str k w with
      | (.error e, w) => some (.error e, w)
      | (.ok ks, w) => match V.repr v w with
        | (.error e, w) => some (.error e, w)
        | (.ok vs, w) => packKw V d n i (s ++ ", " ++ ks ++ "=" ++ vs) w
/-- `:762-772` -/
def finish (V : Env W E O D) (fn : O) (s : String) (w : W) : Except E String × W :=
  match V.mod w with
  | (.error e, w) => (.error e, w)
  | (.ok m, w) => match V.qual w with
    | (.error e, w) => (.error e, w)
    | (.ok q, w) => match V.str m w with
      | (.error e, w) => (.error e, w)
      | (.ok ms, w) => match V.repr fn w with
        | (.error e, w) => (.error e, w)
        | (.ok f, w) => (.ok (ms ++ "." ++ q ++ "(" ++ f ++ s ++ ")"), w)
abbrev ReprF (W E O D : Type) := Env W E O D → Nat → W → Option (Except E String × W)
def partialRepr : ReprF W E O D := fun V n w => match V.enter w with
  | (.error e, w) => some (.error e, w)
  | (.ok true, w) => some (.ok "...", w)
  | (.ok false, w) =>
    let fn := V.fn w; let args := V.args w; let kw := V.kw w
    match packArgs V args "" w with
    | (.error e, w) => some (.error e, V.leave w)
    | (.ok s, w) => match packKw V kw n 0 s w with
      | none => none
      | some (.error e, w) => some (.error e, V.leave w)
      | some (.ok s, w) => let r := finish V fn s w; some (r.1, V.leave r.2)

/-! ## What it does -/

/-- The things that are turned into text, one after the other: `str` or `repr` of an object. All give their texts, or the first exception ends it. -/
inductive Texts (V : Env W E O D) : List (Bool × O) → W → Except E (List String) → W → Prop
  | nil {w} : Texts V [] w (.ok []) w
  | raise {b o l w e w1} (h : (if b then V.str o w else V.repr o w) = (.error e, w1)) : Texts V ((b, o) :: l) w (.error e) w1
  | next {b o l w t w1 r w2} (h : (if b then V.str o w else V.repr o w) = (.ok t, w1)) (h1 : Texts V l w1 r w2) : Texts V ((b, o) :: l) w (r.map (t :: ·)) w2
/-- The keywords from the place `i`: the next one is looked up in the dictionary as it is after the texts of the one before. The key comes before the value; the value is the one that was there before the key was asked. -/
inductive Kws (V : Env W E O D) (d : D) : Nat → W → Except E (List (String × String)) → W → Prop
  | done {i w} (h : V.next d i w = none) : Kws V d i w (.ok []) w
  | raise {i w k v j e w1} (h : V.next d i w = some (k, v, j)) (h1 : Texts V [(true, k), (false, v)] w (.error e) w1) : Kws V d i w (.error e) w1
  | next {i w k v j ks vs w1 r w2} (h : V.next d i w = some (k, v, j)) (h1 : Texts V [(true, k), (false, v)] w (.ok [ks, vs]) w1) (h2 : Kws V d j w1 r w2) : Kws V d i w (r.map ((ks, vs) :: ·)) w2
def cat : List String → String | [] => "" | a :: l => a ++ cat l
/-- `module.qualname(function, a, k=v)` -/
def text (m q f : String) (as : List String) (ks : List (String × String)) : String :=
  m ++ "." ++ q ++ "(" ++ f ++ cat (as.map (", " ++ ·)) ++ cat (ks.map fun p => ", " ++ p.1 ++ "=" ++ p.2) ++ ")"
/-- The type at the end: its module and its qualified name, then `str` of the module, then the repr of the function -/
inductive End (V : Env W E O D) (fn : O) (as : List String) (ks : List (String × String)) : W → Except E String → W → Prop
  | noMod {w e w1} (h : V.mod w = (.error e, w1)) : End V fn as ks w (.error e) w1
  | noQual {w m w1 e w2} (h : V.mod w = (.ok m, w1)) (h1 : V.qual w1 = (.error e, w2)) : End V fn as ks w (.error e) w2
  | raise {w m w1 q w2 e w3} (h : V.mod w = (.ok m, w1)) (h1 : V.qual w1 = (.ok q, w2)) (h2 : Texts V [(true, m), (false, fn)] w2 (.error e) w3) : End V fn as ks w (.error e) w3
  | done {w m w1 q w2 ms f w3} (h : V.mod w = (.ok m, w1)) (h1 : V.qual w1 = (.ok q, w2)) (h2 : Texts V [(true, m), (false, fn)] w2 (.ok [ms, f]) w3) : End V fn as ks w (.ok (text ms q f as ks)) w3
/-- **The repr of a partial object**, big step. The function, the tuple and the dictionary are those of the start; the mark of `Py_ReprEnter` is taken away at the end, also after an exception. -/
inductive Repr (V : Env W E O D) (w : W) : Except E String → W → Prop
  | noEnter {e w1} (h : V.enter w = (.error e, w1)) : Repr V w (.error e) w1
  | again {w1} (h : V.enter w = (.ok true, w1)) : Repr V w (.ok "...") w1
  | args {w1 e w2} (h : V.enter w = (.ok false, w1)) (h1 : Texts V ((V.args w1).map (false, ·)) w1 (.error e) w2) : Repr V w (.error e) (V.leave w2)
  | kws {w1 as w2 e w3} (h : V.enter w = (.ok false, w1)) (h1 : Texts V ((V.args w1).map (false, ·)) w1 (.ok as) w2) (h2 : Kws V (V.kw w1) 0 w2 (.error e) w3) : Repr V w (.error e) (V.leave w3)
  | all {w1 as w2 ks w3 r w4} (h : V.enter w = (.ok false, w1)) (h1 : Texts V ((V.args w1).map (false, ·)) w1 (.ok as) w2) (h2 : Kws V (V.kw w1) 0 w2 (.ok ks) w3) (h3 : End V (V.fn w1) as ks w3 r w4) : Repr V w r (V.leave w4)
/-- **The law**: it ends with `r` in the world `w'` exactly if the big step says so. -/
def ReprIs (F : ReprF W E O D) : Prop := ∀ V w r w', (∃ n, F V n w = some (r, w')) ↔ Repr V w r w'

theorem texts_det {V : Env W E O D} {l w r w1 r' w2} (h : Texts V l w r w1) (h' : Texts V l w r' w2) : r = r' ∧ w1 = w2 := by
  induction h generalizing r' w2 with
  | nil => cases h'; exact ⟨rfl, rfl⟩
  | raise h => cases h' with
    | raise h' => rw [h] at h'; cases h'; exact ⟨rfl, rfl⟩
    | next h' _ => rw [h] at h'; cases h'
  | next h _ ih => cases h' with
    | raise h' => rw [h] at h'; cases h'
    | next h' h2 => rw [h] at h'; cases h'; obtain ⟨rfl, rfl⟩ := ih h2; exact ⟨rfl, rfl⟩
theorem kws_det {V : Env W E O D} {d i w r w1 r' w2} (h : Kws V d i w r w1) (h' : Kws V d i w r' w2) : r = r' ∧ w1 = w2 := by
  induction h generalizing r' w2 with
  | done h => cases h' with
    | done _ => exact ⟨rfl, rfl⟩
    | raise h' _ => rw [h] at h'; cases h'
    | next h' _ _ => rw [h] at h'; cases h'
  | raise h h1 => cases h' with
    | done h' => rw [h] at h'; cases h'
    | raise h' h2 => rw [h] at h'; cases h'; obtain ⟨a, rfl⟩ := texts_det h1 h2; cases a; exact ⟨rfl, rfl⟩
    | next h' h2 _ => rw [h] at h'; cases h'; cases (texts_det h1 h2).1
  | next h h1 _ ih => cases h' with
    | done h' => rw [h] at h'; cases h'
    | raise h' h2 => rw [h] at h'; cases h'; cases (texts_det h1 h2).1
    | next h' h2 h3 => rw [h] at h'; cases h'; obtain ⟨a, rfl⟩ := texts_det h1 h2; cases a; obtain ⟨rfl, rfl⟩ := ih h3; exact ⟨rfl, rfl⟩
theorem end_det {V : Env W E O D} {fn as ks w r w1 r' w2} (h : End V fn as ks w r w1) (h' : End V fn as ks w r' w2) : r = r' ∧ w1 = w2 := by
  cases h with
  | noMod h => cases h' <;> simp_all
  | noQual h h1 => cases h' <;> simp_all
  | raise h h1 h2 => cases h' with
    | noMod h' => simp_all
    | noQual h' h3 => simp_all
    | raise h' h3 h4 => rw [h] at h'; cases h'; rw [h1] at h3; cases h3; obtain ⟨a, rfl⟩ := texts_det h2 h4; cases a; exact ⟨rfl, rfl⟩
    | done h' h3 h4 => rw [h] at h'; cases h'; rw [h1] at h3; cases h3; cases (texts_det h2 h4).1
  | done h h1 h2 => cases h' with
    | noMod h' => simp_all
    | noQual h' h3 => simp_all
    | raise h' h3 h4 => rw [h] at h'; cases h'; rw [h1] at h3; cases h3; cases (texts_det h2 h4).1
    | done h' h3 h4 => rw [h] at h'; cases h'; rw [h1] at h3; cases h3; obtain ⟨a, rfl⟩ := texts_det h2 h4; cases a; exact ⟨rfl, rfl⟩
/-- One outcome at most -/
theorem repr_det {V : Env W E O D} {w r w1 r' w2} (h : Repr V w r w1) (h' : Repr V w r' w2) : r = r' ∧ w1 = w2 := by
  cases h with
  | noEnter h => cases h' <;> simp_all
  | again h => cases h' <;> simp_all
  | args h h1 => cases h' with
    | noEnter h' => simp_all
    | again h' => simp_all
    | args h' h2 => rw [h] at h'; cases h'; obtain ⟨a, rfl⟩ := texts_det h1 h2; cases a; exact ⟨rfl, rfl⟩
    | kws h' h2 _ => rw [h] at h'; cases h'; cases (texts_det h1 h2).1
    | all h' h2 _ _ => rw [h] at h'; cases h'; cases (texts_det h1 h2).1
  | kws h h1 k => cases h' with
    | noEnter h' => simp_all
    | again h' => simp_all
    | args h' h2 => rw [h] at h'; cases h'; cases (texts_det h1 h2).1
    | kws h' h2 k' => rw [h] at h'; cases h'; obtain ⟨a, rfl⟩ := texts_det h1 h2; cases a; obtain ⟨a, rfl⟩ := kws_det k k'; cases a; exact ⟨rfl, rfl⟩
    | all h' h2 k' _ => rw [h] at h'; cases h'; obtain ⟨a, rfl⟩ := texts_det h1 h2; cases a; cases (kws_det k k').1
  | all h h1 k e => cases h' with
    | noEnter h' => simp_all
    | again h' => simp_all
    | args h' h2 => rw [h] at h'; cases h'; cases (texts_det h1 h2).1
    | kws h' h2 k' => rw [h] at h'; cases h'; obtain ⟨a, rfl⟩ := texts_det h1 h2; cases a; cases (kws_det k k').1
    | all h' h2 k' e' => rw [h] at h'; cases h'; obtain ⟨a, rfl⟩ := texts_det h1 h2; cases a; obtain ⟨a, rfl⟩ := kws_det k k'; cases a; obtain ⟨rfl, rfl⟩ := end_det e e'; exact ⟨rfl, rfl⟩

def catA (as : List String) : String := cat (as.map (", " ++ ·))
def catK (ks : List (String × String)) : String := cat (ks.map fun p => ", " ++ p.1 ++ "=" ++ p.2)
theorem packArgs_is (V : Env W E O D) : ∀ (l : List O) (s : String) (w : W), ∃ r w1, Texts V (l.map (false, ·)) w r w1 ∧ packArgs V l s w = (r.map (s ++ catA ·), w1)
  | [], s, w => ⟨_, _, .nil, by simp [packArgs, Except.map, catA, cat]⟩
  | a :: l, s, w => by
    unfold packArgs
    rcases h : V.repr a w with ⟨e | t, w1⟩
    · exact ⟨_, _, .raise (by simpa using h), rfl⟩
    · obtain ⟨r, w2, h1, h2⟩ := packArgs_is V l (s ++ ", " ++ t) w1
      refine ⟨_, _, .next (by simpa using h) h1, ?_⟩
      dsimp only; rw [h2]
      cases r <;> simp [Except.map, catA, cat, String.append_assoc]
theorem packKw_sound (V : Env W E O D) (d : D) : ∀ (n i : Nat) (s : String) (w : W) r' w', packKw V d n i s w = some (r', w') → ∃ r, Kws V d i w r w' ∧ r' = r.map (s ++ catK ·) := by
  intro n
  induction n with
  | zero => intro i s w r' w' h; cases h
  | succ n ih =>
    intro i s w r' w' h
    unfold packKw at h
    rcases hn : V.next d i w with _ | ⟨k, v, j⟩ <;> rw [hn] at h <;> dsimp only at h
    · cases h; exact ⟨_, .done hn, by simp [Except.map, catK, cat]⟩
    · rcases hk : V.str k w with ⟨e | ks, w1⟩ <;> rw [hk] at h <;> dsimp only at h
      · cases h; exact ⟨_, .raise hn (.raise (by simpa using hk)), rfl⟩
      · rcases hv : V.repr v w1 with ⟨e | vs, w2⟩ <;> rw [hv] at h <;> dsimp only at h
        · cases h; exact ⟨_, .raise hn (.next (r := .error e) (by simpa using hk) (.raise (by simpa using hv))), rfl⟩
        · obtain ⟨r, h1, h2⟩ := ih _ _ _ _ _ h
          refine ⟨_, .next hn (.next (r := .ok [vs]) (by simpa using hk) (.next (r := .ok []) (by simpa using hv) .nil)) h1, ?_⟩
          rw [h2]; cases r <;> simp [Except.map, catK, cat, String.append_assoc]
theorem two {V : Env W E O D} {k v : O} {w w1 : W} {r} (h : Texts V [(true, k), (false, v)] w r w1) :
    (∃ e, V.str k w = (.error e, w1) ∧ r = .error e) ∨ ∃ ks w2, V.str k w = (.ok ks, w2) ∧ ((∃ e, V.repr v w2 = (.error e, w1) ∧ r = .error e) ∨ ∃ vs, V.repr v w2 = (.ok vs, w1) ∧ r = .ok [ks, vs]) := by
  cases h with
  | raise h => exact .inl ⟨_, by simpa using h, rfl⟩
  | next h h1 => cases h1 with
    | raise h1 => exact .inr ⟨_, _, by simpa using h, .inl ⟨_, by simpa using h1, rfl⟩⟩
    | next h1 h2 => cases h2; exact .inr ⟨_, _, by simpa using h, .inr ⟨_, by simpa using h1, rfl⟩⟩
theorem packKw_complete {V : Env W E O D} {d : D} {i w r w'} (h : Kws V d i w r w') : ∀ s, ∃ n, packKw V d n i s w = some (r.map (s ++ catK ·), w') := by
  induction h with
  | done h => intro s; exact ⟨1, by unfold packKw; rw [h]; simp [Except.map, catK, cat]⟩
  | raise h h1 =>
    intro s
    rcases two h1 with ⟨e, a, b⟩ | ⟨ks, w2, a, ⟨e, b, c⟩ | ⟨vs, b, c⟩⟩
    · cases b; exact ⟨1, by unfold packKw; rw [h]; dsimp only; rw [a]; rfl⟩
    · cases c; exact ⟨1, by unfold packKw; rw [h]; dsimp only; rw [a]; dsimp only; rw [b]; rfl⟩
    · cases c
  | @next i w k v j ks vs w1 r w2 h h1 _ ih =>
    intro s
    rcases two h1 with ⟨e, a, b⟩ | ⟨ks, w2, a, ⟨e, b, c⟩ | ⟨vs, b, c⟩⟩
    · cases b
    · cases c
    · cases c
      obtain ⟨n, hn⟩ := ih (s ++ ", " ++ ks ++ "=" ++ vs)
      refine ⟨n + 1, ?_⟩
      unfold packKw; rw [h]; dsimp only; rw [a]; dsimp only; rw [b]; dsimp only; rw [hn]
      cases r <;> simp [Except.map, catK, cat, String.append_assoc]
theorem finish_is (V : Env W E O D) (fn : O) (as : List String) (ks : List (String × String)) (w : W) :
    End V fn as ks w (finish V fn (catA as ++ catK ks) w).1 (finish V fn (catA as ++ catK ks) w).2 := by
  unfold finish
  rcases h : V.mod w with ⟨e | m, w1⟩
  · exact .noMod h
  · dsimp only
    rcases h1 : V.qual w1 with ⟨e | q, w2⟩
    · exact .noQual h h1
    · dsimp only
      rcases h2 : V.str m w2 with ⟨e | ms, w3⟩
      · exact .raise h h1 (.raise (by simpa using h2))
      · dsimp only
        rcases h3 : V.repr fn w3 with ⟨e | f, w4⟩
        · exact .raise h h1 (.next (r := .error e) (by simpa using h2) (.raise (by simpa using h3)))
        · have := End.done (V := V) (as := as) (ks := ks) h h1 (.next (r := .ok [f]) (by simpa using h2) (.next (r := .ok []) (by simpa using h3) .nil))
          simpa [text, catA, catK, String.append_assoc] using this
theorem repr_is : ReprIs (W := W) (E := E) (O := O) (D := D) partialRepr := by
  have sound : ∀ (V : Env W E O D) n w r w', partialRepr V n w = some (r, w') → Repr V w r w' := by
    intro V n w r w' h
    unfold partialRepr at h
    rcases h0 : V.enter w with ⟨e | b, w1⟩ <;> rw [h0] at h
    · cases h; exact .noEnter h0
    · cases b with
      | true => cases h; exact .again h0
      | false =>
        dsimp only at h
        obtain ⟨as, w2, h1, h2⟩ := packArgs_is V (V.args w1) "" w1
        rw [h2] at h
        cases as with
        | error e => cases h; exact .args h0 h1
        | ok as =>
          simp only [Except.map] at h
          rcases h3 : packKw V (V.kw w1) n 0 ("" ++ catA as) w2 with _ | ⟨r3, w3⟩ <;> rw [h3] at h
          · cases h
          · obtain ⟨ks, h4, rfl⟩ := packKw_sound V _ _ _ _ _ _ _ h3
            cases ks with
            | error e => cases h; exact .kws h0 h1 h4
            | ok ks =>
              simp only [Except.map, String.empty_append] at h
              cases h
              exact .all h0 h1 h4 (finish_is V _ as ks w3)
  intro V w r w'
  refine ⟨fun ⟨n, h⟩ => sound V n w r w' h, fun h => ?_⟩
  have total : ∃ n x, partialRepr V n w = some x := by
    unfold partialRepr
    cases h with
    | noEnter h0 => exact ⟨0, _, by rw [h0]⟩
    | again h0 => exact ⟨0, _, by rw [h0]⟩
    | args h0 h1 =>
      obtain ⟨as, w2, h3, h2⟩ := packArgs_is V (V.args _) "" _
      obtain ⟨rfl, rfl⟩ := texts_det h1 h3
      exact ⟨0, _, by rw [h0]; dsimp only; rw [h2]; rfl⟩
    | kws h0 h1 k =>
      obtain ⟨as, w2, h3, h2⟩ := packArgs_is V (V.args _) "" _
      obtain ⟨rfl, rfl⟩ := texts_det h1 h3
      obtain ⟨n, hn⟩ := packKw_complete k ("" ++ catA _)
      exact ⟨n, _, by rw [h0]; dsimp only; rw [h2]; simp only [Except.map]; rw [hn]; rfl⟩
    | all h0 h1 k e =>
      obtain ⟨as, w2, h3, h2⟩ := packArgs_is V (V.args _) "" _
      obtain ⟨rfl, rfl⟩ := texts_det h1 h3
      obtain ⟨n, hn⟩ := packKw_complete k ("" ++ catA _)
      exact ⟨n, _, by rw [h0]; dsimp only; rw [h2]; simp only [Except.map]; rw [hn]; rfl⟩
  obtain ⟨n, ⟨r2, w2⟩, hn⟩ := total
  obtain ⟨rfl, rfl⟩ := repr_det h (sound V n w r2 w2 hn)
  exact ⟨n, hn⟩

/-- The common case: nothing raises, the texts `S` and `R` do not change anything, and the dictionary has the items `items` -/
def Plain : Prop := ∀ (W E O D : Type) (V : Env W E O D) (w : W) (S R : O → String) (items : List (O × O)) (m : O) (q : String),
  V.enter w = (.ok false, w) → (∀ o, V.str o w = (.ok (S o), w)) → (∀ o, V.repr o w = (.ok (R o), w)) → V.mod w = (.ok m, w) → V.qual w = (.ok q, w) →
  (∀ i, V.next (V.kw w) i w = items[i]?.map fun p => (p.1, p.2, i + 1)) →
  Repr V w (.ok (text (S m) q (R (V.fn w)) ((V.args w).map R) (items.map fun p => (S p.1, R p.2)))) (V.leave w)
theorem plain_proven : Plain := by
  intro W E O D V w S R items m q h0 hs hr hm hq hn
  have ha : ∀ l : List O, Texts V (l.map (false, ·)) w (.ok (l.map R)) w := by
    intro l; induction l with
    | nil => exact .nil
    | cons a l ih => exact .next (by simpa using hr a) ih
  have hk : ∀ (l : List (O × O)) i, items.drop i = l → Kws V (V.kw w) i w (.ok (l.map fun p => (S p.1, R p.2))) w := by
    intro l; induction l with
    | nil => intro i h; exact .done (by rw [hn, List.getElem?_eq_none (by simpa using h)]; rfl)
    | cons p l ih =>
      intro i h
      have h1 : items[i]? = some p := by have := congrArg List.head? h; simpa [List.head?_drop] using this
      have h2 : items.drop (i + 1) = l := by have := congrArg List.tail h; simpa [List.tail_drop] using this
      exact .next (by rw [hn, h1]; rfl) (.next (r := .ok [R p.2]) (by simpa using hs p.1) (.next (r := .ok []) (by simpa using hr p.2) .nil)) (ih _ h2)
  exact .all h0 (ha _) (hk _ 0 (by simp)) (.done hm hq (.next (r := .ok [R (V.fn w)]) (by simpa using hs m) (.next (r := .ok []) (by simpa using hr (V.fn w)) .nil)))

/-! ## Wrong functions -/

/-- A log, the dictionaries and which of them the object has; the mark of `Py_ReprEnter` -/
structure W0 where
  log : List String
  dicts : Nat → List (Option (Nat × Nat))
  kw : Nat
  on : Bool
/-- The key 1 deletes the entry behind it. The argument 5 gives the object another dictionary. 8 raises. The text of `str` is `s1`, that of `repr` `r1`. -/
def V0 : Env W0 String Nat Nat :=
  ⟨fun w => (.ok w.on, { w with on := true }), fun w => { w with on := false }, fun _ => 0, fun _ => [5], (·.kw), fun d i w => match ((w.dicts d).drop i).findIdx? (·.isSome) with | none => none | some j => ((w.dicts d)[i + j]?.join).map fun p => (p.1, p.2, i + j + 1),
   fun o w => (if o = 8 then .error "8" else .ok s!"s{o}", { w with log := w.log ++ [s!"s{o}"], dicts := fun d => if o = 1 then (w.dicts d).set 1 none else w.dicts d }),
   fun o w => (.ok s!"r{o}", { w with log := w.log ++ [s!"r{o}"], kw := if o = 5 then 1 else w.kw }), fun w => (.ok 7, w), fun w => (.ok "q", w)⟩
def w0 (l : List (Option (Nat × Nat))) (on : Bool) : W0 := ⟨[], fun d => if d = 0 then l else [], 0, on⟩
def see (x : Option (Except String String × W0)) : Option (Option String × List String × Bool) := x.map fun p => (match p.1 with | .ok s => some s | .error _ => none, p.2.log, p.2.on)
abbrev F0 := ReprF W0 String Nat Nat
theorem wrong_of {F : F0} (l) (on) (h : (see (F V0 9 (w0 l on))).isSome ∧ (see (partialRepr V0 9 (w0 l on))).isSome ∧ see (F V0 9 (w0 l on)) ≠ see (partialRepr V0 9 (w0 l on))) : ¬ReprIs F := by
  intro hF
  obtain ⟨h1, h2, h3⟩ := h
  rcases a : F V0 9 (w0 l on) with _ | ⟨r, w⟩
  · rw [a] at h1; cases h1
  · rcases b : partialRepr V0 9 (w0 l on) with _ | ⟨r', w'⟩
    · rw [b] at h2; cases h2
    · obtain ⟨rfl, rfl⟩ := repr_det ((hF _ _ _ _).1 ⟨9, a⟩) ((repr_is _ _ _ _).1 ⟨9, b⟩)
      exact h3 (by rw [a, b])
/-- The keywords are those of the start, whatever the code does. -/
def wStale : F0 := fun V n w => partialRepr { V with next := fun d i _ => V.next d i w } n w
/-- The dictionary is that of the moment. -/
def wNewKw : F0 := fun V => partialRepr { V with next := fun _ i w => V.next (V.kw w) i w }
/-- The mark stays. -/
def wMark : F0 := fun V => partialRepr { V with leave := id }
/-- A repr inside the repr of the same object goes on. -/
def wAgain : F0 := fun V => partialRepr { V with enter := fun w => (.ok false, (V.enter w).2) }
/-- The keys are shown with `repr`. -/
def wKey : F0 := fun V => partialRepr { V with str := V.repr }
/-- An exception of a key is passed over. -/
def wPass : F0 := fun V => partialRepr { V with str := fun o w => match V.str o w with | (.error _, w) => (.ok "", w) | r => r }
/-- After an exception the mark stays. -/
def wMarkErr : F0 := fun V n w => match partialRepr V n w with | some (.error e, w) => some (.error e, (V.enter w).2) | r => r
/-- Two entries at most are shown. -/
def wTwo : F0 := fun V => partialRepr { V with next := fun d i w => if i < 2 then V.next d i w else none }
def ReprWrong : Prop := ¬ReprIs wStale ∧ ¬ReprIs wNewKw ∧ ¬ReprIs wMark ∧ ¬ReprIs wAgain ∧ ¬ReprIs wKey ∧ ¬ReprIs wPass ∧ ¬ReprIs wMarkErr ∧ ¬ReprIs wTwo
theorem reprWrong_proven : ReprWrong :=
  ⟨wrong_of [some (1, 2), some (3, 4)] false (by decide +kernel), wrong_of [some (3, 4)] false (by decide +kernel), wrong_of [] false (by decide +kernel), wrong_of [] true (by decide +kernel), wrong_of [some (3, 4)] false (by decide +kernel),
   wrong_of [some (8, 4)] false (by decide +kernel), wrong_of [some (8, 4)] false (by decide +kernel), wrong_of [some (2, 2), some (3, 4), some (4, 6)] false (by decide +kernel)⟩

/-- The entry -/
def Law : Prop := (∀ W E O D : Type, ReprIs (W := W) (E := E) (O := O) (D := D) partialRepr ∧ ∀ (V : Env W E O D) w r w1 r' w2, Repr V w r w1 → Repr V w r' w2 → r = r' ∧ w1 = w2) ∧ Plain
theorem law_proven : Law := ⟨fun _ _ _ _ => ⟨repr_is, fun _ _ _ _ _ _ => repr_det⟩, plain_proven⟩

end PyLean.CoreLibs.Functools.CReprEff
