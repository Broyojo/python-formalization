import PyLean.JsonMod.EncObjSpec

/-!
The exact outcome of the generator of `_make_iterencode`, driven by any consumer: which chunks it yields, in which order, with
what in between, and what an exception from any place becomes. `W.emit c` is `yield c`; an exception of it is one that the
consumer throws in, `GeneratorExit` when it closes the generator.
-/

namespace PyLean.JsonMod.EncObj

open PyLean
open PyLean.CoreLibs.Functools.Eff (Ref EM raise Then Stops then_run bind_run pure_run raise_run ite_run)

section
variable {σ α β : Type}

/-- The outcome `q` of code that does not see `markers`, next to them. -/
def beside (m : List Obj) (q : Py α × σ) : Py α × (List Obj × σ) := (q.1, (m, q.2))

/-! ### The steps -/

/-- `r` is the outcome of the generator whose body has the outcome `q`: a `StopIteration` does not leave a generator. -/
def GenIs (W : World σ) (q r : Py α × (List Obj × σ)) : Prop :=
  (∀ a s, q = (.ok a, s) → r = (.ok a, s)) ∧
  (∀ e s, q = (.error e, s) → W.isStop e = true → r = (.error (.named "RuntimeError" "generator raised StopIteration"), s)) ∧
  (∀ e s, q = (.error e, s) → W.isStop e = false → r = (.error e, s))

/-- `r` is the outcome of a `try` with the outcome `q` in its body: an exception other than `GeneratorExit` gets a note and goes
on; its `add_note` is looked up before the text is built, and an exception of the lookup, the text or the call takes its place. -/
def NotedIs (W : World σ) (note : EM σ String) (q r : Py α × (List Obj × σ)) : Prop :=
  (∀ a s, q = (.ok a, s) → r = (.ok a, s)) ∧
  (∀ e s, q = (.error e, s) → W.isExit e = true → r = (.error e, s)) ∧
  (∀ e s, q = (.error e, s) → W.isExit e = false →
    Then (beside s.1 (W.getNote e s.2)) r fun f s => Then (beside s.1 (note s.2)) r fun text s =>
      Then (beside s.1 (W.callNote e f text s.2)) r fun _ s => r = (.error e, s))

/-- `r` is the outcome of the circular check of `o`. -/
def EnterIs (A : Args σ) (o : Obj) (s : List Obj × σ) (r : Py Unit × (List Obj × σ)) : Prop :=
  (A.circular = false → r = (.ok (), s)) ∧
  (A.circular = true → o ∈ s.1 → r = (.error (.valueError "Circular reference detected"), s)) ∧
  (A.circular = true → o ∉ s.1 → r = (.ok (), (o :: s.1, s.2)))

/-- `s` after `del markers[id(o)]`. -/
def without (A : Args σ) (o : Obj) (s : List Obj × σ) : List Obj × σ := if A.circular = true then (s.1.erase o, s.2) else s

/-- `r` is the outcome of `'\n' + _indent * level`. -/
def NewlineIs (W : World σ) (A : Args σ) (level : Nat) (s : σ) (r : Py Obj × σ) : Prop :=
  Then (timesE W A.indent level s) r fun i s => r = addE W (.str "\n") i s

/-- `r` is the outcome of the line break and the separator of a container, whose items are at this level. The line break is `None`
without an `_indent`, or when that is what the `+` gave. -/
def LayoutIs (W : World σ) (A : Args σ) (level : Nat) (s : σ) (r : Py (Obj × Obj) × σ) : Prop :=
  (A.indent = none' → r = (.ok (none', A.itemSep), s)) ∧
  (A.indent ≠ none' → ∃ q, NewlineIs W A level s q ∧ Then q r fun nl s =>
    Then (addE W A.itemSep nl s) r fun sep s => r = (.ok (nl, sep), s))

/-- `r` is the outcome of the tests on a value: its text, or `none` for a container or an object for `default`. -/
def ScalarIs (W : World σ) (A : Args σ) (v : Obj) (s : σ) (r : Py (Option Obj) × σ) : Prop :=
  Then (isinstE W v .str s) r fun isText s =>
    (isText = true → Then (A.encoder v s) r fun t s => r = (.ok (some t), s)) ∧
    (isText = false → v = none' → r = (.ok (some (.str "null")), s)) ∧
    (isText = false → v = true' → r = (.ok (some (.str "true")), s)) ∧
    (isText = false → v = false' → r = (.ok (some (.str "false")), s)) ∧
    (isText = false → v ≠ none' → v ≠ true' → v ≠ false' → Then (isinstE W v .int s) r fun isInt s =>
      (isInt = true → Then (W.intRepr v s) r fun t s => r = (.ok (some t), s)) ∧
      (isInt = false → Then (isinstE W v .float s) r fun isFloat s =>
        (isFloat = true → Then (A.floatstr v s) r fun t s => r = (.ok (some t), s)) ∧
        (isFloat = false → r = (.ok none, s))))

/-- `r` is the outcome of the tests on a key: what is encoded for it, or `none` when the item is skipped. -/
def KeyIs (W : World σ) (A : Args σ) (k : Obj) (s : σ) (r : Py (Option Obj) × σ) : Prop :=
  Then (isinstE W k .str s) r fun isText s =>
    (isText = true → r = (.ok (some k), s)) ∧
    (isText = false → Then (isinstE W k .float s) r fun isFloat s =>
      (isFloat = true → Then (A.floatstr k s) r fun t s => r = (.ok (some t), s)) ∧
      (isFloat = false → k = true' → r = (.ok (some (.str "true")), s)) ∧
      (isFloat = false → k = false' → r = (.ok (some (.str "false")), s)) ∧
      (isFloat = false → k = none' → r = (.ok (some (.str "null")), s)) ∧
      (isFloat = false → k ≠ true' → k ≠ false' → k ≠ none' → Then (isinstE W k .int s) r fun isInt s =>
        (isInt = true → Then (W.intRepr k s) r fun t s => r = (.ok (some t), s)) ∧
        (isInt = false → Then (truthE W A.skipkeys s) r fun skip s =>
          (skip = true → r = (.ok none, s)) ∧
          (skip = false → ∃ q, ClassNameIs W k s q ∧ Then q r fun n s =>
            r = (.error (.typeError ("keys must be str, int, float, bool or None, not " ++ n)), s)))))

/-- `r` is the outcome of the end of the container `o`: the line break if there is one, the bracket, and then the marker goes. -/
def CloseIs (W : World σ) (A : Args σ) (line : Bool) (level : Nat) (bracket : String) (o : Obj) (s : List Obj × σ)
    (r : Py Unit × (List Obj × σ)) : Prop :=
  let last (s : List Obj × σ) : Prop := Then (beside s.1 (W.emit (.str bracket) s.2)) r fun _ s => r = (.ok (), without A o s)
  (line = true → ∃ q, NewlineIs W A level s.2 q ∧ Then (beside s.1 q) r fun n s =>
    Then (beside s.1 (W.emit n s.2)) r fun _ s => last s) ∧
  (line = false → last s)

/-- `r` is the outcome of the choice of the pairs of `d`: `sorted(d.items())` or `d.items()`. -/
def PairsIs (W : World σ) (A : Args σ) (d : Obj) (s : σ) (r : Py Obj × σ) : Prop :=
  Then (truthE W A.sortKeys s) r fun sort s => Then (W.items d s) r fun items s =>
    (sort = true → r = W.sorted items s) ∧ (sort = false → r = (.ok items, s))

/-! ### The generators

The first argument bounds the depth and the length of what is run; at 0 the outcome is `modelFuel`, which is none of Python's. -/

mutual

/-- `r` is the outcome of `_iterencode_list(l, level)`. -/
def ListIs (W : World σ) (A : Args σ) : Nat → Obj → Nat → List Obj × σ → Py Unit × (List Obj × σ) → Prop
  | 0, _, _, s, r => r = (.error .modelFuel, s)
  | n + 1, l, level, s, r => ∃ q, GenIs W q r ∧ Then (beside s.1 (truthE W l s.2)) q fun full s =>
    (full = false → q = beside s.1 (W.emit (.str "[]") s.2)) ∧
    (full = true → ∃ e, EnterIs A l s e ∧ Then e q fun _ s =>
      ∃ p, LayoutIs W A (inner A level) s.2 p ∧ Then (beside s.1 p) q fun p s =>
      (∃ b, (A.indent = none' → b = (.ok (.str "["), s.2)) ∧ (A.indent ≠ none' → b = addE W (.str "[") p.1 s.2) ∧
        Then (beside s.1 b) q fun buf s =>
        Then (beside s.1 (W.iter l s.2)) q fun it s =>
        ∃ m, ListItemsIs W A n l it p.2 (inner A level) 0 buf s m ∧ Then m q fun _ s =>
          CloseIs W A (decide (p.1 ≠ none')) level "]" l s q))

/-- `r` is the outcome of the items from the `i`-th on, which the iterator `it` gives; `buf` is the text before the next one. The
text of a plain value is one chunk with `buf`; before a container or an object for `default`, `buf` is a chunk of its own. -/
def ListItemsIs (W : World σ) (A : Args σ) : Nat → Obj → Obj → Obj → Nat → Nat → Obj → List Obj × σ →
    Py Unit × (List Obj × σ) → Prop
  | 0, _, _, _, _, _, _, s, r => r = (.error .modelFuel, s)
  | n + 1, l, it, sep, level, i, buf, s, r => Then (beside s.1 (W.next it s.2)) r fun x s =>
    (x = none → r = (.ok (), s)) ∧
    ∀ v, x = some v → ∃ q q',
      (∃ c, ScalarIs W A v s.2 c ∧ Then (beside s.1 c) q fun t s =>
        (∀ t', t = some t' → Then (beside s.1 (addE W buf t' s.2)) q fun c s => q = beside s.1 (W.emit c s.2)) ∧
        (t = none → Then (beside s.1 (W.emit buf s.2)) q fun _ s => NestedIs W A n v level s q)) ∧
      NotedIs W (itemNote W l i) q q' ∧ Then q' r fun _ s => ListItemsIs W A n l it sep level (i + 1) sep s r

/-- `r` is the outcome of `_iterencode_dict(d, level)`. -/
def DictIs (W : World σ) (A : Args σ) : Nat → Obj → Nat → List Obj × σ → Py Unit × (List Obj × σ) → Prop
  | 0, _, _, s, r => r = (.error .modelFuel, s)
  | n + 1, d, level, s, r => ∃ q, GenIs W q r ∧ Then (beside s.1 (truthE W d s.2)) q fun full s =>
    (full = false → q = beside s.1 (W.emit (.str "{}") s.2)) ∧
    (full = true → ∃ e, EnterIs A d s e ∧ Then e q fun _ s => Then (beside s.1 (W.emit (.str "{") s.2)) q fun _ s =>
      ∃ p, LayoutIs W A (inner A level) s.2 p ∧ Then (beside s.1 p) q fun p s =>
      ∃ o, PairsIs W A d s.2 o ∧ Then (beside s.1 o) q fun items s =>
      Then (beside s.1 (W.iter items s.2)) q fun it s =>
      ∃ m, DictItemsIs W A n d it p.1 p.2 (inner A level) true s m ∧ Then m q fun first s =>
        CloseIs W A (!first && decide (p.1 ≠ none')) level "}" d s q)

/-- `r` is the outcome of the items that the iterator `it` still gives; `first` tells whether none was encoded yet, and is the
result at the end. -/
def DictItemsIs (W : World σ) (A : Args σ) : Nat → Obj → Obj → Obj → Obj → Nat → Bool → List Obj × σ →
    Py Bool × (List Obj × σ) → Prop
  | 0, _, _, _, _, _, _, s, r => r = (.error .modelFuel, s)
  | n + 1, d, it, nl, sep, level, first, s, r => Then (beside s.1 (W.next it s.2)) r fun x s =>
    (x = none → r = (.ok first, s)) ∧
    ∀ pair, x = some pair → ∃ u, UnpackIs W pair s.2 u ∧ Then (beside s.1 u) r fun p s =>
      ∃ c, KeyIs W A p.1 s.2 c ∧ Then (beside s.1 c) r fun key s =>
      (key = none → DictItemsIs W A n d it nl sep level first s r) ∧
      ∀ k, key = some k → ∃ b,
        (first = true → nl = none' → b = (.ok (), s.2)) ∧ (first = true → nl ≠ none' → b = W.emit nl s.2) ∧
        (first = false → b = W.emit sep s.2) ∧ Then (beside s.1 b) r fun _ s =>
        Then (beside s.1 (A.encoder k s.2)) r fun t s => Then (beside s.1 (W.emit t s.2)) r fun _ s =>
        Then (beside s.1 (W.emit A.keySep s.2)) r fun _ s => ∃ q q',
          (∃ c, ScalarIs W A p.2 s.2 c ∧ Then (beside s.1 c) q fun t s =>
            (∀ t', t = some t' → q = beside s.1 (W.emit t' s.2)) ∧ (t = none → NestedIs W A n p.2 level s q)) ∧
          NotedIs W (keyNote W d k) q q' ∧ Then q' r fun _ s => DictItemsIs W A n d it nl sep level false s r

/-- `r` is the outcome of `yield from` the generator for a value inside a container that is no plain value. -/
def NestedIs (W : World σ) (A : Args σ) : Nat → Obj → Nat → List Obj × σ → Py Unit × (List Obj × σ) → Prop
  | 0, _, _, s, r => r = (.error .modelFuel, s)
  | n + 1, v, level, s, r => Then (beside s.1 (isinstE W v .seq s.2)) r fun isSeq s =>
    (isSeq = true → ListIs W A n v level s r) ∧
    (isSeq = false → Then (beside s.1 (isinstE W v .map s.2)) r fun isMap s =>
      (isMap = true → DictIs W A n v level s r) ∧ (isMap = false → ObjIs W A n v level s r))

/-- `r` is the outcome of `_iterencode(o, level)`. -/
def ObjIs (W : World σ) (A : Args σ) : Nat → Obj → Nat → List Obj × σ → Py Unit × (List Obj × σ) → Prop
  | 0, _, _, s, r => r = (.error .modelFuel, s)
  | n + 1, o, level, s, r => ∃ q, GenIs W q r ∧ ∃ c, ScalarIs W A o s.2 c ∧ Then (beside s.1 c) q fun t s =>
    (∀ t', t = some t' → q = beside s.1 (W.emit t' s.2)) ∧
    (t = none → Then (beside s.1 (isinstE W o .seq s.2)) q fun isSeq s =>
      (isSeq = true → ListIs W A n o level s q) ∧
      (isSeq = false → Then (beside s.1 (isinstE W o .map s.2)) q fun isMap s =>
        (isMap = true → DictIs W A n o level s q) ∧
        (isMap = false → ∃ e, EnterIs A o s e ∧ Then e q fun _ s => Then (beside s.1 (A.default o s.2)) q fun new s =>
          ∃ i i', ObjIs W A n new level s i ∧ NotedIs W (objNote W o) i i' ∧ Then i' q fun _ s =>
            q = (.ok (), without A o s))))

end

/-- For any arguments, object, level and consumer, run with empty `markers` or none. -/
def MakeIs (f : {σ : Type} → World σ → Args σ → Nat → Obj → Nat → EM σ Unit) : Prop :=
  ∀ (σ : Type) (W : World σ) (A : Args σ) (fuel : Nat) (o : Obj) (level : Nat) (s : σ),
    ∃ q r, ObjIs W A fuel o level ([], s) q ∧ GenIs W q r ∧ f W A fuel o level s = (r.1, r.2.2)

def MakeBody : Prop := MakeIs makeE

/-! ### Proofs -/

theorem genIs_run (W : World σ) (m : M σ α) (s : List Obj × σ) : GenIs W (m s) (genE W m s) := by
  refine ⟨fun a t h => ?_, fun e t h hs => ?_, fun e t h hs => ?_⟩ <;> simp only [genE, h]
  · rw [if_pos hs]; rfl
  · rw [if_neg (by simp [hs])]

theorem notedIs_run (W : World σ) (note : EM σ String) (m : M σ α) (s : List Obj × σ) :
    NotedIs W note (m s) (notedE W note m s) := by
  refine ⟨fun a t h => ?_, fun e t h hs => ?_, fun e t h hs => ?_⟩
  · simp only [notedE, h]
  · simp only [notedE, h, hs, if_true]
  · have hR : notedE W note m s = (up (W.getNote e) >>= fun f => up note >>= fun t => up (W.callNote e f t) >>= fun _ => raise e : M σ α) t := by
      simp only [notedE, h, hs, Bool.false_eq_true, if_false]
    exact then_run hR fun f s _ h => then_run h fun text s _ h => then_run h fun _ s _ h => h

theorem enter_is (A : Args σ) (o : Obj) (s : List Obj × σ) : EnterIs A o s (enterE A o s) := by
  refine ⟨fun h => ?_, fun h h2 => ?_, fun h h2 => ?_⟩
  · simp only [enterE, h, Bool.false_eq_true, if_false]
  · simp only [enterE, h, if_true, if_pos h2]; rfl
  · simp only [enterE, h, if_true, if_neg h2]

theorem leave_run (A : Args σ) (o : Obj) (s : List Obj × σ) : leaveE A o s = (.ok (), without A o s) := by
  cases h : A.circular <;> simp [leaveE, without, h]

theorem newline_is (W : World σ) (A : Args σ) (level : Nat) (s : σ) : NewlineIs W A level s (newlineE W A level s) :=
  then_run (m := timesE W A.indent level) rfl fun _ _ _ h => h

theorem layout_is (W : World σ) (A : Args σ) (level : Nat) (s : σ) : LayoutIs W A level s (layoutE W A level s) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · simp only [layoutE, if_pos h]; rfl
  · refine ⟨_, newline_is W A level s, ?_⟩
    have hR : layoutE W A level s = (newlineE W A level >>= fun nl => addE W A.itemSep nl >>= fun sep => pure (nl, sep)) s := by
      simp only [layoutE, if_neg h]
    exact then_run hR fun _ _ _ h => then_run h fun _ _ _ h => h

theorem some_then {m : EM σ α} {s : σ} {R : Py (Option α) × σ} (h : R = (some <$> m) s) :
    Then (m s) R fun t s => R = (.ok (some t), s) := by
  have e : (some <$> m) s = (m >>= fun a => pure (some a)) s := rfl
  exact then_run (h.trans e) fun _ _ _ h => h

theorem scalar_is (W : World σ) (A : Args σ) (v : Obj) (s : σ) : ScalarIs W A v s (scalarE W A v s) := by
  refine then_run (m := isinstE W v .str) rfl fun b s _ h => ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro rfl; exact some_then h
  · rintro rfl rfl; exact h
  · rintro rfl rfl; exact h
  · rintro rfl rfl; exact h
  · rintro rfl h1 h2 h3
    simp only [Bool.false_eq_true, if_false, if_neg h1, if_neg h2, if_neg h3] at h
    refine then_run h fun b s _ h => ⟨?_, ?_⟩
    · rintro rfl; exact some_then h
    · rintro rfl
      refine then_run h fun b s _ h => ⟨?_, ?_⟩
      · rintro rfl; exact some_then h
      · rintro rfl; exact h

theorem key_is (W : World σ) (A : Args σ) (k : Obj) (s : σ) : KeyIs W A k s (keyE W A k s) := by
  refine then_run (m := isinstE W k .str) rfl fun b s _ h => ⟨?_, ?_⟩
  · rintro rfl; exact h
  · rintro rfl
    refine then_run h fun b s _ h => ⟨?_, ?_, ?_, ?_, ?_⟩
    · rintro rfl; exact some_then h
    · rintro rfl rfl; exact h
    · rintro rfl rfl; exact h
    · rintro rfl rfl; exact h
    · rintro rfl h1 h2 h3
      simp only [Bool.false_eq_true, if_false, if_neg h1, if_neg h2, if_neg h3] at h
      refine then_run h fun b s _ h => ⟨?_, ?_⟩
      · rintro rfl; exact some_then h
      · rintro rfl
        refine then_run h fun b s _ h => ⟨?_, ?_⟩
        · rintro rfl; exact h
        · rintro rfl; exact ⟨_, className_is W k s, then_run h fun _ _ _ h => h⟩

theorem close_is (W : World σ) (A : Args σ) (line : Bool) (level : Nat) (bracket : String) (o : Obj) (s : List Obj × σ) :
    CloseIs W A line level bracket o s (closeE W A line level bracket o s) := by
  have last : ∀ (s : List Obj × σ) (R : Py Unit × (List Obj × σ)),
      R = (up (W.emit (.str bracket)) >>= fun _ => leaveE A o) s →
      Then (beside s.1 (W.emit (.str bracket) s.2)) R fun _ s => R = (.ok (), without A o s) := fun s R hR =>
    then_run (m := up (W.emit (.str bracket))) hR fun _ s _ h => h.trans (leave_run A o s)
  refine ⟨?_, ?_⟩
  · rintro rfl
    exact ⟨_, newline_is W A level s.2, then_run (m := up (newlineE W A level)) rfl fun n s _ h =>
      then_run (m := up (W.emit n)) h fun _ s _ h => last s _ h⟩
  · rintro rfl; exact last s _ rfl

theorem pairs_is (W : World σ) (A : Args σ) (d : Obj) (s : σ) : PairsIs W A d s (pairsE W A d s) := by
  refine then_run (m := truthE W A.sortKeys) rfl fun b s _ h => then_run h fun items s _ h => ⟨?_, ?_⟩
  · rintro rfl; exact h
  · rintro rfl; exact h

theorem gens_is (W : World σ) (A : Args σ) : ∀ n : Nat,
    (∀ l level s, ListIs W A n l level s (listE W A n l level s)) ∧
    (∀ l it sep level i buf s, ListItemsIs W A n l it sep level i buf s (listLoop W A n l it sep level i buf s)) ∧
    (∀ d level s, DictIs W A n d level s (dictE W A n d level s)) ∧
    (∀ d it nl sep level first s, DictItemsIs W A n d it nl sep level first s (dictLoop W A n d it nl sep level first s)) ∧
    (∀ v level s, NestedIs W A n v level s (nestedE W A n v level s)) ∧
    (∀ o level s, ObjIs W A n o level s (objE W A n o level s))
  | 0 => ⟨(by intros; rw [ListIs, listE]; try rfl),
      (by intros; rw [ListItemsIs, listLoop]; try rfl),
      (by intros; rw [DictIs, dictE]; try rfl),
      (by intros; rw [DictItemsIs, dictLoop]; try rfl),
      (by intros; rw [NestedIs, nestedE]; try rfl),
      (by intros; rw [ObjIs, objE]; try rfl)⟩
  | n + 1 => by
    obtain ⟨ihL, ihLI, ihD, ihDI, ihN, ihO⟩ := gens_is W A n
    refine ⟨fun l level s => ?_, fun l it sep level i buf s => ?_, fun d level s => ?_, fun d it nl sep level first s => ?_,
      fun v level s => ?_, fun o level s => ?_⟩
    · rw [ListIs, listE]
      refine ⟨_, genIs_run W _ s, then_run (m := up (truthE W l)) rfl fun b s _ h => ⟨?_, ?_⟩⟩
      · rintro rfl; exact h
      · rintro rfl
        refine ⟨_, enter_is A l s, then_run (m := enterE A l) h fun _ s _ h => ⟨_, layout_is W A _ s.2,
          then_run (m := up (layoutE W A (inner A level))) h fun p s _ h => ?_⟩⟩
        refine ⟨openE W A p.1 s.2, fun hi => by rw [openE, if_pos hi]; rfl, fun hi => by rw [openE, if_neg hi],
          then_run (m := up (openE W A p.1)) h fun buf s _ h => then_run (m := up (W.iter l)) h fun it s _ h =>
            ⟨_, ihLI l it p.2 (inner A level) 0 buf s, then_run (m := listLoop W A n l it p.2 (inner A level) 0 buf) h
              fun _ s _ h => h ▸ close_is W A _ level "]" l s⟩⟩
    · rw [ListItemsIs, listLoop]
      refine then_run (m := up (W.next it)) rfl fun x s _ h => ⟨?_, ?_⟩
      · rintro rfl; exact h
      · rintro v rfl
        refine ⟨_, _, ⟨_, scalar_is W A v s.2, then_run (m := up (scalarE W A v)) (f := fun t => match t with
            | some t => (do let c ← up (addE W buf t); up (W.emit c) : M σ Unit)
            | none => (do up (W.emit buf); nestedE W A n v level : M σ Unit)) rfl fun t s _ h => ⟨?_, ?_⟩⟩,
          notedIs_run W (itemNote W l i) _ s, then_run h fun _ s _ h => h ▸ ihLI l it sep level (i + 1) sep s⟩
        · rintro t' rfl; exact then_run (m := up (addE W buf t')) h fun c s _ h => h
        · rintro rfl; exact then_run (m := up (W.emit buf)) h fun _ s _ h => h ▸ ihN v level s
    · rw [DictIs, dictE]
      refine ⟨_, genIs_run W _ s, then_run (m := up (truthE W d)) rfl fun b s _ h => ⟨?_, ?_⟩⟩
      · rintro rfl; exact h
      · rintro rfl
        refine ⟨_, enter_is A d s, then_run (m := enterE A d) h fun _ s _ h => then_run (m := up (W.emit (.str "{"))) h
          fun _ s _ h => ⟨_, layout_is W A _ s.2, then_run (m := up (layoutE W A (inner A level))) h fun p s _ h => ?_⟩⟩
        exact ⟨_, pairs_is W A d s.2, then_run (m := up (pairsE W A d)) h fun items s _ h => then_run (m := up (W.iter items)) h
          fun it s _ h => ⟨_, ihDI d it p.1 p.2 (inner A level) true s,
            then_run (m := dictLoop W A n d it p.1 p.2 (inner A level) true) h fun first s _ h =>
              h ▸ close_is W A _ level "}" d s⟩⟩
    · rw [DictItemsIs, dictLoop]
      refine then_run (m := up (W.next it)) rfl fun x s _ h => ⟨?_, ?_⟩
      · rintro rfl; exact h
      · rintro v rfl
        refine ⟨_, unpack_is W v s.2, then_run (m := up (unpackE W v)) h fun p s _ h => ⟨_, key_is W A p.1 s.2,
          then_run (m := up (keyE W A p.1)) h fun key s _ h => ⟨?_, ?_⟩⟩⟩
        · rintro rfl; exact h ▸ ihDI d it nl sep level first s
        · rintro k rfl
          refine ⟨beforeE W nl sep first s.2, fun h1 h2 => by rw [h1, h2]; rfl, fun h1 h2 => by
              rw [h1, beforeE, if_pos rfl, if_neg h2], fun h1 => by rw [h1]; rfl, then_run (m := up (beforeE W nl sep first)) h fun _ s _ h =>
            then_run (m := up (A.encoder k)) h fun t s _ h => then_run (m := up (W.emit t)) h fun _ s _ h =>
            then_run (m := up (W.emit A.keySep)) h fun _ s _ h => ?_⟩
          refine ⟨_, _, ⟨_, scalar_is W A p.2 s.2, then_run (m := up (scalarE W A p.2)) (f := fun t => match t with
              | some t => up (W.emit t)
              | none => nestedE W A n p.2 level) rfl fun t s _ h => ⟨?_, ?_⟩⟩,
            notedIs_run W (keyNote W d k) _ s, then_run h fun _ s _ h => h ▸ ihDI d it nl sep level false s⟩
          · rintro t' rfl; exact h
          · rintro rfl; exact h ▸ ihN p.2 level s
    · rw [NestedIs, nestedE]
      refine then_run (m := up (isinstE W v .seq)) rfl fun b s _ h => ⟨?_, ?_⟩
      · rintro rfl; exact h ▸ ihL v level s
      · rintro rfl
        refine then_run (m := up (isinstE W v .map)) h fun b s _ h => ⟨?_, ?_⟩
        · rintro rfl; exact h ▸ ihD v level s
        · rintro rfl; exact h ▸ ihO v level s
    · rw [ObjIs, objE]
      refine ⟨_, genIs_run W _ s, _, scalar_is W A o s.2, then_run (m := up (scalarE W A o)) rfl fun t s _ h => ⟨?_, ?_⟩⟩
      · rintro t' rfl; exact h
      · rintro rfl
        refine then_run (m := up (isinstE W o .seq)) h fun b s _ h => ⟨?_, ?_⟩
        · rintro rfl; exact h ▸ ihL o level s
        · rintro rfl
          refine then_run (m := up (isinstE W o .map)) h fun b s _ h => ⟨?_, ?_⟩
          · rintro rfl; exact h ▸ ihD o level s
          · rintro rfl
            exact ⟨_, enter_is A o s, then_run (m := enterE A o) h fun _ s _ h => then_run (m := up (A.default o)) h
              fun new s _ h => ⟨_, _, ihO new level s, notedIs_run W (objNote W o) _ s,
                then_run (m := notedE W (objNote W o) (objE W A n new level)) h fun _ s _ h => h.trans (leave_run A o s)⟩⟩

theorem makeBody_proven : MakeBody := fun σ W A fuel o level s =>
  ⟨_, _, (gens_is W A fuel).2.2.2.2.2 o level ([], s), genIs_run W (objE W A fuel o level) ([], s), rfl⟩

end

end PyLean.JsonMod.EncObj
