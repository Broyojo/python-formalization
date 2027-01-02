import PyLean.CoreLibs.Abq.Laws
import Lean

/-! The functions of Modules/_abc.c obey their laws. -/

namespace PyLean.CoreLibs.Abq
variable {O S : Type} [DecidableEq O]

open Lean Elab Tactic Meta in
/-- Takes the first call of the world in the goal, and looks at each of its answers -/
elab "abq_ask" : tactic => withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let call (e : Expr) : Bool := (e.isAppOfArity ``World.ptr 5 || e.isAppOfArity ``World.num 5 || e.isAppOfArity ``World.look 5) && !e.hasLooseBVars
  let some e := t.find? fun e => call e && !(e.getAppArgs.any fun a => (a.find? call).isSome) | throwError "no call"
  let (vs, g) ← g.generalize #[{ expr := e, xName? := some `c }]
  replaceMainGoal [g]
  g.withContext do
    let c ← Term.exprToSyntax (.fvar vs[0]!)
    if e.isAppOf ``World.ptr then evalTactic (← `(tactic| rcases $c:term with ⟨_ | x, s⟩))
    else if e.isAppOf ``World.num then evalTactic (← `(tactic| (rcases $c:term with ⟨r, s⟩; rcases Int.lt_trichotomy r 0 with h | h | h)))
    else evalTactic (← `(tactic| rcases $c:term with ⟨_ | _ | x, s⟩))

theorem bind_app {A B : Type} (m : M O S A) (f : A → M O S B) (s : St O S) : (m >>= f) s = match m s with | (none, s) => (none, s) | (some a, s) => f a s := rfl
theorem pure_app {A : Type} (a : A) (s : St O S) : (pure a : M O S A) s = (some a, s) := rfl
theorem read_app {A : Type} (f : St O S → A) (s : St O S) : read f s = (some (f s), s) := rfl
theorem change_app (f : St O S → St O S) (s : St O S) : change f s = (some (), f s) := rfl
theorem raise_app {A : Type} (c : Cls) (t : String) (s : St O S) : (raise c t : M O S A) s = (none, s.fail c t) := rfl
theorem ite_app {A : Type} (c : Prop) [Decidable c] (a b : M O S A) (s : St O S) : (if c then a else b) s = if c then a s else b s := by split <;> rfl

macro "abq_run" : tactic => `(tactic| simp (disch := omega) only [bind_app, pure_app, read_app, change_app, raise_app, ite_app, yes, found, if_pos, if_neg, decide_eq_true, decide_eq_false,
  decide_eq_true_eq, Bool.false_eq_true, Bool.not_eq_true', Bool.not_true, Bool.not_false, ite_true, ite_false, ite_not, ne_eq, not_true_eq_false, not_false_eq_true, reduceCtorEq])
macro "abq_go" : tactic => `(tactic| repeat' first | rfl | contradiction | omega | (abq_ask <;> try abq_run) | (split <;> first | contradiction | (try abq_run)))

/-- A number of C as an answer -/
def sign (r : Int × St O S) : Option Bool × St O S := (if r.1 < 0 then none else some (decide (0 < r.1)), r.2)
theorem signed (r : Int × St O S) : Signed r (sign r) := by
  rcases r with ⟨r, s⟩
  refine ⟨rfl, ?_⟩
  rcases Int.lt_trichotomy r 0 with h | h | h
  · simp [sign, h]
  · simp [sign, h]
  · simp [sign, h, show ¬ r < 0 by omega]
theorem yes_eq (W : World O S) (n : Num O) (s : St O S) : yes W n s = sign (W.num n s) := by
  unfold yes sign; rcases W.num n s with ⟨r, s⟩; dsimp only; split <;> rfl

theorem impl_law (W : World O S) (o : O) (s : St O S) : impl_ W o s = theImpl W o s := by
  unfold impl_ theImpl; abq_run; abq_go
theorem within_eq (W : World O S) (i : O) (f : Field) (x : O) (s : St O S) : within W i f x s = sign (inSet_ W i f x s) := by
  unfold within inSet_; abq_run
  generalize (s.dataOf i).get f = g; cases g
  · rfl
  · abq_run; split
    · rfl
    · abq_ask
      · dsimp only; cases typeErr W _ <;> rfl
      · exact yes_eq W _ _
theorem addTo_eq (W : World O S) (set x : O) (s : St O S) :
    (do let back ← W.ptr (.ref set none); let callback ← W.ptr (.callback back); let r ← W.ptr (.ref x (some callback)); yes W (.add set r) : M O S Bool) s = sign (addTo W set x s) := by
  unfold addTo; simp only [bind_app]
  abq_ask
  · rfl
  · dsimp only; abq_ask
    · rfl
    · dsimp only; abq_ask
      · rfl
      · exact yes_eq W _ _
theorem putIn_eq (W : World O S) (i : O) (f : Field) (x : O) (s : St O S) : putIn W i f x s = sign (add_ W i f x s) := by
  unfold putIn theSet add_; rw [bind_app, bind_app, read_app]; dsimp only
  generalize (s.dataOf i).get f = g; cases g
  · dsimp only; generalize W.ptr (.newSet none) s = c; rcases c with ⟨_ | set, s⟩
    · rfl
    · exact addTo_eq W _ x _
  · exact addTo_eq W _ x s

theorem empty_eq (W : World O S) (x : Option O) (s : St O S) : empty W x s = (if (clearOr W x s).1 then none else some (), (clearOr W x s).2) := by
  cases x with
  | none => rfl
  | some x =>
    have e : clearOr W (some x) s = (decide ((W.num (.clear x) s).1 < 0), (W.num (.clear x) s).2) := by unfold clearOr; dsimp only
    rw [e]
    unfold empty; simp only [bind_app, yes_eq, sign]; by_cases h : (W.num (.clear x) s).1 < 0 <;> simp [h, pure_app]
theorem resetRegistry_law (W : World O S) (o : O) (s : St O S) :
    resetRegistry_ W o s = (do let i ← theImpl W o; empty W (← read fun s => (s.dataOf i).registry); return W.pyNone : M O S O) s := by
  unfold resetRegistry_; rw [impl_law]; simp only [bind_app]
  generalize theImpl W o s = c; rcases c with ⟨_ | i, s⟩
  · rfl
  · simp only [read_app, empty_eq]; generalize clearOr W _ s = c; rcases c with ⟨_ | _, s⟩ <;> rfl
theorem resetCaches_law (W : World O S) (o : O) (s : St O S) :
    resetCaches_ W o s = (do
      let i ← theImpl W o
      let d ← read fun s => s.dataOf i
      empty W d.cache
      empty W d.negative
      return W.pyNone : M O S O) s := by
  unfold resetCaches_; rw [impl_law]; simp only [bind_app]
  generalize theImpl W o s = c; rcases c with ⟨_ | i, s⟩
  · rfl
  · simp only [read_app, empty_eq]
    generalize (s.dataOf i).negative = n
    generalize clearOr W _ s = c; rcases c with ⟨_ | _, s⟩
    · simp only [Bool.false_eq_true, ite_false]; generalize clearOr W _ s = c; rcases c with ⟨_ | _, s⟩ <;> rfl
    · rfl

theorem new_law (W : World O S) (h : O → Bool) (t : O) (s : St O S) : new_ W h t s = fresh W h t s := by
  unfold new_ fresh; abq_run; abq_ask
  · rfl
  · dsimp only; cases h t <;> rfl

/-! The loops -/

theorem Ends.step {A : Type} {f g : Nat → Option A} {r : A} (h : ∀ n, g (n + 1) = f n) : Ends f r → Ends g r := by
  rintro ⟨n, hn⟩
  refine ⟨n + 1, fun m hm => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [h]; exact hn m (by omega)
theorem Ends.now {A : Type} {g : Nat → Option A} {r : A} (h : ∀ n, g (n + 1) = some r) : Ends g r :=
  ⟨1, fun m hm => by obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩; exact h m⟩
/-- Two bounds together -/
theorem Ends.both {A B : Type} {f : Nat → Option A} {g : Nat → Option B} {a : A} {b : B} (hf : Ends f a) (hg : Ends g b) : ∃ n, ∀ m, n ≤ m → f m = some a ∧ g m = some b := by
  obtain ⟨n, hn⟩ := hf; obtain ⟨k, hk⟩ := hg
  exact ⟨n + k, fun m h => ⟨hn m (by omega), hk m (by omega)⟩⟩

theorem note_eq (W : World O S) (a k v : O) (s : St O S) : noted W a k v s = (if (note W a k v s).1 then none else some (), (note W a k v s).2) := by
  unfold noted note; rw [bind_app]; generalize W.num _ s = c; rcases c with ⟨r, s⟩; dsimp only
  by_cases h : r < 0
  · simp [h]
  · simp only [h, ite_false]
    by_cases h0 : r = 0
    · simp [h0, pure_app]
    · simp only [h0, ne_eq, not_false_eq_true, decide_true, ite_true, bind_app, yes]; generalize W.num _ s = c; rcases c with ⟨r, s⟩; dsimp only; by_cases h : r < 0 <;> simp [h, pure_app]
/-- What jumps to error, as an answer -/
def err (r : Option Unit × St O S) : Bool × St O S := (r.1.isNone, r.2)
theorem note_err (W : World O S) (a k v : O) (s : St O S) : note W a k v s = err (noted W a k v s) := by
  rw [note_eq]; rcases note W a k v s with ⟨_ | _, s⟩ <;> rfl

theorem direct_step (W : World O S) (a items : O) (n i : Nat) (s : St O S) :
    direct W a items (n + 1) i s = if i < W.size items s.rest then (match oneItem W a items i s with | (none, s) => some (true, s) | (some _, s) => direct W a items n (i + 1) s) else some (false, s) := by
  rw [direct]; split
  · unfold oneItem; abq_run; abq_ask
    · rfl
    · abq_run; split
      · simp only [note_err, bind_app, read_app]; generalize noted W a _ _ _ = c; rcases c with ⟨_ | _, s⟩ <;> rfl
      · rfl
  · rfl
theorem direct_sound {W : World O S} {a items : O} : ∀ {n i s r}, direct W a items n i s = some r → ∃ m, Items W a items i s m ∧ r = err m := by
  intro n; induction n with
  | zero => intro i s r h; exact absurd h (by simp [direct])
  | succ n ih =>
    intro i s r h; rw [direct_step] at h; split at h
    · rename_i hi
      rcases hc : oneItem W a items i s with ⟨_ | u, s1⟩ <;> rw [hc] at h
      · exact ⟨_, .stop hi hc, (Option.some.inj h).symm⟩
      · obtain ⟨m, h1, h2⟩ := ih h; exact ⟨m, .more hi hc h1, h2⟩
    · rename_i hi; exact ⟨_, .done hi, (Option.some.inj h).symm⟩
theorem direct_ends {W : World O S} {a items : O} {i s m} (h : Items W a items i s m) : Ends (fun n => direct W a items n i s) (err m) := by
  induction h with
  | done h => exact .now fun n => by rw [direct_step, if_neg h]; rfl
  | stop h hc => exact .now fun n => by rw [direct_step, if_pos h, hc]; rfl
  | more h hc _ ih => exact ih.step fun n => by rw [direct_step, if_pos h, hc]

theorem names_step (W : World O S) (self a it : O) (n : Nat) (s : St O S) :
    names W self a it (n + 1) s = match W.ptr (.next it) s with
      | (none, s) => some (s.exc.isSome, s)
      | (some k, s) => match oneName W self a k s with | (none, s) => some (true, s) | (some _, s) => names W self a it n s := by
  rw [names]; generalize W.ptr (.next it) s = c; rcases c with ⟨_ | k, s⟩
  · rfl
  · dsimp only; unfold oneName; abq_run; generalize W.look _ s = c; rcases c with ⟨_ | _ | v, s⟩
    · rfl
    · rfl
    · dsimp only; rw [note_err]; generalize noted W a _ _ _ = c; rcases c with ⟨_ | _, s⟩ <;> rfl
theorem names_sound {W : World O S} {self a it : O} : ∀ {n s r}, names W self a it n s = some r → ∃ m, Names W self a it s m ∧ r = err m := by
  intro n; induction n with
  | zero => intro s r h; exact absurd h (by simp [names])
  | succ n ih =>
    intro s r h; rw [names_step] at h
    rcases hk : W.ptr (.next it) s with ⟨_ | k, s1⟩ <;> rw [hk] at h <;> dsimp only at h
    · cases he : s1.exc with
      | none => exact ⟨_, .done hk he, by rw [he] at h; exact (Option.some.inj h).symm⟩
      | some e => exact ⟨_, .raised hk he, by rw [he] at h; exact (Option.some.inj h).symm⟩
    · rcases hc : oneName W self a k s1 with ⟨_ | u, s2⟩ <;> rw [hc] at h
      · exact ⟨_, .stop hk hc, (Option.some.inj h).symm⟩
      · obtain ⟨m, h1, h2⟩ := ih h; exact ⟨m, .more hk hc h1, h2⟩
theorem names_ends {W : World O S} {self a it : O} {s m} (h : Names W self a it s m) : Ends (fun n => names W self a it n s) (err m) := by
  induction h with
  | done h he => exact .now fun n => by rw [names_step, h]; dsimp only; rw [he]; rfl
  | raised h he => exact .now fun n => by rw [names_step, h]; dsimp only; rw [he]; rfl
  | stop h hc => exact .now fun n => by rw [names_step, h]; dsimp only; rw [hc]; rfl
  | more h hc _ ih => exact ih.step fun n => by rw [names_step, h]; dsimp only; rw [hc]

theorem inherited_step (W : World O S) (self a : O) (n : Nat) (b : O) (l : List O) (s : St O S) :
    inherited W self a n (b :: l) s = match ofBase W b s with
      | (none, s) => some (true, s)
      | (some none, s) => inherited W self a n l s
      | (some (some it), s) => match names W self a it n s with | none => none | some (true, s) => some (true, s) | some (false, s) => inherited W self a n l s := by
  rw [inherited]; unfold ofBase; abq_run; generalize W.look _ s = c; rcases c with ⟨_ | _ | v, s⟩
  · rfl
  · rfl
  · dsimp only; abq_run; generalize W.ptr _ s = c; rcases c with ⟨_ | it, s⟩ <;> rfl
theorem inherited_sound {W : World O S} {self a : O} {n : Nat} : ∀ {l s r}, inherited W self a n l s = some r → ∃ m, Bases W self a l s m ∧ r = err m := by
  intro l; induction l with
  | nil => intro s r h; exact ⟨_, .done, (Option.some.inj h).symm⟩
  | cons b l ih =>
    intro s r h; rw [inherited_step] at h
    rcases hc : ofBase W b s with ⟨_ | _ | it, s1⟩ <;> rw [hc] at h <;> dsimp only at h
    · exact ⟨_, .stop hc, (Option.some.inj h).symm⟩
    · obtain ⟨m, h1, h2⟩ := ih h; exact ⟨m, .skip hc h1, h2⟩
    · rcases hk : names W self a it n s1 with _ | ⟨b, s2⟩ <;> rw [hk] at h
      · exact absurd h (by simp)
      · obtain ⟨⟨u, s3⟩, h1, h2⟩ := names_sound hk
        cases u <;> cases h2
        · exact ⟨_, .fails hc h1, (Option.some.inj h).symm⟩
        · obtain ⟨m, h3, h4⟩ := ih h; exact ⟨m, .more hc h1 h3, h4⟩
theorem inherited_ends {W : World O S} {self a : O} {l s m} (h : Bases W self a l s m) : Ends (fun n => inherited W self a n l s) (err m) := by
  induction h with
  | done => exact .now fun n => rfl
  | stop h => exact .now fun n => by rw [inherited_step, h]; rfl
  | skip h _ ih => obtain ⟨n, hn⟩ := ih; exact ⟨n, fun m hm => by dsimp only; rw [inherited_step, h]; exact hn m hm⟩
  | fails h hk => obtain ⟨n, hn⟩ := names_ends hk; exact ⟨n, fun m hm => by dsimp only; rw [inherited_step, h]; dsimp only; rw [show names W self a _ m _ = _ from hn m hm]; rfl⟩
  | more h hk _ ih =>
    obtain ⟨n, hn⟩ := (names_ends hk).both ih
    exact ⟨n, fun m hm => by dsimp only; rw [inherited_step, h]; dsimp only; rw [show names W self a _ m _ = _ from (hn m hm).1]; exact (hn m hm).2⟩

theorem abstracts_eq (W : World O S) (n : Nat) (o : O) (s : St O S) : abstracts_ W n o s = match startAbstracts W o s with
    | (none, s) => some (-1, s)
    | (some (a, i), s) => match direct W a i n 0 s with
      | none => none
      | some (true, s) => some (-1, s)
      | some (false, s) => match theBases W o s with
        | (none, s) => some (-1, s)
        | (some l, s) => match inherited W o a n l s with
          | none => none
          | some (true, s) => some (-1, s)
          | some (false, s) => match W.num (.setAttr o "__abstractmethods__" a) s with | (r, s) => some (if r < 0 then -1 else 0, s) := by
  unfold abstracts_ startAbstracts; simp only [bind_app]
  generalize W.ptr (.newFrozen none) s = c; rcases c with ⟨_ | a, s⟩
  · rfl
  dsimp only; generalize W.ptr (.getAttr o "__dict__") s = c; rcases c with ⟨_ | ns, s⟩
  · rfl
  dsimp only; generalize W.ptr (.items ns) s = c; rcases c with ⟨_ | i, s⟩
  · rfl
  dsimp only [pure_app]; generalize direct W a i n 0 s = c; rcases c with _ | ⟨_ | _, s⟩
  · rfl
  · dsimp only; unfold theBases; rw [bind_app]; generalize W.ptr (.getAttr o "__bases__") s = c; rcases c with ⟨_ | b, s⟩
    · rfl
    · dsimp only; cases h : W.isTuple b <;> rfl
  · rfl
theorem abstracts_law (W : World O S) (o : O) (s : St O S) : Loops (fun n => abstracts_ W n o s) fun r => ∃ m, Abstracts W o s m ∧ ofInt r m := by
  constructor
  · intro n r h; dsimp only at h; rw [abstracts_eq] at h
    rcases h1 : startAbstracts W o s with ⟨_ | ⟨a, i⟩, s1⟩ <;> rw [h1] at h <;> dsimp only at h
    · exact ⟨_, .start h1, (Option.some.inj h).symm⟩
    rcases h2 : direct W a i n 0 s1 with _ | ⟨b, s2⟩ <;> rw [h2] at h
    · exact absurd h (by simp)
    obtain ⟨⟨u, s2'⟩, h3, h4⟩ := direct_sound h2
    cases u <;> cases h4 <;> dsimp only [Option.isNone] at h
    · exact ⟨_, .items h1 h3, (Option.some.inj h).symm⟩
    rcases h5 : theBases W o s2' with ⟨_ | l, s3⟩ <;> rw [h5] at h <;> dsimp only at h
    · exact ⟨_, .noBases h1 h3 h5, (Option.some.inj h).symm⟩
    rcases h6 : inherited W o a n l s3 with _ | ⟨b, s4⟩ <;> rw [h6] at h
    · exact absurd h (by simp)
    obtain ⟨⟨u, s4'⟩, h7, h8⟩ := inherited_sound h6
    cases u <;> cases h8 <;> dsimp only [Option.isNone] at h
    · exact ⟨_, .bases h1 h3 h5 h7, (Option.some.inj h).symm⟩
    revert h; rcases h9 : W.num (.setAttr o "__abstractmethods__" a) s4' with ⟨k, s5⟩; intro h
    refine ⟨_, .set h1 h3 h5 h7 h9, ?_⟩
    rw [← Option.some.inj h]; unfold ofInt; dsimp only; split <;> rfl
  · rintro r ⟨m, h, hr⟩
    cases hr
    cases h with
    | start h1 => exact .now fun n => by rw [abstracts_eq, h1]; rfl
    | items h1 h2 => obtain ⟨n, hn⟩ := direct_ends h2; exact ⟨n, fun m hm => by dsimp only; rw [abstracts_eq, h1]; dsimp only; rw [show direct W _ _ m 0 _ = _ from hn m hm]; rfl⟩
    | noBases h1 h2 h3 => obtain ⟨n, hn⟩ := direct_ends h2; exact ⟨n, fun m hm => by dsimp only; rw [abstracts_eq, h1]; dsimp only; rw [show direct W _ _ m 0 _ = _ from hn m hm]; dsimp only [err, Option.isNone]; rw [h3]; rfl⟩
    | bases h1 h2 h3 h4 =>
      obtain ⟨n, hn⟩ := (direct_ends h2).both (inherited_ends h4)
      exact ⟨n, fun m hm => by dsimp only; rw [abstracts_eq, h1]; dsimp only; rw [show direct W _ _ m 0 _ = _ from (hn m hm).1]; dsimp only [err, Option.isNone]; rw [h3]; dsimp only; rw [show inherited W o _ m _ _ = _ from (hn m hm).2]; rfl⟩
    | set h1 h2 h3 h4 h5 =>
      obtain ⟨n, hn⟩ := (direct_ends h2).both (inherited_ends h4)
      exact ⟨n, fun m hm => by
        dsimp only; rw [abstracts_eq, h1]; dsimp only; rw [show direct W _ _ m 0 _ = _ from (hn m hm).1]; dsimp only [err, Option.isNone]; rw [h3]; dsimp only
        rw [show inherited W o _ m _ _ = _ from (hn m hm).2]; dsimp only [err, Option.isNone]; refine congrArg some ?_; refine Prod.ext ?_ ?_ <;> simp only [congrArg Prod.fst h5, congrArg Prod.snd h5]; split <;> rfl⟩

theorem bits (v : Int) : collect v = (if seqBit v then 32 else 0) + (if mapBit v then 64 else 0) := by
  unfold collect bit seqBit mapBit; simp only [decide_eq_true_eq]; rfl
theorem tpflags_law (W : World O S) (o : O) (s : St O S) : tpflags W o s = takeFlags W o s := by
  unfold tpflags takeFlags; cases W.isType o
  · rfl
  simp only [ite_true, bind_app, found]
  generalize W.look (.pop o) s = c; rcases c with ⟨_ | _ | f, s⟩
  · rfl
  · rfl
  dsimp only; cases W.isExactInt f
  · rfl
  simp only [Bool.not_true, Bool.false_eq_true, ite_false, ite_true, bind_app]
  generalize W.num (.asLong f) s = c; rcases c with ⟨v, s⟩
  (try dsimp only); rw [bits]
  cases he : s.exc with
  | none =>
    simp only [Option.isSome, Bool.false_eq_true, and_false, ite_false, ne_eq, not_true_eq_false]
    cases seqBit v <;> cases mapBit v <;> rfl
  | some e =>
    by_cases hv : v = -1
    · simp [hv]
    · simp only [hv, false_and, ite_false]
      cases seqBit v <;> cases mapBit v <;> rfl
theorem init_eq (W : World O S) (h : O → Bool) (o t : O) (s : St O S) (n : Nat) (r : Int) (s1 : St O S) (ha : abstracts_ W n o s = some (r, s1)) (ht : ¬ r < 0 → s1.dataType = some t) :
    init_ W n h o s = some (if r < 0 then (none, s1) else setUp W h o t s1) := by
  unfold init_; rw [ha]; dsimp only; split
  · rfl
  · rename_i hr; rw [ht hr]; dsimp only; rw [new_law]; unfold setUp; rw [bind_app]
    generalize fresh W h t s1 = c; rcases c with ⟨_ | d, s⟩
    · rfl
    · dsimp only; rw [bind_app]; unfold yes; generalize W.num _ s = c; rcases c with ⟨k, s⟩; dsimp only
      split
      · rfl
      · rw [tpflags_law]
theorem init_law (W : World O S) (h : O → Bool) (o t : O) (s : St O S) (ht : ∀ s1, Abstracts W o s (some (), s1) → s1.dataType = some t) :
    Loops (fun n => init_ W n h o s) (InitSays W h o t s) := by
  constructor
  · intro n r hr; dsimp only at hr
    rcases ha : abstracts_ W n o s with _ | ⟨k, s1⟩
    · unfold init_ at hr; rw [ha] at hr; exact absurd hr (by simp)
    obtain ⟨⟨u, s2⟩, h1, h2⟩ := (abstracts_law W o s).1 n _ ha
    cases u <;> cases h2
    · rw [init_eq W h o t s n _ _ ha (fun h => absurd (show (-1 : Int) < 0 by decide) h)] at hr
      exact .inl ⟨_, h1, (Option.some.inj hr).symm⟩
    · rw [init_eq W h o t s n _ _ ha (fun _ => ht _ h1)] at hr
      exact .inr ⟨_, h1, ht _ h1, (Option.some.inj hr).symm⟩
  · rintro r (⟨s1, h1, rfl⟩ | ⟨s1, h1, h2, rfl⟩)
    · obtain ⟨n, hn⟩ := (abstracts_law W o s).2 (-1, s1) ⟨_, h1, rfl⟩
      exact ⟨n, fun m hm => init_eq W h o t s m _ _ (hn m hm) (fun h => absurd (show (-1 : Int) < 0 by decide) h)⟩
    · obtain ⟨n, hn⟩ := (abstracts_law W o s).2 (0, s1) ⟨_, h1, rfl⟩
      exact ⟨n, fun m hm => init_eq W h o t s m _ _ (hn m hm) (fun _ => h2)⟩

theorem register_law (W : World O S) (o c : O) (s : St O S) : register_ W o c s = enter W o c s := by
  unfold register_ enter; cases W.isType c
  · rfl
  simp only [Bool.not_true, Bool.false_eq_true, ite_false, ite_true, bind_app, yes]
  generalize W.num (.isSubclass c o) s = k; rcases k with ⟨r, s⟩
  rcases Int.lt_trichotomy r 0 with h | h | h
  · simp [h, show ¬ r > 0 by omega]
  · subst h; simp only [Int.lt_irrefl, gt_iff_lt, ite_false, decide_false, Bool.false_eq_true, bind_app, yes]
    generalize W.num (.isSubclass o c) s = k; rcases k with ⟨r, s⟩
    rcases Int.lt_trichotomy r 0 with h | h | h
    · simp [h, show ¬ r > 0 by omega]
    · subst h; simp only [Int.lt_irrefl, gt_iff_lt, ite_false, decide_false, Bool.false_eq_true, bind_app]
      rw [impl_law]; generalize theImpl W o s = k; rcases k with ⟨_ | i, s⟩
      · rfl
      dsimp only; rw [putIn_eq]; generalize add_ W i .registry c s = k; rcases k with ⟨r, s⟩
      unfold sign; dsimp only; split
      · rfl
      · dsimp only [change_app]; cases W.isType o
        · rfl
        · simp only [ite_true, bind_app, change_app, increment_]; by_cases hc : W.collection o s.rest = 0 <;> simp [hc] <;> rfl
    · simp [h, show ¬ r < 0 by omega, raise, St.fail, bind_app]
  · simp [h, show ¬ r < 0 by omega, pure_app]

theorem instancecheck_law (W : World O S) (o x : O) (s : St O S) : instancecheck_ W o x s = ofInstance W o x s := by
  unfold instancecheck_ ofInstance; rw [impl_law, bind_app]; generalize theImpl W o s = k; rcases k with ⟨_ | i, s⟩
  · rfl
  dsimp only; rw [bind_app]; unfold classOf; rw [bind_app]; unfold found
  have key : ∀ c (s : St O S), (let (incache, s) := inSet_ W i .cache c s
      if incache < 0 then (none, s)
      else if incache > 0 then (some W.pyTrue, s)
      else
        let subtype := W.typeOf x s.rest
        if subtype = c then
          let check (s : St O S) := W.ptr (.call o "__subclasscheck__" c) s
          if version_ i s = counter_ s then
            let (incache, s) := inSet_ W i .negative c s
            if incache < 0 then (none, s)
            else if incache > 0 then (some W.pyFalse, s)
            else check s
          else check s
        else match W.ptr (.call o "__subclasscheck__" c) s with
          | (none, s) => (none, s)
          | (some result, s) =>
            let (t, s) := W.num (.isTrue result) s
            if t = -1 then (none, s)
            else if t = 0 then W.ptr (.call o "__subclasscheck__" subtype) s
            else (some result, s)) = (do
      if ← within W i .cache c then return W.pyTrue
      let type ← read fun s => W.typeOf x s.rest
      if type = c then
        if (← read fun s => decide ((s.dataOf i).version = s.counter)) then
          if ← within W i .negative c then return W.pyFalse
        W.ptr (.call o "__subclasscheck__" c)
      else
        let result ← W.ptr (.call o "__subclasscheck__" c)
        let t ← fun s => match W.num (.isTrue result) s with | (t, s) => if t = -1 then (none, s) else (some (decide (t ≠ 0)), s)
        if t then return result
        W.ptr (.call o "__subclasscheck__" type) : M O S O) s := by
    intro c s
    rw [bind_app, within_eq]; generalize inSet_ W i .cache c s = k; rcases k with ⟨r, s⟩
    unfold sign; dsimp only
    rcases Int.lt_trichotomy r 0 with h | h | h
    · rw [if_pos h, if_pos h]
    · subst h; simp only [Int.lt_irrefl, gt_iff_lt, ite_false, decide_false, Bool.false_eq_true, bind_app, read_app, ite_app]
      split
      · simp only [version_, counter_, decide_eq_true_eq]; by_cases hv : (s.dataOf i).version = s.counter
        · simp only [hv, ite_true]; (try simp only [bind_app])
          rw [within_eq]; generalize inSet_ W i .negative c s = k; rcases k with ⟨r, s⟩
          unfold sign; dsimp only
          rcases Int.lt_trichotomy r 0 with h | h | h
          · rw [if_pos h, if_pos h]
          · subst h; simp
          · simp [h, show ¬ r < 0 by omega, pure_app]
        · simp only [hv, ite_false]
      · generalize W.ptr _ s = k; rcases k with ⟨_ | y, s⟩
        · rfl
        · dsimp only; generalize W.num _ s = k; rcases k with ⟨t, s⟩; dsimp only
          by_cases h1 : t = -1
          · simp [h1]
          · by_cases h2 : t = 0 <;> simp [h1, h2, pure_app]
    · simp [h, show ¬ r < 0 by omega, pure_app]
  generalize W.look _ s = k; rcases k with ⟨_ | _ | c, s⟩
  · rfl
  · exact key _ s
  · exact key c s

theorem remember_eq (W : World O S) (i c : O) (b : Bool) (s : St O S) : remember W i (if b then .cache else .negative) c (if b then W.pyTrue else W.pyFalse) s = kept W i c b s := by
  unfold remember kept; rw [bind_app, putIn_eq]; generalize add_ W i _ c s = k; rcases k with ⟨r, s⟩; unfold sign; dsimp only; split <;> rfl
theorem remember_true (W : World O S) (i c : O) (s : St O S) : remember W i .cache c W.pyTrue s = kept W i c true s := remember_eq W i c true s
theorem remember_false (W : World O S) (i c : O) (s : St O S) : remember W i .negative c W.pyFalse s = kept W i c false s := remember_eq W i c false s

/-- The int and *result for an answer -/
def code : Option (Option O) × St O S → (Int × Option O) × St O S
  | (none, s) => ((-1, none), s) | (some none, s) => ((0, none), s) | (some (some a), s) => ((1, some a), s)
theorem registered_eq (W : World O S) (i c : O) : ∀ (l : List O) (s : St O S), registered W i c l s = code (ofRegistered W i c l s)
  | [], _ => rfl
  | w :: l, s => by
    unfold registered ofRegistered; rw [bind_app]; unfold found; generalize W.look _ s = k; rcases k with ⟨_ | _ | x, s⟩
    · rfl
    · exact registered_eq W i c l s
    · dsimp only; rw [bind_app]; unfold yes; generalize W.num _ s = k; rcases k with ⟨r, s⟩; dsimp only
      rcases Int.lt_trichotomy r 0 with h | h | h
      · rw [if_pos h, if_pos h]; rfl
      · subst h; simp only [Int.lt_irrefl, gt_iff_lt, ite_false, decide_false, Bool.false_eq_true]; exact registered_eq W i c l s
      · rw [if_neg (show ¬ r < 0 by omega), if_pos h, if_neg (show ¬ r < 0 by omega), decide_eq_true h]; (try dsimp only); rw [if_pos rfl, bind_app]; unfold kept; rw [bind_app, putIn_eq, if_pos rfl]
        generalize add_ W i _ c s = k; rcases k with ⟨r, s⟩; unfold sign; dsimp only; split <;> rfl
theorem checkRegistry_eq (W : World O S) (i c : O) (s : St O S) : checkRegistry_ W i c s = code (viaRegistry W i c s) := by
  unfold checkRegistry_ viaRegistry; rw [bind_app, within_eq]; generalize inSet_ W i .registry c s = k; rcases k with ⟨r, s⟩; unfold sign; dsimp only
  rcases Int.lt_trichotomy r 0 with h | h | h
  · rw [if_pos h, if_pos h]; rfl
  · subst h; simp only [Int.lt_irrefl, gt_iff_lt, ite_false, decide_false, Bool.false_eq_true, bind_app, read_app]
    cases (s.dataOf i).registry with
    | none => rfl
    | some g => dsimp only; rw [bind_app]; generalize W.ptr _ s = k; rcases k with ⟨_ | y, s⟩
                · rfl
                · exact registered_eq W i c _ s
  · rw [if_neg (show ¬ r < 0 by omega), if_pos h, if_neg (show ¬ r < 0 by omega), decide_eq_true h]; rfl

theorem slow_eq (W : World O S) (n : Nat) (i o c : O) (s : St O S) : slow W n i o c s = match asked W o c i s with
    | (none, s) => some (none, s)
    | (some (.inl a), s) => some (some a, s)
    | (some (.inr l), s) => below W i c l n 0 s := by
  unfold slow asked; rw [bind_app]; generalize W.ptr _ s = k; rcases k with ⟨_ | ok, s⟩
  · rfl
  dsimp only; rw [remember_true, remember_false]
  split
  · rw [bind_app]; generalize kept W i c true s = k; rcases k with ⟨_ | a, s⟩ <;> rfl
  split
  · rw [bind_app]; generalize kept W i c false s = k; rcases k with ⟨_ | a, s⟩ <;> rfl
  by_cases hn : ok = W.notImplemented
  · rw [if_neg (fun h => h hn), if_pos hn, bind_app, read_app]; dsimp only
    cases W.isSubtype c o s.rest
    · simp only [Bool.false_eq_true, ite_false, bind_app]; rw [checkRegistry_eq]
      generalize viaRegistry W i c s = k; rcases k with ⟨_ | _ | a, s⟩
      · rfl
      · simp only [code, ne_eq, not_true_eq_false, ite_false, bind_app]; generalize W.ptr _ s = k; rcases k with ⟨_ | l, s⟩
        · rfl
        · dsimp only; cases W.isList l <;> rfl
      · rfl
    · simp only [ite_true, bind_app]; generalize kept W i c true s = k; rcases k with ⟨_ | a, s⟩ <;> rfl
  · rw [if_pos hn, if_neg hn]; rfl
theorem sub_eq (W : World O S) (n : Nat) (o c : O) (s : St O S) : subclasscheck_ W n o c s = match cached W o c s with
    | (none, s) => some (none, s)
    | (some (.inl a), s) => some (some a, s)
    | (some (.inr i), s) => slow W n i o c s := by
  unfold subclasscheck_ cached; cases W.isType c
  · rfl
  simp only [Bool.not_true, Bool.false_eq_true, ite_false, ite_true, bind_app]
  rw [impl_law]; generalize theImpl W o s = k; rcases k with ⟨_ | i, s⟩
  · rfl
  dsimp only; rw [within_eq]; generalize inSet_ W i .cache c s = k; rcases k with ⟨r, s⟩; unfold sign; dsimp only
  rcases Int.lt_trichotomy r 0 with h | h | h
  · rw [if_pos h, if_pos h]
  · subst h; simp only [Int.lt_irrefl, gt_iff_lt, ite_false, decide_false, Bool.false_eq_true, bind_app, read_app, version_, counter_, decide_eq_true_eq]
    by_cases hv : (s.dataOf i).version < s.counter
    · rw [if_pos hv, if_pos hv]; simp only [bind_app, read_app, empty_eq]
      generalize s.counter = now
      generalize clearOr W _ s = k; rcases k with ⟨_ | _, s⟩ <;> rfl
    · rw [if_neg hv, if_neg hv]; simp only [bind_app]; rw [within_eq]; generalize inSet_ W i .negative c s = k; rcases k with ⟨r, s⟩; unfold sign; dsimp only
      rcases Int.lt_trichotomy r 0 with h | h | h
      · rw [if_pos h, if_pos h]
      · subst h; rfl
      · rw [if_neg (show ¬ r < 0 by omega), if_pos h, if_neg (show ¬ r < 0 by omega), decide_eq_true h]; rfl
  · rw [if_neg (show ¬ r < 0 by omega), if_pos h, if_neg (show ¬ r < 0 by omega), decide_eq_true h]; rfl

theorem below_step (W : World O S) (i c l : O) (n k : Nat) (s : St O S) : below W i c l (n + 1) k s =
    if k < W.size l s.rest then (match oneBelow W c l k s with | (none, s) => some (none, s) | (some true, s) => some (kept W i c true s) | (some false, s) => below W i c l n (k + 1) s) else some (kept W i c false s) := by
  rw [below]; split
  · unfold oneBelow; rw [bind_app]; generalize W.ptr _ s = k; rcases k with ⟨_ | x, s⟩
    · rfl
    · dsimp only; unfold yes; generalize W.num _ s = k; rcases k with ⟨r, s⟩; dsimp only
      rcases Int.lt_trichotomy r 0 with h | h | h
      · rw [if_neg (by omega), if_pos h, if_pos h]
      · subst h; rfl
      · rw [if_pos h, if_neg (by omega), decide_eq_true h, remember_true]
  · rw [remember_false]
theorem below_sound {W : World O S} {i c l : O} : ∀ {n k s r}, below W i c l n k s = some r → Below W i c l k s r := by
  intro n; induction n with
  | zero => intro k s r h; exact absurd h (by simp [below])
  | succ n ih =>
    intro k s r h; rw [below_step] at h; split at h
    · rename_i hk
      rcases hc : oneBelow W c l k s with ⟨_ | _ | _, s1⟩ <;> rw [hc] at h <;> dsimp only at h
      · cases h; exact .fails hk hc
      · exact .more hk hc (ih h)
      · cases h; exact .yes hk hc
    · rename_i hk; cases h; exact .no hk
theorem below_ends {W : World O S} {i c l : O} {k s r} (h : Below W i c l k s r) : Ends (fun n => below W i c l n k s) r := by
  induction h with
  | no h => exact .now fun n => by rw [below_step, if_neg h]
  | fails h hc => exact .now fun n => by rw [below_step, if_pos h, hc]
  | yes h hc => exact .now fun n => by rw [below_step, if_pos h, hc]
  | more h hc _ ih => exact ih.step fun n => by rw [below_step, if_pos h, hc]
theorem subclasscheck_law (W : World O S) (o c : O) (s : St O S) : Loops (fun n => subclasscheck_ W n o c s) (SubclassSays W o c s) := by
  have e : (fun n => subclasscheck_ W n o c s) = fun n => match cached W o c s with
    | (none, s) => some (none, s)
    | (some (.inl a), s) => some (some a, s)
    | (some (.inr i), s) => slow W n i o c s := funext fun n => sub_eq W n o c s
  rw [e]; unfold SubclassSays; generalize cached W o c s = k; rcases k with ⟨_ | a | i, s⟩
  · exact ⟨fun n r h => (Option.some.inj h).symm, fun r h => h ▸ .now fun _ => rfl⟩
  · exact ⟨fun n r h => (Option.some.inj h).symm, fun r h => h ▸ .now fun _ => rfl⟩
  · simp only [slow_eq]; generalize asked W o c i s = k; rcases k with ⟨_ | a | l, s⟩
    · exact ⟨fun n r h => (Option.some.inj h).symm, fun r h => h ▸ .now fun _ => rfl⟩
    · exact ⟨fun n r h => (Option.some.inj h).symm, fun r h => h ▸ .now fun _ => rfl⟩
    · exact ⟨fun n r h => below_sound h, fun r h => below_ends h⟩

/-- The functions of Modules/_abc.c obey the laws -/
theorem law : Law (fns : Fns O S) where
  moduleState _ _ := rfl
  counter _ := rfl
  increment _ := rfl
  version _ _ := rfl
  setVersion _ _ _ := rfl
  new := new_law
  impl := impl_law
  inSet W i f x s := by rw [within_eq]; exact signed _
  destroy W w r s := by
    rw [show (fns : Fns O S).destroy = destroy_ from rfl]
    unfold destroy_; cases W.alive w s.rest
    · rfl
    · dsimp only; generalize W.num _ s = k; rcases k with ⟨n, s⟩; dsimp only; split <;> rfl
  add W i f x s := by rw [putIn_eq]; exact signed _
  resetRegistry := resetRegistry_law
  resetCaches := resetCaches_law
  dump W b o s := by
    rw [show (fns : Fns O S).dump = dump_ from rfl]
    unfold dump_; rw [impl_law]; generalize theImpl W o s = k; rcases k with ⟨_ | i, s⟩
    · rfl
    · cases b
      · exact ⟨_, _, _, _, _, _, rfl, rfl, rfl, rfl⟩
      · exact ⟨_, _, _, _, _, _, rfl, rfl, rfl, rfl⟩
  abstracts := abstracts_law
  init := init_law
  register := register_law
  instancecheck := instancecheck_law
  checkRegistry W i c s := by
    rw [show (fns : Fns O S).checkRegistry = checkRegistry_ from rfl]
    rw [checkRegistry_eq]; generalize viaRegistry W i c s = k; rcases k with ⟨_ | _ | a, s⟩ <;> rfl
  subclasscheck := subclasscheck_law
  token _ _ := rfl
  pyInit _ _ := rfl
  exec W m s := by
    rw [show (fns : Fns O S).exec = exec_ from rfl]
    unfold exec_; generalize W.ptr (.typeSpec m) { s with counter := 0 } = k; rcases k with ⟨_ | t, s⟩ <;> rfl

end PyLean.CoreLibs.Abq
