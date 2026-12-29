import PyLean.TextLibs.Ut.Nums

/-! Lib/unittest/case.py, CPython 3.15.2: what the models of this directory share. The frame is that of Pdb/Out.lean: each call of the outside is written down with its arguments, may give or raise anything, and may change the attributes. `getattr` is the reading of an attribute of another object, `()` the call of an object, `bool` the question for the truth of an object that is known by identity only. -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-! ### Lists, new objects, and names that are not there -/
/-- `cons` and `nil` are a tuple, or a list whose kind plays no part. A list that must not be taken for a tuple is `listV`: a dict has pairs in it, so this is no dict. -/
def listV (l : List V) : V := .dict (.dict (V.list l))
/-- A list or a dict that is made by the function itself, with what is in it. It is named by the moment: how many calls were made before, and which one it is of those made since then. So no two that are made one after the other have one name, and none that was there before has it. -/
def newV (s : S) (k : Nat) (v : V) : V := .dict (V.list [.int s.log.length, .int k, v])
def newM (k : Nat) (v : V) : M V := fun _ s => (.ok (newV s k v), s)
theorem newM_run (k v) (w : World) (s) : newM k v w s = (.ok (newV s k v), s) := rfl
/-- A bytes or bytearray object b with the bytes t in it. It is a value of its own: no list, tuple or dict looks so. -/
def rawV (b : String) (t : T) : V := .dict (.cons (.meth (cs b)) (.cons (.str t) .nil))
/-- What is in such an object, as a value; in bytes there is none. -/
def inner : V → V | .dict (.cons (.meth b) _) => .meth b | .dict (.cons (.int _) (.cons (.int _) (.cons v .nil))) => v | .dict (.dict l) => l | v => v
/-- The object d with v in it: it stays the same object. -/
def refill (d v : V) : V := match d with | .dict (.cons (.int i) (.cons (.int k) (.cons _ .nil))) => .dict (.cons (.int i) (.cons (.int k) (.cons v .nil))) | .dict (.dict _) => .dict (.dict v) | _ => v
/-- What the list or dict n holds is now v; n is the same object as before. -/
def _root_.PyLean.TextLibs.Pdb.Out.S.putIn (s : S) (n : T) (v : V) : S := s.put [(n, match s.attrs n with | some d => refill d v | none => v)]
def setIn (n : String) (v : V) : M Unit := fun _ s => (.ok (), s.putIn (cs n) v)
theorem setIn_run (n v) (w : World) (s) : setIn n v w s = (.ok (), s.putIn (cs n) v) := rfl
/-- The members of a list -/
def listU (v : V) : M (List V) := match (inner v).members with | some l => return l | none => raise badShape
/-- The value under the name n; e is the exception when there is none. -/
def heldM (n : String) (e : X) : M V := fun _ s => match s.attrs (cs n) with | some v => (.ok v, s) | none => (.error e, s)
def Held {β : Type} (s : S) (n : String) (e : X) (y : R β) (K : V → Prop) : Prop := (s.attrs (cs n) = none → y = (.error e, s)) ∧ ∀ v, s.attrs (cs n) = some v → K v
theorem held_iff {β : Type} {s : S} {n e} {y : R β} {K} {k : V → S → R β} {w} (h : ∀ v, K v ↔ y = k v s) : Held s n e y K ↔ y = Then (heldM n e w s) k := by
  unfold Held heldM
  cases hs : s.attrs (cs n) with
  | none => exact ⟨fun l => l.1 rfl, fun l => ⟨fun _ => l, fun _ q => by cases q⟩⟩
  | some v => exact ⟨fun l => (h v).1 (l.2 v rfl), fun l => ⟨fun q => (by cases q), fun _ q => by cases q; exact (h v).2 l⟩⟩
/-- An attribute that a class does not have -/
def noClassAttr (c : T) (n : String) : X := builtinX "AttributeError" [] (cs "type object '" ++ cut100 c ++ cs "' has no attribute '" ++ cs n ++ cs "'")
/-- `bool(v)` of a value: a tuple with a member is true, whatever this is; bytes are true when there are any, and a float when it is no zero (a nan is true). -/
def _root_.PyLean.TextLibs.Pdb.Out.V.tru : V → Bool
  | .cons _ _ => true
  | .dict (.dict l) => decide (l ≠ .nil)
  | .dict (.cons (.meth _) (.cons (.str t) .nil)) => decide (t ≠ [])
  | .dict (.cons (.meth b) (.cons (.int n) .nil)) => if b = cs "float" then !(Binary64.F64.ofBits n.toNat).isZero else true
  | .dict (.cons (.int _) (.cons (.int _) (.cons v .nil))) => decide (v ≠ .nil ∧ v ≠ .dict .nil)
  | v => v.truth
theorem fltV_tru (x : Binary64.F64) : (fltV x).tru = !x.isZero := by
  have h := fltOf_fltV x; unfold fltOf fltV at h; simp only [if_true, Option.some.injEq] at h
  show (if cs "float" = cs "float" then !(Binary64.F64.ofBits (x.bits : Int).toNat).isZero else true) = _; rw [if_pos rfl, h]

/-- `bool(v)`: an object is asked. -/
def truthM : V → M Bool
  | .obj n => do return (← call "bool" [.obj n]).tru
  | v => return v.tru
def Truth {β : Type} (v : V) (w : World) (s : S) (y : R β) (K : Bool → S → Prop) : Prop := match v with
  | .obj n => On (w.ask "bool" [.obj n] s) y fun b s => K b.tru s
  | v => K v.tru s
theorem truth_iff {β : Type} {v w s} {y : R β} {K} {k : Bool → S → R β} (h : ∀ b s, K b s ↔ y = k b s) : Truth v w s y K ↔ y = Then (truthM v w s) k := by
  cases v with
  | obj n => show On (w.ask "bool" [.obj n] s) y (fun b s => K b.tru s) ↔ y = Then ((do return (← call "bool" [.obj n]).tru : M Bool) w s) k; rw [bind_run, then_then]; exact on_iff fun _ _ => h _ _
  | _ => exact h _ _
/-- `f(*args, **kw)` for a value f -/
def notCallable (f : V) : X := typeX (cs "'" ++ (typeName f ++ cs "' object is not callable"))
def callV (f : V) (args : List V := []) (kw : Names := []) : M V := if plain f = true then raise (notCallable f) else call "()" (f :: args) kw
def Called {β : Type} (f : V) (args : List V) (kw : Names) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop := (plain f = true → y = (.error (notCallable f), s)) ∧ (¬plain f = true → On (w.ask "()" (f :: args) s kw) y K)
theorem called_iff {β : Type} {f a kw w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : Called f a kw w s y K ↔ y = Then (callV f a kw w s) k := by
  unfold Called callV; rw [ite_run, then_ite]; exact if_iff Iff.rfl (on_iff h)
/-- `o.n = v`: None, a bool, an int and a text have no room for it; another object is asked. -/
def noSetOf (o : V) (n : String) : X := builtinX "AttributeError" [] (cs "'" ++ (typeName o ++ (cs "' object has no attribute '" ++ (cs n ++ cs "' and no __dict__ for setting new attributes"))))
def setV (o : V) (n : String) (v : V) : M V := if plain o = true then raise (noSetOf o n) else call "setattr" [o, st n, v]
def Put {β : Type} (o : V) (n : String) (v : V) (w : World) (s : S) (y : R β) (K : S → Prop) : Prop := (plain o = true → y = (.error (noSetOf o n), s)) ∧ (¬plain o = true → On (w.ask "setattr" [o, .str (cs n), v] s) y fun _ s => K s)
theorem put_iff {β : Type} {o n v w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K s ↔ y = k v s) : Put o n v w s y K ↔ y = Then (setV o n v w s) k := by
  unfold Put setV; rw [ite_run, then_ite]; exact if_iff Iff.rfl (on_iff h)
theorem then_else {α β γ : Type} (r : R α) (c) (g : X → S → R β) (k : α → S → R β) (l : β → S → R γ) : Then (Else r c g k) l = Else r c (fun e s => Then (g e s) l) fun a s => Then (k a s) l := by
  unfold Else; rcases r with ⟨e | a, s⟩
  · simp only; split <;> rfl
  · rfl
/-- `getattr(o, n, d)` -/
def getOr (o : V) (n : String) (d : V) : M V := if plain o = true then return d else tryX (readA o n) ["AttributeError"] fun _ => return d
def GetOr {β : Type} (o : V) (n : String) (d : V) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop := (plain o = true → K d s) ∧ (¬plain o = true → Or (w.ask "getattr" [o, .str (cs n)] s) ["AttributeError"] y (fun _ s => K d s) K)
theorem getOr_iff {β : Type} {o n d w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : GetOr o n d w s y K ↔ y = Then (getOr o n d w s) k := by
  unfold GetOr getOr; rw [ite_run, then_ite, try_run, then_else]; exact if_iff (h _ _) (or_iff (fun _ _ => h _ _) h)
/-- `hasattr(o, n)` -/
def hasM (o : V) (n : String) : M Bool := if plain o = true then return false else tryX (do let _ ← readA o n; return true) ["AttributeError"] fun _ => return false
def Has {β : Type} (o : V) (n : String) (w : World) (s : S) (y : R β) (K : Bool → S → Prop) : Prop := (plain o = true → K false s) ∧ (¬plain o = true → Or (w.ask "getattr" [o, .str (cs n)] s) ["AttributeError"] y (fun _ s => K false s) fun _ s => K true s)
theorem has_iff {β : Type} {o n w s} {y : R β} {K} {k : Bool → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : Has o n w s y K ↔ y = Then (hasM o n w s) k := by
  have e : tryX (do let _ ← readA o n; return true : M Bool) ["AttributeError"] (fun _ => return false) w s = Else (readA o n w s) ["AttributeError"] (fun _ s => (.ok false, s)) fun _ s => (.ok true, s) := by
    rw [try_run, bind_run]; unfold Else; rcases readA o n w s with ⟨_ | _, _⟩ <;> rfl
  unfold Has hasM; rw [ite_run, then_ite, e, then_else]; exact if_iff (h _ _) (or_iff (fun _ _ => h _ _) fun _ _ => h _ _)
/-- An exception as a value that is known as an object too: n is its number, so two with one class and one text are two values. No list, tuple or dict looks so. -/
def excV (n : Nat) (e : X) : V := .dict (V.list [.int n, V.list (e.mro.map .str), .str e.text])
/-- An exception that a call gives as its answer, as `excObj` or `excV` writes it down -/
def asX (v : V) : Option X := match (match v with | .dict (.cons (.int _) (.cons m (.cons (.str t) .nil))) => some [m, .str t] | v => v.members) with
  | some [m, .str t] => (m.members).bind fun l => (l.mapM fun v : V => match v with | .str n => some n | _ => Option.none).map (⟨·, t⟩)
  | _ => none
/-- `raise v` -/
def raiseV {α : Type} (v : V) : M α := match asX v with | some e => raise e | none => raise badShape
def Raised {β : Type} (v : V) (s : S) (y : R β) : Prop := (∀ e, asX v = some e → y = (.error e, s)) ∧ (asX v = none → y = (.error badShape, s))
theorem raised_iff {β : Type} {v w s} {y : R β} : Raised v s y ↔ y = raiseV v w s := by
  unfold Raised raiseV; cases asX v with
  | none => exact ⟨fun l => l.2 rfl, fun l => ⟨fun _ q => (by cases q), fun _ => l⟩⟩
  | some e => exact ⟨fun l => l.1 e rfl, fun l => ⟨fun _ q => (by cases q; exact l), fun q => by cases q⟩⟩
/-- A cleanup as it is kept: the function, the arguments by place and those by name -/
def triple (f : V) (args : List V) (kw : Names) : V := V.list [f, V.list args, dictV kw]
def callOf (v : V) : Option (V × List V × Names) := match v.members with | some [f, a, k] => (a.members).bind fun a => (namesOf k).map fun k => (f, a, k) | _ => none
/-- `function, args, kwargs = v; function(*args, **kwargs)` -/
def runTriple (v : V) : M V := match callOf v with | some (f, a, k) => callV f a k | none => raise badShape
/-- What a run of it gives, with nothing behind it -/
def TripleAt (v : V) (w : World) (s : S) (x : R V) : Prop := (∀ f a k, callOf v = some (f, a, k) → Called f a k w s x fun r s => x = (.ok r, s)) ∧ (callOf v = none → x = (.error badShape, s))
theorem triple_iff {v w s x} : TripleAt v w s x ↔ x = runTriple v w s := by
  unfold TripleAt runTriple; cases callOf v with
  | none => exact ⟨fun l => l.2 rfl, fun l => ⟨fun _ _ _ q => (by cases q), fun _ => l⟩⟩
  | some c => obtain ⟨f, a, k⟩ := c; exact ⟨fun l => by have := (called_iff (k := fun v s => (.ok v, s)) fun _ _ => Iff.rfl).1 (l.1 _ _ _ rfl); rwa [then_pure] at this,
      fun l => ⟨fun _ _ _ q => (by cases q; exact (called_iff (k := fun v s => (.ok v, s)) fun _ _ => Iff.rfl).2 (by rw [then_pure]; exact l)), fun q => by cases q⟩⟩
/-- What P says is one result, and Q is said of it. -/
theorem one_iff {α : Type} {P Q : α → Prop} {c : α} (h : ∀ x, P x ↔ x = c) : (∀ x, P x → Q x) ↔ Q c := ⟨fun l => l c ((h c).2 rfl), fun l x q => by rw [(h x).1 q]; exact l⟩
theorem last_cases {α : Type} {l : List α} {A : Prop} {B : List α → α → Prop} : ((l = [] → A) ∧ ∀ i x, l = i ++ [x] → B i x) ↔ (match l.getLast? with | none => A | some x => B l.dropLast x) := by
  rcases List.eq_nil_or_concat l with rfl | ⟨i, x, rfl⟩
  · exact ⟨fun l => l.1 rfl, fun l => ⟨fun _ => l, fun i x h => by cases i <;> cases h⟩⟩
  · rw [List.concat_eq_append]; simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or, List.dropLast_concat]
    exact ⟨fun l => l.2 i x rfl, fun l => ⟨fun h => (by cases i <;> cases h), fun i' x' h => (by obtain ⟨rfl, h2⟩ := List.append_inj' h rfl; cases h2; exact l)⟩⟩

/-! ### Loops that Python code may keep going: a run with a bound for its steps, and what the runs without a bound are -/
def loopM {σ α : Type} (step : σ → M (σ ⊕ α)) : Nat → σ → World → S → Option (R α)
  | 0, _, _, _ => none
  | n + 1, a, w, s => match step a w s with
    | (.error e, s) => some (.error e, s)
    | (.ok (.inr r), s) => some (.ok r, s)
    | (.ok (.inl b), s) => loopM step n b w s
/-- At says of one turn what it gives: an exception, the end with an answer, or the next turn. -/
inductive Runs {σ α : Type} (At : σ → S → R (σ ⊕ α) → Prop) : σ → S → R α → Prop
  | fails {a s e s'} : At a s (.error e, s') → Runs At a s (.error e, s')
  | ends {a s r s'} : At a s (.ok (.inr r), s') → Runs At a s (.ok r, s')
  | goes {a s b s' y} : At a s (.ok (.inl b), s') → Runs At b s' y → Runs At a s y
/-- What p gives is what a run gives, and each run that ends is found with some bound. -/
def LoopLaw {σ α : Type} (At : World → σ → S → R (σ ⊕ α) → Prop) (p : Nat → σ → World → S → Option (R α)) : Prop := ∀ w a s y, (∀ n, p n a w s = some y → Runs (At w) a s y) ∧ (Runs (At w) a s y → ∃ n, p n a w s = some y)
theorem loop_law {σ α : Type} {At : World → σ → S → R (σ ⊕ α) → Prop} {step : σ → M (σ ⊕ α)} (h : ∀ w a s x, At w a s x ↔ x = step a w s) : LoopLaw At (loopM step) := by
  refine fun w a s y => ⟨fun n => ?_, fun r => ?_⟩
  · induction n generalizing a s with
    | zero => intro q; cases q
    | succ n ih =>
      intro q; unfold loopM at q
      have hx := (h w a s (step a w s)).2 rfl
      rcases hs : step a w s with ⟨e | b | r, s'⟩ <;> rw [hs] at q hx
      · cases q; exact .fails hx
      · exact .goes hx (ih _ _ q)
      · cases q; exact .ends hx
  · induction r with
    | fails q => exact ⟨1, by unfold loopM; rw [← (h _ _ _ _).1 q]⟩
    | ends q => exact ⟨1, by unfold loopM; rw [← (h _ _ _ _).1 q]⟩
    | goes q _ ih => obtain ⟨n, hn⟩ := ih; exact ⟨n + 1, by unfold loopM; rw [← (h _ _ _ _).1 q]; exact hn⟩
/-- The same for the runs that begin with a: p is the function itself. -/
def LoopFrom {σ α : Type} (At : World → σ → S → R (σ ⊕ α) → Prop) (a : σ) (p : Nat → World → S → Option (R α)) : Prop := ∀ w s y, (∀ n, p n w s = some y → Runs (At w) a s y) ∧ (Runs (At w) a s y → ∃ n, p n w s = some y)
theorem loop_from {σ α : Type} {At : World → σ → S → R (σ ⊕ α) → Prop} {step : σ → M (σ ⊕ α)} (h : ∀ w a s x, At w a s x ↔ x = step a w s) (a : σ) : LoopFrom At a fun n => loopM step n a := fun w s y => loop_law h w a s y
theorem runs_one {σ α : Type} {At : σ → S → R (σ ⊕ α) → Prop} (h : ∀ a s x y, At a s x → At a s y → x = y) {a s} {y : R α} (r : Runs At a s y) : ∀ {z}, Runs At a s z → y = z := by
  induction r with
  | fails q => intro z r; cases r with
    | fails p => exact by cases h _ _ _ _ q p; rfl
    | ends p => cases h _ _ _ _ q p
    | goes p _ => cases h _ _ _ _ q p
  | ends q => intro z r; cases r with
    | fails p => cases h _ _ _ _ q p
    | ends p => exact by cases h _ _ _ _ q p; rfl
    | goes p _ => cases h _ _ _ _ q p
  | goes q _ ih => intro z r; cases r with
    | fails p => cases h _ _ _ _ q p
    | ends p => cases h _ _ _ _ q p
    | goes p r => cases h _ _ _ _ q p; exact ih r
def seen {α : Type} (ns : List String) (r : Option (R α)) := r.map (look ns)
theorem loop_wrong {σ α : Type} [DecidableEq α] {At : World → σ → S → R (σ ⊕ α) → Prop} {step : σ → M (σ ⊕ α)} (h : ∀ w a s x, At w a s x ↔ x = step a w s) {p : Nat → σ → World → S → Option (R α)} (ns n a w s)
    (d : (seen ns (p n a w s)).isSome = true ∧ (seen ns (loopM step n a w s)).isSome = true ∧ seen ns (p n a w s) ≠ seen ns (loopM step n a w s)) : ¬LoopFrom At a (fun n => p n a) := fun L => by
  obtain ⟨h1, h2, h3⟩ := d
  cases hp : p n a w s with
  | none => rw [hp] at h1; cases h1
  | some y => cases hm : loopM step n a w s with
    | none => rw [hm] at h2; cases h2
    | some z =>
      have := runs_one (fun a s x y p q => ((h w a s x).1 p).trans ((h w a s y).1 q).symm) ((L w s y).1 n hp) ((loop_law h w a s z).1 n hm)
      exact h3 (by rw [hp, hm, this])

/-- One step of a proof that a law leaves one result -/
macro "ut1" : tactic => `(tactic| first
  | with_reducible exact Iff.rfl
  | with_reducible exact raised_iff
  | with_reducible refine get_iff fun _ => ?_
  | with_reducible refine field_iff fun _ => ?_
  | with_reducible refine held_iff fun _ => ?_
  | with_reducible refine readP_iff fun _ _ => ?_
  | with_reducible refine called_iff fun _ _ => ?_
  | with_reducible refine put_iff fun _ _ => ?_
  | with_reducible refine truth_iff fun _ _ => ?_
  | with_reducible refine getOr_iff fun _ _ => ?_
  | with_reducible refine has_iff fun _ _ => ?_
  | with_reducible refine compared_iff fun _ _ => ?_
  | with_reducible refine shown_iff fun _ _ => ?_
  | with_reducible refine str_iff fun _ _ => ?_
  | with_reducible refine repr_iff fun _ _ => ?_
  | with_reducible refine isText_iff fun _ => ?_
  | with_reducible refine if_iff ?_ ?_
  | with_reducible refine on_iff fun _ _ => ?_
  | with_reducible refine or_iff (fun _ _ => ?_) fun _ _ => ?_
  | exact Iff.rfl
  | refine if_iff ?_ ?_
  | refine on_iff fun _ _ => ?_)
macro "ut" : tactic => `(tactic| (simp only [bind_run, ite_run, ask_run, set_run, setIn_run, newM_run, puts, pure_run, raise_run, try_run, then_then, then_ite, then_else, then_ok, then_error, st, cls, me]; repeat' ut1))
end PyLean.TextLibs.Pdb.Out.Dt.Ut
