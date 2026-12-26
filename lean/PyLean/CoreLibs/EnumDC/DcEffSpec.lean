import PyLean.CoreLibs.EnumDC.DcEff

/-!
What the bodies of `DcEff.lean` do, on every path and for any objects.

Each statement `XIs f` follows the outcome `r` of `f` from operation to operation: `Then (op s) r fun a s => ...` says that
an exception of the operation is `r`, with the state it left, and that after a value `a` the rest holds in the state it
left. No operation is assumed to succeed, to be free of effects, or to answer the same twice. For each statement
`x_unique` shows that the mirror is the only function that satisfies it.
-/

namespace PyLean.CoreLibs.EnumDC.Eff

open PyLean PyLean.CoreLibs.Functools.Eff

section
variable {σ α β γ : Type}

/-- The next step reads `o.a` with an `AttributeError` let through (`hasattr`, `getattr` with a default): the rest `k` gets
the value or `none`, and any other exception is the outcome `R`. -/
def AttrThen (W : DWorld σ) (m : EM σ Ref) (s : σ) (R : Py β × σ) (k : Option Ref → σ → Prop) : Prop :=
  (∀ v s1, m s = (.ok v, s1) → k (some v) s1) ∧
  (∀ e s1, m s = (.error e, s1) → (W.isAttr e = true → k none s1) ∧ (W.isAttr e = false → R = (.error e, s1)))

/-- The next step is a loop over the list `xs`: one pass `step` for each, in order, each in the state the one before left; the
first exception is the outcome `R`; after the last pass the rest `k` holds. -/
def FoldThen (step : β → α → EM σ β) (R : Py γ × σ) (k : β → σ → Prop) : List α → β → σ → Prop
  | [], b, s => k b s
  | x :: xs, b, s => Then (step b x s) R fun b s => FoldThen step R k xs b s

/-- The next step is a loop over the iterator `it`: `next`, then a pass over what it gave, and so on; the first exception of
either is the outcome `R`; at the end of the iterator the rest `k` holds. After `fuel` items the outcome is `modelFuel`. -/
def PullThen (W : DWorld σ) (it : Ref) (step : β → Ref → EM σ β) (R : Py γ × σ) (k : β → σ → Prop) : Nat → β → σ → Prop
  | 0, _, s => R = (.error .modelFuel, s)
  | n + 1, b, s => Then (W.next it s) R fun x s =>
      (x = none → k b s) ∧ ∀ v, x = some v → Then (step b v s) R fun b s => PullThen W it step R k n b s

theorem attr_hasE {W : DWorld σ} {o : Ref} {a : String} {f : Bool → EM σ β} {s : σ} {R : Py β × σ}
    {k : Option Ref → σ → Prop} (hR : R = (hasE W o a >>= f) s)
    (h : ∀ v s', R = f v.isSome s' → k v s') : AttrThen W (W.getattr o a) s R k := by
  subst hR
  refine ⟨fun v s1 h1 => h _ s1 ?_, fun e s1 h1 => ⟨fun he => h _ s1 ?_, fun he => ?_⟩⟩
  · simp only [hasE, tryE_run, bind_run, h1, pure_run, Option.isSome_some]
  · simp only [hasE, tryE_run, bind_run, h1, pure_run, he, if_true, Option.isSome_none]
  · simp only [hasE, tryE_run, bind_run, h1, pure_run, he, Bool.false_eq_true, if_false]

theorem attr_tryD {W : DWorld σ} {m : EM σ Ref} {d : Ref} {f : Ref → EM σ β} {s : σ} {R : Py β × σ}
    {k : Option Ref → σ → Prop} (hR : R = (tryE m W.isAttr (pure d) >>= f) s)
    (h : ∀ v s', R = f (v.getD d) s' → k v s') : AttrThen W m s R k := by
  subst hR
  refine ⟨fun v s1 h1 => h _ s1 ?_, fun e s1 h1 => ⟨fun he => h _ s1 ?_, fun he => ?_⟩⟩
  · simp only [tryE_run, bind_run, h1, Option.getD_some]
  · simp only [tryE_run, bind_run, h1, pure_run, he, if_true, Option.getD_none]
  · simp only [tryE_run, bind_run, h1, he, Bool.false_eq_true, if_false]

theorem attr_det {W : DWorld σ} {m : EM σ Ref} {s : σ} {R R' : Py β × σ} {k k' : Option Ref → σ → Prop}
    (h : AttrThen W m s R k) (h' : AttrThen W m s R' k') (hk : ∀ v s, k v s → k' v s → R = R') : R = R' := by
  rcases hm : m s with ⟨e | v, s1⟩
  · cases he : W.isAttr e
    · exact ((h.2 e s1 hm).2 he).trans ((h'.2 e s1 hm).2 he).symm
    · exact hk none s1 ((h.2 e s1 hm).1 he) ((h'.2 e s1 hm).1 he)
  · exact hk (some v) s1 (h.1 v s1 hm) (h'.1 v s1 hm)

theorem fold_then {step : β → α → EM σ β} {f : β → EM σ γ} {R : Py γ × σ} {k : β → σ → Prop}
    (h : ∀ b s, R = f b s → k b s) : ∀ (xs : List α) (b : β) (s : σ), R = (foldE step xs b >>= f) s →
      FoldThen step R k xs b s
  | [], b, s, hR => h b s hR
  | x :: xs, b, s, hR => by
    have hR : R = (step b x >>= fun b => foldE step xs b >>= f) s := by
      rw [hR]; simp only [foldE, bind_run]; rcases step b x s with ⟨_ | _, _⟩ <;> rfl
    exact then_run hR fun b s _ hR => fold_then h xs b s hR

theorem fold_det {step : β → α → EM σ β} {R R' : Py γ × σ} {k k' : β → σ → Prop} (hk : ∀ b s, k b s → k' b s → R = R') :
    ∀ (xs : List α) (b : β) (s : σ), FoldThen step R k xs b s → FoldThen step R' k' xs b s → R = R'
  | [], b, s, h, h' => hk b s h h'
  | _ :: xs, _, _, h, h' => then_det h h' fun b s _ h h' => fold_det hk xs b s h h'

theorem pull_then {W : DWorld σ} {it : Ref} {step : β → Ref → EM σ β} {f : β → EM σ γ} {R : Py γ × σ} {k : β → σ → Prop}
    (h : ∀ b s, R = f b s → k b s) : ∀ (n : Nat) (b : β) (s : σ), R = (pullE W it step n b >>= f) s →
      PullThen W it step R k n b s
  | 0, b, s, hR => hR
  | n + 1, b, s, hR => by
    have hR : R = (W.next it >>= fun x => (match x with
        | none => pure b
        | some x => do pullE W it step n (← step b x)) >>= f) s := by
      rw [hR]; simp only [pullE, bind_run]; rcases W.next it s with ⟨_ | _, _⟩ <;> rfl
    refine then_run hR fun x s _ hR => ⟨fun hx => ?_, fun v hx => ?_⟩
    · subst hx; exact h b s hR
    · subst hx
      have hR : R = (step b v >>= fun b => pullE W it step n b >>= f) s := by
        rw [hR]; simp only [bind_run]; rcases step b v s with ⟨_ | _, _⟩ <;> rfl
      exact then_run hR fun b s _ hR => pull_then h n b s hR

theorem pull_det {W : DWorld σ} {it : Ref} {step : β → Ref → EM σ β} {R R' : Py γ × σ} {k k' : β → σ → Prop}
    (hk : ∀ b s, k b s → k' b s → R = R') :
    ∀ (n : Nat) (b : β) (s : σ), PullThen W it step R k n b s → PullThen W it step R' k' n b s → R = R'
  | 0, _, _, h, h' => h.trans h'.symm
  | n + 1, b, s, h, h' => then_det h h' fun x s _ h h' => by
    rcases x with _ | v
    · exact hk b s (h.1 rfl) (h'.1 rfl)
    · exact then_det (h.2 v rfl) (h'.2 v rfl) fun b s _ h h' => pull_det hk n b s h h'

theorem bind_assoc' (m : EM σ α) (f : α → EM σ β) (g : β → EM σ γ) (s : σ) :
    ((m >>= f) >>= g) s = (m >>= fun a => f a >>= g) s := by
  simp only [bind_run]; rcases m s with ⟨_ | _, _⟩ <;> rfl

/-- A program whose last step is `m`. -/
theorem last_run {m : EM σ α} {s : σ} {R : Py α × σ} (hR : R = m s) : R = (m >>= pure) s := by
  rw [hR, bind_run]; rcases m s with ⟨_ | _, _⟩ <;> rfl

theorem pure_bind' (a : α) (f : α → EM σ β) (s : σ) : ((pure a : EM σ α) >>= f) s = f a s := rfl
theorem raise_bind (e : PyExc) (f : α → EM σ β) (s : σ) : ((raise e : EM σ α) >>= f) s = (.error e, s) := rfl
theorem ite_bind (c : Prop) [Decidable c] (a b : EM σ α) (f : α → EM σ β) (s : σ) :
    ((if c then a else b) >>= f) s = if c then (a >>= f) s else (b >>= f) s := by split <;> rfl

end

set_option hygiene false in
/-- Bring the next operation of `hR` to the front. -/
macro "norm" : tactic => `(tactic| ((try dsimp only at hR); (try simp only [bind_assoc', pure_bind', raise_bind, ite_bind, ite_run, raise_run, pure_run,
  Bool.false_eq_true, if_true, if_false, reduceIte, ne_eq, not_true, not_false_eq_true] at hR)))

set_option hygiene false in
/-- One operation of a proof that the mirror satisfies a statement. -/
macro "op" : tactic => `(tactic| (refine then_run hR ?_; clear hR; intro a s _ hR; norm))

set_option hygiene false in
/-- One operation of a proof that two functions with the same statement are equal. -/
macro "det" : tactic => `(tactic| (refine then_det h h' ?_; clear h h'; intro a s _ h h'))

set_option hygiene false in
/-- Both answers of a test, in a statement `(c → ...) ∧ (¬c → ...)`. -/
macro "both" : tactic => `(tactic| (refine ⟨fun hc => ?_, fun hc => ?_⟩ <;> simp only [hc] at hR <;> norm))

/-- `(c → A) ∧ (¬c → B)`. -/
theorem both_det {c : Prop} {A B A' B' : Prop} {P : Prop} (h : (c → A) ∧ (¬c → B)) (h' : (c → A') ∧ (¬c → B'))
    (h1 : A → A' → P) (h2 : B → B' → P) : P := by
  by_cases hc : c
  · exact h1 (h.1 hc) (h'.1 hc)
  · exact h2 (h.2 hc) (h'.2 hc)

theorem both_det' {c : Prop} {A B A' B' : Prop} {P : Prop} (h : (¬c → A) ∧ (c → B)) (h' : (¬c → A') ∧ (c → B'))
    (h1 : A → A' → P) (h2 : B → B' → P) : P := both_det ⟨h.2, h.1⟩ ⟨h'.2, h'.1⟩ h2 h1

set_option hygiene false in
/-- Compare two outcomes operation by operation. -/
macro "dets" : tactic => `(tactic| repeat' first
  | exact h.trans h'.symm
  | det
  | (refine both_det h h' ?_ ?_ <;> clear h h' <;> intro h h')
  | (refine both_det' h h' ?_ ?_ <;> clear h h' <;> intro h h'))

set_option hygiene false in
/-- The last operation of a body, whose value is the result. -/
macro "opl" : tactic => `(tactic| (refine then_run (last_run hR) ?_; clear hR; intro a s _ hR; norm))

set_option hygiene false in
/-- Run the operations and tests up to the end of a straight-line body. -/
macro "run" : tactic => `(tactic| repeat' first | exact hR | op | both | opl)

variable {σ α β : Type}

/-! ### `field` -/

/-- `field(**kw)`: a `default` and a `default_factory` that are both objects other than `MISSING` are a `ValueError`; otherwise
the result is what `Field(default, default_factory, init, repr, hash, compare, metadata, kw_only, doc)` gives, each argument
the object that was passed, or its default when it was not: `MISSING`, `MISSING`, `True`, `True`, `None`, `True`, `None`,
`MISSING`, `None`. -/
def FieldIs (f : {σ : Type} → DWorld σ → List (String × Ref) → EM σ Ref) : Prop :=
  ∀ (σ : Type) (W : DWorld σ) (kw : List (String × Ref)) (s : σ),
    let r := f W kw s
    let missing := W.glob "MISSING"
    let arg (name : String) (dflt : Ref) : Ref := match kw.lookup name with
      | some v => v
      | none => dflt
    (arg "default" missing ≠ missing ∧ arg "default_factory" missing ≠ missing →
      r = (.error (.valueError "cannot specify both default and default_factory"), s)) ∧
    (¬(arg "default" missing ≠ missing ∧ arg "default_factory" missing ≠ missing) →
      r = W.call (W.glob "Field") [arg "default" missing, arg "default_factory" missing, arg "init" (W.bool true),
        arg "repr" (W.bool true), arg "hash" W.none, arg "compare" (W.bool true), arg "metadata" W.none,
        arg "kw_only" missing, arg "doc" W.none] [] s)

def FieldBody : Prop := FieldIs fun {_} W kw => fieldE W kw

theorem kwArg_eq (kw : List (String × Ref)) (n : String) (d : Ref) : (match kw.lookup n with
    | some v => v
    | none => d) = kwArg kw n d := by
  unfold kwArg; cases kw.lookup n <;> rfl

theorem fieldBody_proven : FieldBody := by
  intro σ W kw s
  simp only [kwArg_eq]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · simp only [fieldE, h, ne_eq, not_false_eq_true, and_self, if_true, raise_run]
  · simp only [fieldE, ne_eq] at h ⊢; rw [if_neg h]

theorem field_unique {f : {σ : Type} → DWorld σ → List (String × Ref) → EM σ Ref} (hf : FieldIs f) {σ : Type} (W : DWorld σ)
    (kw : List (String × Ref)) (s : σ) : f W kw s = fieldE W kw s :=
  both_det (hf σ W kw s) (fieldBody_proven σ W kw s) (fun h h' => h.trans h'.symm) (fun h h' => h.trans h'.symm)

/-! ### `_field_init` -/

/-- The end of `_field_init`, with `value` the object `v`, or not assigned: an `InitVar` gives `None`; else `f.name` is read
again, a missing `value` is an `UnboundLocalError`, and the line is an `object.__setattr__` call with the `repr` of the name for
a true `frozen`, a plain assignment otherwise. -/
def AssignThen (W : DWorld σ) (f frozen : Ref) (selfName : String) (r : Py (Option String) × σ) (v : Option Ref) (s : σ) :
    Prop :=
  Then (W.getattr f "_field_type" s) r fun t s =>
    (t = W.glob "_FIELD_INITVAR" → r = (.ok none, s)) ∧
    (¬t = W.glob "_FIELD_INITVAR" → Then (W.getattr f "name" s) r fun name s =>
      (v = none → r = (.error (.named "UnboundLocalError"
        "cannot access local variable 'value' where it is not associated with a value"), s)) ∧
      (∀ value, v = some value → Then (W.truth frozen s) r fun fr s =>
        (fr = true → Then (W.repr name s) r fun a s => Then (W.format value s) r fun b s =>
          r = (.ok (some ("  __dataclass_builtins_object__.__setattr__(" ++ selfName ++ "," ++ a ++ "," ++ b ++ ")")), s)) ∧
        (¬fr = true → Then (W.format name s) r fun a s => Then (W.format value s) r fun b s =>
          r = (.ok (some ("  " ++ selfName ++ "." ++ a ++ "=" ++ b)), s))))

/-- `globals[key] = f.a`, then the rest. -/
def StoreThen (W : DWorld σ) (globals : Ref) (key : String) (f : Ref) (a : String) (r : Py β × σ) (k : σ → Prop) (s : σ) :
    Prop :=
  Then (W.getattr f a s) r fun v s => Then (W.setitem globals (W.str key) v s) r fun _ s => k s

/-- `_field_init(f, frozen, globals, self_name, slots)`, whole: the name `__dataclass_dflt_<name>__` first; with a default
factory it is stored under that name, and the value is the conditional call (with `init`) or the call; without one, `init`
gives the parameter, the default stored when there is one; without `init` only a true `slots` and a default make a line, and
otherwise the result is `None`. Every `is MISSING` is a new read of the attribute, and identity. -/
def FieldInitIs (f : {σ : Type} → DWorld σ → Ref → Ref → Ref → String → Ref → EM σ (Option String)) : Prop :=
  ∀ (σ : Type) (W : DWorld σ) (fd frozen globals : Ref) (selfName : String) (slots : Ref) (s : σ),
    let r := f W fd frozen globals selfName slots s
    let missing := W.glob "MISSING"
    let done := AssignThen W fd frozen selfName r
    Then (W.getattr fd "name" s) r fun nm s => Then (W.format nm s) r fun n s =>
    let dflt := "__dataclass_dflt_" ++ n ++ "__"
    Then (W.getattr fd "default_factory" s) r fun df s =>
      (¬df = missing → Then (W.getattr fd "init" s) r fun i s => Then (W.truth i s) r fun b s =>
        (b = true → StoreThen W globals dflt fd "default_factory" r (fun s =>
          Then (W.getattr fd "name" s) r fun x s => Then (W.format x s) r fun a s =>
          Then (W.getattr fd "name" s) r fun y s => Then (W.format y s) r fun c s =>
          done (some (W.str (dflt ++ "() if " ++ a ++ " is __dataclass_HAS_DEFAULT_FACTORY__ else " ++ c))) s) s) ∧
        (¬b = true → StoreThen W globals dflt fd "default_factory" r (fun s => done (some (W.str (dflt ++ "()"))) s) s)) ∧
      (df = missing → Then (W.getattr fd "init" s) r fun i s => Then (W.truth i s) r fun b s =>
        (b = true → Then (W.getattr fd "default" s) r fun d s =>
          (d = missing → Then (W.getattr fd "name" s) r fun v s => done (some v) s) ∧
          (¬d = missing → Then (W.getattr fd "default" s) r fun d s =>
            (¬d = missing → StoreThen W globals dflt fd "default" r (fun s =>
              Then (W.getattr fd "name" s) r fun v s => done (some v) s) s) ∧
            (d = missing → done none s))) ∧
        (¬b = true → Then (W.truth slots s) r fun t s =>
          (t = true → Then (W.getattr fd "default" s) r fun d s =>
            (¬d = missing → StoreThen W globals dflt fd "default" r (fun s => done (some (W.str dflt)) s) s) ∧
            (d = missing → r = (.ok none, s))) ∧
          (¬t = true → r = (.ok none, s))))

def FieldInitBody : Prop := FieldInitIs fun {_} W f fr g n sl => fieldInitE W f fr g n sl

theorem assign_then {W : DWorld σ} {f frozen : Ref} {selfName : String} {R : Py (Option String) × σ} {s : σ}
    {v : Option Ref} (hR : R = assignLineE W f frozen selfName v s) : AssignThen W f frozen selfName R v s := by
  simp only [assignLineE, fieldAssignE] at hR
  op; both
  · exact hR
  · op
    rcases v with _ | v
    · exact ⟨fun _ => hR, fun _ h => nomatch h⟩
    · refine ⟨fun h => (nomatch h), fun w h => ?_⟩
      cases h
      norm
      run

theorem fieldInitBody_proven : FieldInitBody := by
  intro σ W f frozen g selfName slots s
  dsimp only
  generalize hR : fieldInitE W f frozen g selfName slots s = R
  replace hR := hR.symm
  simp only [fieldInitE, initValueE, fmtA, truthA, storeA] at hR
  norm; op; op; op
  refine ⟨fun hc => ?_, fun hc => ?_⟩ <;> simp only [hc] at hR <;> norm
  · op; op; both
    · op; op; op; op; op; op; exact assign_then hR
    · op; op; exact assign_then hR
  · op; op; both
    · op; both
      · op; exact assign_then hR
      · op
        refine ⟨fun hc => ?_, fun hc => ?_⟩ <;> simp only [hc] at hR <;> norm
        · op; op; op; exact assign_then hR
        · exact assign_then hR
    · op; both
      · op
        refine ⟨fun hc => ?_, fun hc => ?_⟩ <;> simp only [hc] at hR <;> norm
        · op; op; exact assign_then hR
        · exact hR
      · exact hR

theorem assign_det {W : DWorld σ} {f frozen : Ref} {n : String} {r r' : Py (Option String) × σ} {v : Option Ref} {s : σ}
    (h : AssignThen W f frozen n r v s) (h' : AssignThen W f frozen n r' v s) : r = r' := by
  unfold AssignThen at h h'
  det
  refine both_det h h' ?_ ?_ <;> clear h h' <;> intro h h'
  · exact h.trans h'.symm
  · det
    rcases v with _ | v
    · exact (h.1 rfl).trans (h'.1 rfl).symm
    · replace h := h.2 v rfl
      replace h' := h'.2 v rfl
      dets

theorem fieldInit_unique {f : {σ : Type} → DWorld σ → Ref → Ref → Ref → String → Ref → EM σ (Option String)}
    (hf : FieldInitIs f) {σ : Type} (W : DWorld σ) (fd fr g : Ref) (n : String) (sl : Ref) (s : σ) :
    f W fd fr g n sl s = fieldInitE W fd fr g n sl s := by
  have h := hf σ W fd fr g n sl s
  have h' := fieldInitBody_proven σ W fd fr g n sl s
  dsimp only [StoreThen] at h h'
  repeat' first
    | exact h.trans h'.symm
    | exact assign_det h h'
    | det
    | (refine both_det h h' ?_ ?_ <;> clear h h' <;> intro h h')
    | (refine both_det' h h' ?_ ?_ <;> clear h h' <;> intro h h')

/-! ### `_init_fn` -/

/-- One pass of the check for the order of the defaults: a field whose `init` is false changes nothing; one with a default
or a default factory (each compared with `MISSING` by identity, the factory read only after a missing default) is the new
`seen_default`; one with neither, after a `seen_default` that is true, is the `TypeError` with the `repr` of both names. -/
def CheckOrderIs (f : {σ : Type} → DWorld σ → Option Ref → Ref → EM σ (Option Ref)) : Prop :=
  ∀ (σ : Type) (W : DWorld σ) (seen : Option Ref) (fd : Ref) (s : σ),
    let r := f W seen fd s
    Then (W.getattr fd "init" s) r fun i s => Then (W.truth i s) r fun b s =>
      (¬b = true → r = (.ok seen, s)) ∧
      (b = true → Then (W.getattr fd "default" s) r fun d s =>
        (¬d = W.glob "MISSING" → r = (.ok (some fd), s)) ∧
        (d = W.glob "MISSING" → Then (W.getattr fd "default_factory" s) r fun df s =>
          (¬df = W.glob "MISSING" → r = (.ok (some fd), s)) ∧
          (df = W.glob "MISSING" →
            (seen = none → r = (.ok none, s)) ∧
            (∀ g, seen = some g → Then (W.truth g s) r fun t s =>
              (¬t = true → r = (.ok (some g), s)) ∧
              (t = true → Then (W.getattr fd "name" s) r fun x s => Then (W.repr x s) r fun a s =>
                Then (W.getattr g "name" s) r fun y s => Then (W.repr y s) r fun b s =>
                r = (.error (.typeError ("non-default argument " ++ a ++ " follows default argument " ++ b)), s))))))

/-- The text of a parameter: the name alone without a default; `=__dataclass_dflt_<name>__` after it for a default,
`=__dataclass_HAS_DEFAULT_FACTORY__` for a factory. An attribute that is `MISSING` when first read and not later leaves the
local `default` without a value. -/
def InitParamIs (f : {σ : Type} → DWorld σ → Ref → EM σ String) : Prop :=
  ∀ (σ : Type) (W : DWorld σ) (fd : Ref) (s : σ),
    let r := f W fd s
    let missing := W.glob "MISSING"
    let named (s : σ) (k : String → σ → Prop) : Prop :=
      Then (W.getattr fd "name" s) r fun x s => Then (W.format x s) r k
    let given (s : σ) : Prop := Then (W.getattr fd "default" s) r fun d s =>
      (¬d = missing → named s fun d s => named s fun n s => r = (.ok (n ++ "=__dataclass_dflt_" ++ d ++ "__"), s)) ∧
      (d = missing → Then (W.getattr fd "default_factory" s) r fun df s =>
        (¬df = missing → named s fun n s => r = (.ok (n ++ "=__dataclass_HAS_DEFAULT_FACTORY__"), s)) ∧
        (df = missing → named s fun _ s => r = (.error (.named "UnboundLocalError"
          "cannot access local variable 'default' where it is not associated with a value"), s)))
    Then (W.getattr fd "default" s) r fun d s =>
      (¬d = missing → given s) ∧
      (d = missing → Then (W.getattr fd "default_factory" s) r fun df s =>
        (df = missing → named s fun n s => r = (.ok n, s)) ∧ (¬df = missing → given s))

/-- The end of `_init_fn`, from the parameters on, with the annotated names, `locals` and the lines of the body. -/
def AddInitThen (W : DWorld σ) (std kwOnly : List Ref) (self : String) (builder : Ref) (r : Py Unit × σ) (ann : List Ref)
    (locals : Ref) (lines : List String) (s : σ) : Prop :=
  let build (ps : List String) (s : σ) : Prop :=
    Then (W.getattr builder "add_fn" s) r fun add s =>
    Then (W.make (.list ((self :: ps).map W.str)) s) r fun a s =>
    Then (W.make (.list ((if lines = [] then ["  pass"] else lines).map W.str)) s) r fun b s =>
    Then (W.make (.list ann) s) r fun c s =>
    Then (W.call add [W.str "__init__", a, b] [("locals", locals), ("return_type", W.none), ("annotation_fields", c)] s) r
      fun _ s => r = (.ok (), s)
  Then (mapE (initParamE W) std s) r fun ps s =>
    (kwOnly = [] → build ps s) ∧
    (¬kwOnly = [] → Then (mapE (initParamE W) kwOnly s) r fun qs s => build (ps ++ "*" :: qs) s)

/-- `_init_fn(...)`, whole. First the check, over the positional fields; a failure of it comes before anything else. Then the
names of the fields with a true `init`; the dict of the two fixed locals; the body lines of `_field_init`, called with that
dict, in the order of `fields`, those that are `None` skipped; with `has_post_init` the line that calls `__post_init__` on the
`InitVar` names, joined by commas (read in a generator, so a `StopIteration` is a `RuntimeError`); the parameters, the
keyword-only ones after a `*` that is there only when there are any; and one call
`func_builder.add_fn("__init__", [self_name, ...], lines, locals=..., return_type=None, annotation_fields=...)`, the lines
being `["  pass"]` when there is none. The result is `None`. -/
def InitFnIs (f : {σ : Type} → DWorld σ → List Ref → List Ref → List Ref → Ref → Bool → String → Ref → Ref → EM σ Unit) : Prop :=
  ∀ (σ : Type) (W : DWorld σ) (fields std kwOnly : List Ref) (frozen : Ref) (post : Bool) (self : String) (builder slots : Ref)
    (s : σ),
    let r := f W fields std kwOnly frozen post self builder slots s
    let call := AddInitThen W std kwOnly self builder r
    FoldThen (checkOrderE W) r (fun _ s =>
      FoldThen (initNameE W) r (fun ann s =>
        Then (W.make (.dict [("__dataclass_HAS_DEFAULT_FACTORY__", W.glob "_HAS_DEFAULT_FACTORY"),
          ("__dataclass_builtins_object__", W.glob "object")]) s) r fun locals s =>
        FoldThen (bodyLineE W frozen locals self slots) r (fun lines s =>
          (post = true → Then (inGen (foldE (initVarNameE W) fields []) s) r fun names s => Then (W.join names s) r fun p s =>
            call ann locals (lines ++ ["  " ++ self ++ ".__post_init__(" ++ p ++ ")"]) s) ∧
          (¬post = true → call ann locals lines s))
        fields [] s) fields [] s) std none s

/-- The three passes over `fields`: `if f.init: names.append(f.name)`; `if f._field_type is _FIELD_INITVAR: names.append(f.name)`;
and `line = _field_init(...); if line: lines.append(line)`. -/
def InitPassesAre (f1 f2 : {σ : Type} → DWorld σ → List Ref → Ref → EM σ (List Ref))
    (f3 : {σ : Type} → DWorld σ → Ref → Ref → String → Ref → List String → Ref → EM σ (List String)) : Prop :=
  ∀ (σ : Type) (W : DWorld σ) (acc : List Ref) (fd : Ref) (s : σ) (frozen locals : Ref) (self : String) (slots : Ref)
    (lines : List String),
    (let r := f1 W acc fd s
     Then (W.getattr fd "init" s) r fun i s => Then (W.truth i s) r fun b s =>
       (b = true → Then (W.getattr fd "name" s) r fun n s => r = (.ok (acc ++ [n]), s)) ∧
       (¬b = true → r = (.ok acc, s))) ∧
    (let r := f2 W acc fd s
     Then (W.getattr fd "_field_type" s) r fun t s =>
       (t = W.glob "_FIELD_INITVAR" → Then (W.getattr fd "name" s) r fun n s => r = (.ok (acc ++ [n]), s)) ∧
       (¬t = W.glob "_FIELD_INITVAR" → r = (.ok acc, s))) ∧
    (let r := f3 W frozen locals self slots lines fd s
     Then (fieldInitE W fd frozen locals self slots s) r fun l s =>
       (l = none ∨ l = some "" → r = (.ok lines, s)) ∧ (¬(l = none ∨ l = some "") → r = (.ok (lines ++ l.toList), s)))

def InitFnBody : Prop :=
  CheckOrderIs (fun {_} W seen f => checkOrderE W seen f) ∧
  InitParamIs (fun {_} W f => initParamE W f) ∧
  InitPassesAre (fun {_} W acc f => initNameE W acc f) (fun {_} W acc f => initVarNameE W acc f)
    (fun {_} W fr l n sl acc f => bodyLineE W fr l n sl acc f) ∧
  InitFnIs (fun {_} W fs std kw fr p n b sl => initFnE W fs std kw fr p n b sl)

theorem checkOrder_proven : CheckOrderIs (fun {_} W seen f => checkOrderE W seen f) := by
  intro σ W seen f s
  dsimp only
  generalize hR : checkOrderE W seen f s = R
  replace hR := hR.symm
  simp only [checkOrderE, noDefaultE, truthA, reprA] at hR
  norm; op; op
  rw [and_comm]
  both
  · op
    rw [and_comm]
    both
    · op
      rw [and_comm]
      both
      · simp only [decide_true, if_true] at hR
        norm
        rcases seen with _ | g
        · exact ⟨fun _ => hR, fun _ h => nomatch h⟩
        · refine ⟨fun h => (nomatch h), fun w h => ?_⟩
          cases h
          norm; op
          rw [and_comm]
          run
      · simp only [decide_false, Bool.false_eq_true, if_false] at hR
        exact hR
    · exact hR
  · exact hR

theorem initParam_proven : InitParamIs (fun {_} W f => initParamE W f) := by
  intro σ W f s
  dsimp only
  generalize hR : initParamE W f s = R
  replace hR := hR.symm
  simp only [initParamE, noDefaultE, fmtA] at hR
  norm; op
  have key : ∀ s, R = (W.getattr f "default" >>= fun __do_lift =>
      if ¬__do_lift = W.glob "MISSING" then do
        let d ← W.getattr f "name" >>= fun x => W.format x
        let n ← W.getattr f "name" >>= fun x => W.format x
        pure (n ++ "=__dataclass_dflt_" ++ d ++ "__")
      else do
        if ¬(← W.getattr f "default_factory") = W.glob "MISSING" then do
          let n ← W.getattr f "name" >>= fun x => W.format x
          pure (n ++ "=__dataclass_HAS_DEFAULT_FACTORY__")
        else do
          let _ ← W.getattr f "name" >>= fun x => W.format x
          raise (unboundMsg "default")) s →
      Then (W.getattr f "default" s) R fun d s =>
      (¬d = W.glob "MISSING" → Then (W.getattr f "name" s) R fun x s => Then (W.format x s) R fun d s =>
        Then (W.getattr f "name" s) R fun x s => Then (W.format x s) R fun n s =>
          R = (.ok (n ++ "=__dataclass_dflt_" ++ d ++ "__"), s)) ∧
      (d = W.glob "MISSING" → Then (W.getattr f "default_factory" s) R fun df s =>
        (¬df = W.glob "MISSING" → Then (W.getattr f "name" s) R fun x s => Then (W.format x s) R fun n s =>
          R = (.ok (n ++ "=__dataclass_HAS_DEFAULT_FACTORY__"), s)) ∧
        (df = W.glob "MISSING" → Then (W.getattr f "name" s) R fun x s => Then (W.format x s) R fun _ s =>
          R = (.error (.named "UnboundLocalError"
          "cannot access local variable 'default' where it is not associated with a value"), s))) := by
    clear hR
    intro s hR
    op; rw [and_comm]; both
    · op; rw [and_comm]; run
    · run
  rw [and_comm]
  both
  · op; both
    · simp only [decide_true, if_true] at hR
      clear key
      norm; run
    · simp only [decide_false, Bool.false_eq_true, if_false] at hR
      norm
      exact key _ (by simpa only [ne_eq] using hR)
  · exact key _ (by simpa only [ne_eq] using hR)

theorem initPasses_proven : InitPassesAre (fun {_} W acc f => initNameE W acc f) (fun {_} W acc f => initVarNameE W acc f)
    (fun {_} W fr l n sl acc f => bodyLineE W fr l n sl acc f) := by
  intro σ W acc f s fr locals n sl lines
  refine ⟨?_, ?_, ?_⟩ <;> dsimp only
  · generalize hR : initNameE W acc f s = R
    replace hR := hR.symm
    simp only [initNameE, truthA] at hR
    norm; run
  · generalize hR : initVarNameE W acc f s = R
    replace hR := hR.symm
    simp only [initVarNameE] at hR
    norm; run
  · generalize hR : bodyLineE W fr locals n sl lines f s = R
    replace hR := hR.symm
    simp only [bodyLineE] at hR
    norm; op
    rcases a with _ | l
    · exact ⟨fun _ => hR, fun h => absurd (.inl rfl) h⟩
    · by_cases hl : l = ""
      · subst hl; exact ⟨fun _ => hR, fun h => absurd (.inr rfl) h⟩
      · simp only [hl, if_false] at hR
        refine ⟨fun h => ?_, fun _ => hR⟩
        rcases h with h | h
        · exact nomatch h
        · exact absurd (Option.some.inj h) hl

theorem addInit_then {W : DWorld σ} {std kwOnly : List Ref} {self : String} {builder : Ref} {R : Py Unit × σ}
    {ann : List Ref} {locals : Ref} {lines : List String} {s : σ}
    (hR : R = addInitE W std kwOnly self builder ann locals lines s) :
    AddInitThen W std kwOnly self builder R ann locals lines s := by
  unfold AddInitThen
  simp only [addInitE, initParamsE] at hR
  dsimp only
  norm; op; both
  · repeat op
    exact hR
  · repeat op
    exact hR

theorem initFnBody_proven : InitFnBody := by
  refine ⟨checkOrder_proven, initParam_proven, initPasses_proven, ?_⟩
  intro σ W fields std kwOnly frozen post self builder slots s
  dsimp only
  generalize hR : initFnE W fields std kwOnly frozen post self builder slots s = R
  replace hR := hR.symm
  simp only [initFnE, postInitE] at hR
  refine fold_then ?_ _ _ _ hR
  clear hR; intro _ s hR
  refine fold_then ?_ _ _ _ hR
  clear hR; intro ann s hR
  op
  rename_i locals0
  refine fold_then ?_ _ _ _ hR
  clear hR; intro lines s hR
  norm
  both
  · op; op; exact addInit_then hR
  · exact addInit_then hR

theorem addInit_det {W : DWorld σ} {std kwOnly : List Ref} {self : String} {builder : Ref} {r r' : Py Unit × σ}
    {ann : List Ref} {locals : Ref} {lines : List String} {s : σ}
    (h : AddInitThen W std kwOnly self builder r ann locals lines s)
    (h' : AddInitThen W std kwOnly self builder r' ann locals lines s) : r = r' := by
  unfold AddInitThen at h h'
  dsimp only at h h'
  dets

theorem checkOrder_unique {f : {σ : Type} → DWorld σ → Option Ref → Ref → EM σ (Option Ref)} (hf : CheckOrderIs f) {σ : Type}
    (W : DWorld σ) (seen : Option Ref) (fd : Ref) (s : σ) : f W seen fd s = checkOrderE W seen fd s := by
  have h := hf σ W seen fd s
  have h' := checkOrder_proven σ W seen fd s
  dsimp only at h h'
  dets
  rcases seen with _ | g
  · exact (h.1 rfl).trans (h'.1 rfl).symm
  · replace h := h.2 g rfl
    replace h' := h'.2 g rfl
    dets

theorem initParam_unique {f : {σ : Type} → DWorld σ → Ref → EM σ String} (hf : InitParamIs f) {σ : Type}
    (W : DWorld σ) (fd : Ref) (s : σ) : f W fd s = initParamE W fd s := by
  have h := hf σ W fd s
  have h' := initParam_proven σ W fd s
  dsimp only at h h'
  dets

theorem initPasses_unique {f1 f2 : {σ : Type} → DWorld σ → List Ref → Ref → EM σ (List Ref)}
    {f3 : {σ : Type} → DWorld σ → Ref → Ref → String → Ref → List String → Ref → EM σ (List String)}
    (hf : InitPassesAre f1 f2 f3) {σ : Type} (W : DWorld σ) :
    (∀ acc fd s, f1 W acc fd s = initNameE W acc fd s) ∧ (∀ acc fd s, f2 W acc fd s = initVarNameE W acc fd s) ∧
    (∀ fr l n sl acc fd s, f3 W fr l n sl acc fd s = bodyLineE W fr l n sl acc fd s) := by
  refine ⟨fun acc fd s => ?_, fun acc fd s => ?_, fun fr l n sl acc fd s => ?_⟩
  · have h := (hf σ W acc fd s 0 0 "" 0 []).1
    have h' := (initPasses_proven σ W acc fd s 0 0 "" 0 []).1
    dsimp only at h h'
    dets
  · have h := (hf σ W acc fd s 0 0 "" 0 []).2.1
    have h' := (initPasses_proven σ W acc fd s 0 0 "" 0 []).2.1
    dsimp only at h h'
    dets
  · have h := (hf σ W [] fd s fr l n sl acc).2.2
    have h' := (initPasses_proven σ W [] fd s fr l n sl acc).2.2
    dsimp only at h h'
    dets

theorem initFn_unique {f : {σ : Type} → DWorld σ → List Ref → List Ref → List Ref → Ref → Bool → String → Ref → Ref → EM σ Unit}
    (hf : InitFnIs f) {σ : Type} (W : DWorld σ) (fs std kw : List Ref) (fr : Ref) (p : Bool) (n : String) (b sl : Ref) (s : σ) :
    f W fs std kw fr p n b sl s = initFnE W fs std kw fr p n b sl s := by
  refine fold_det ?_ _ _ _ (hf σ W fs std kw fr p n b sl s) (initFnBody_proven.2.2.2 σ W fs std kw fr p n b sl s)
  intro _ s h h'
  refine fold_det ?_ _ _ _ h h'
  intro ann s h h'
  det
  refine fold_det ?_ _ _ _ h h'
  intro lines s h h'
  refine both_det h h' ?_ ?_ <;> clear h h' <;> intro h h'
  · det; det; exact addInit_det h h'
  · exact addInit_det h h'

end PyLean.CoreLibs.EnumDC.Eff
