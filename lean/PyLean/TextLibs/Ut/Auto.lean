import PyLean.TextLibs.Ut.PatchEnter

/-! Lib/unittest/mock.py: create_autospec, _must_skip and _SpecState, with their laws -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-! ### _SpecState.__init__ (:2946-2953) -/
structure StateArgs where
  spec : V
  specSet : Option V := none
  parent : Option V := none
  name : Option V := none
  ids : Option V := none
  inst : Option V := none
def stateInit (o : V) (a : StateArgs) : M V := do
  let _ ← setV o "spec" a.spec; let _ ← setV o "ids" (dflt a.ids .none); let _ ← setV o "spec_set" (dflt a.specSet (.bool false)); let _ ← setV o "parent" (dflt a.parent .none)
  let _ ← setV o "instance" (dflt a.inst (.bool false)); let _ ← setV o "name" (dflt a.name .none); return .none
def StateInitAt (o : V) (a : StateArgs) (w : World) (s : S) (y : R V) : Prop := ∀ ss, Arg a.specSet (.bool false) ss → ∀ p, Arg a.parent .none p → ∀ n, Arg a.name .none n → ∀ i, Arg a.ids .none i → ∀ t, Arg a.inst (.bool false) t →
  Put o "spec" a.spec w s y fun s => Put o "ids" i w s y fun s => Put o "spec_set" ss w s y fun s => Put o "parent" p w s y fun s => Put o "instance" t w s y fun s => Put o "name" n w s y fun s => y = (.ok .none, s)
theorem stateInit_iff {o a w s y} : StateInitAt o a w s y ↔ y = stateInit o a w s := by
  unfold StateInitAt stateInit; rw [one_iff fun _ => arg_iff, one_iff fun _ => arg_iff, one_iff fun _ => arg_iff, one_iff fun _ => arg_iff, one_iff fun _ => arg_iff]; simp only [bind_run, pure_run]
  exact put_iff fun _ _ => put_iff fun _ _ => put_iff fun _ _ => put_iff fun _ _ => put_iff fun _ _ => put_iff fun _ _ => Iff.rfl

/-! ### _must_skip (:2916-2941) -/
/-- FunctionTypes -/
def funcTypes : V := V.list [cls "function", cls "method"]
def skipIn (entry isType : V) : List V → M V
  | [] => return isType
  | k :: l => do
    let r ← meth (← readP k "__dict__") "get" [entry, defaultV]
    if r = defaultV then skipIn entry isType l
    else if (← isA "isinstance" [r, V.list [cls "staticmethod", cls "classmethod"]]) = true then return .bool false
    else if (← isA "isinstance" [r, funcTypes]) = true then return isType else return .bool false
def SkipIn (entry isType : V) (w : World) (y : R V) : List V → S → Prop
  | [], s => y = (.ok isType, s)
  | k :: l, s => ReadP k "__dict__" w s y fun d s => Meth d "get" [entry, .meth (cs "DEFAULT")] w s y fun r s => (r = .meth (cs "DEFAULT") → SkipIn entry isType w y l s) ∧ (¬r = .meth (cs "DEFAULT") →
    IsA "isinstance" [r, .cons (.meth (cs "staticmethod")) (.cons (.meth (cs "classmethod")) .nil)] w s y fun b s => (b = true → y = (.ok (.bool false), s)) ∧ (¬b = true →
      IsA "isinstance" [r, .cons (.meth (cs "function")) (.cons (.meth (cs "method")) .nil)] w s y fun b s => (b = true → y = (.ok isType, s)) ∧ (¬b = true → y = (.ok (.bool false), s))))
theorem skipIn_iff {e t w y} : ∀ {l s}, SkipIn e t w y l s ↔ y = skipIn e t l w s
  | [], _ => Iff.rfl
  | k :: l, _ => by unfold SkipIn skipIn; simp only [bind_run, ite_run, pure_run]; exact readP_iff fun _ _ => meth_iff fun _ _ => if_iff skipIn_iff (isA_iff fun _ _ => if_iff Iff.rfl (isA_iff fun _ _ => if_iff Iff.rfl Iff.rfl))
/-- `type(v).__name__`, where a list is no dict -/
def kindName : V → T | .dict (.dict _) => cs "list" | v => typeName v
instance strDec (v : V) : Decidable (∃ u, v = .str u) := match v with | .str u => .isTrue ⟨u, rfl⟩ | .none | .bool _ | .int _ | .obj _ | .meth _ | .nil | .cons _ _ | .dict _ => .isFalse fun ⟨_, h⟩ => by cases h
/-- `a in b`, where another object than a text in a text is a TypeError -/
def inAny (a b : V) : M Bool := do if (∃ u, b = .str u) ∧ ¬∃ t, a = .str t then raise (typeX (cs "'in <string>' requires string as left operand, not " ++ kindName a)) else inM a b
def InAny (a b : V) (w : World) (s : S) (y : R V) (K : Bool → S → Prop) : Prop := (((∃ u, b = .str u) ∧ ¬∃ t, a = .str t) → y = (.error (typeX (cs "'in <string>' requires string as left operand, not " ++ kindName a)), s)) ∧
  (¬((∃ u, b = .str u) ∧ ¬∃ t, a = .str t) → InAt a b w s y K)
theorem inAny_iff {a b w s y K} {k : Bool → S → R V} (h : ∀ v s, K v s ↔ y = k v s) : InAny a b w s y K ↔ y = Then (inAny a b w s) k := by
  unfold InAny inAny; rw [ite_run, then_ite]; exact if_iff Iff.rfl (in_iff h)
/-- `entry in getattr(spec, '__dict__', {})` -/
def inOwn (spec entry : V) : M Bool := do
  match (← tryX (do return some (← call "getattr" [spec, st "__dict__"])) ["AttributeError"] fun _ => return none) with
  | some d => inAny entry d
  | none => match badKey entry with | some n => raise (keyX n) | none => return false
def InOwn (spec entry : V) (w : World) (s : S) (y : R V) (K : Bool → S → Prop) : Prop := Or (w.ask "getattr" [spec, .str (cs "__dict__")] s) ["AttributeError"] y
  (fun _ s => (∀ n, badKey entry = some n → y = (.error (typeX (cs "cannot use '" ++ (n ++ (cs "' as a dict key (unhashable type: '" ++ (n ++ cs "')"))))), s)) ∧ (badKey entry = none → K false s)) fun d s => InAny entry d w s y K
theorem inOwn_iff {o e w s y K} {k : Bool → S → R V} (h : ∀ v s, K v s ↔ y = k v s) : InOwn o e w s y K ↔ y = Then (inOwn o e w s) k := by
  have e1 : tryX (do return some (← call "getattr" [o, st "__dict__"]) : M (Option V)) ["AttributeError"] (fun _ => return none) w s = Else (w.ask "getattr" [o, .str (cs "__dict__")] s) ["AttributeError"] (fun _ s => (.ok none, s)) fun v s => (.ok (some v), s) := by
    rw [try_run, bind_run]; show Else (Then (w.ask "getattr" [o, .str (cs "__dict__")] s) _) _ _ _ = _; unfold Else; rcases w.ask "getattr" [o, .str (cs "__dict__")] s with ⟨_ | _, _⟩ <;> rfl
  unfold InOwn inOwn; rw [bind_run, e1, then_else, then_else]
  refine or_iff (fun _ _ => ?_) fun _ _ => inAny_iff h
  rw [opt_iff]; cases badKey e with
  | none => exact h _ _
  | some n => exact Iff.rfl
def skipFrom (c entry isType : V) : M V := do skipIn entry isType (← iterM (← readP c "__mro__"))
def mustSkip (spec entry isType : V) : M V := do
  if (← isA "isinstance" [spec, cls "type"]) = false then do
    if (← inOwn spec entry) = true then return .bool false else skipFrom (← call "getattr" [spec, st "__class__"]) entry isType
  else skipFrom spec entry isType
def MustSkipAt (spec entry isType : V) (w : World) (s : S) (y : R V) : Prop :=
  let From : V → S → Prop := fun c s => ReadP c "__mro__" w s y fun m s => Iter m w s y fun l s => SkipIn entry isType w y l s
  IsA "isinstance" [spec, .meth (cs "type")] w s y fun b s => (b = false → InOwn spec entry w s y fun b s => (b = true → y = (.ok (.bool false), s)) ∧ (¬b = true → On (w.ask "getattr" [spec, .str (cs "__class__")] s) y From)) ∧ (¬b = false → From spec s)
theorem mustSkip_iff {o e t w s y} : MustSkipAt o e t w s y ↔ y = mustSkip o e t w s := by
  unfold MustSkipAt mustSkip skipFrom; simp only [bind_run, ite_run, pure_run]
  exact isA_iff fun _ _ => if_iff (inOwn_iff fun _ _ => if_iff Iff.rfl (on_iff fun _ _ => readP_iff fun _ _ => iter_iff fun _ _ => skipIn_iff)) (readP_iff fun _ _ => iter_iff fun _ _ => skipIn_iff)

/-! ### create_autospec (:2752-2913) -/
structure AutoArgs where
  spec : V
  specSet : Option V := none
  inst : Option V := none
  parent : Option V := none
  name : Option V := none
  unsafe_ : Option V := none
  kw : Names := []
def lookIn (l : Names) (n : String) : Option V := (l.find? fun p => p.1 = cs n).map (·.2)
def dropName (l : Names) (n : String) : Names := l.filter fun p => p.1 ≠ cs n
def joinKw (a b : Names) : Names := b.foldl (fun l p => putName p.1 p.2 l) a
/-- a and b are both true; b is not looked at when a is false. -/
def bothV (a b : V) : M Bool := do if (← truthM a) = true then truthM b else return false
def BothV {β : Type} (a b : V) (w : World) (s : S) (y : R β) (K : Bool → S → Prop) : Prop := Truth a w s y fun x s => (x = true → Truth b w s y K) ∧ (¬x = true → K false s)
theorem bothV_iff {β : Type} {a b w s} {y : R β} {K} {k : Bool → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : BothV a b w s y K ↔ y = Then (bothV a b w s) k := by
  unfold BothV bothV; simp only [bind_run, ite_run, then_then, then_ite, pure_run, then_ok]; exact truth_iff fun _ _ => if_iff (truth_iff h) (h _ _)
/-- `(f.name, f.type) for f in dataclass_fields` -/
def fieldPairs : List V → M (List (T × Option V)) | [] => return [] | f :: l => do let n ← keyText' (← readP f "name"); let t ← readP f "type"; let r ← fieldPairs l; return (n, some t) :: r
where keyText' (v : V) : M T := match v with | .str t => return t | _ => raise badShape
def fieldNames : List V → M (List V) | [] => return [] | f :: l => do let n ← readP f "name"; let r ← fieldNames l; return n :: r
def TextOf {β : Type} (v : V) (s : S) (y : R β) (K : T → Prop) : Prop := (∀ t, v = .str t → K t) ∧ ((∀ t, v ≠ .str t) → y = (.error badShape, s))
theorem textOf_iff {β : Type} {v w s} {y : R β} {K} {k : T → S → R β} (h : ∀ t, K t ↔ y = k t s) : TextOf v s y K ↔ y = Then (fieldPairs.keyText' v w s) k := by
  refine (text_iff (n := v) (b := fun _ => (.error badShape, s)) h Iff.rfl).trans ?_; unfold fieldPairs.keyText'; cases v <;> rfl
def FieldPairs {β : Type} (w : World) (y : R β) : List V → List (T × Option V) → S → (List (T × Option V) → S → Prop) → Prop
  | [], r, s, K => K r s
  | f :: l, r, s, K => ReadP f "name" w s y fun n s => TextOf n s y fun n => ReadP f "type" w s y fun t s => FieldPairs w y l (r ++ [(n, some t)]) s K
theorem fieldPairs_iff {β : Type} {w} {y : R β} {K} {k : List (T × Option V) → S → R β} : ∀ {l r s}, (∀ v s, K v s ↔ y = k v s) → (FieldPairs w y l r s K ↔ y = Then (fieldPairs l w s) fun v s => k (r ++ v) s)
  | [], r, _, h => by unfold FieldPairs fieldPairs; rw [pure_run, then_ok, List.append_nil]; exact h _ _
  | f :: l, r, _, h => by
    unfold FieldPairs fieldPairs; simp only [bind_run, then_then, pure_run, then_ok]
    exact readP_iff fun _ _ => textOf_iff fun _ => readP_iff fun _ _ => (fieldPairs_iff h).trans (by simp only [List.append_assoc, List.cons_append, List.nil_append])
def FieldNames {β : Type} (w : World) (y : R β) : List V → List V → S → (List V → S → Prop) → Prop
  | [], r, s, K => K r s
  | f :: l, r, s, K => ReadP f "name" w s y fun n s => FieldNames w y l (r ++ [n]) s K
theorem fieldNames_iff {β : Type} {w} {y : R β} {K} {k : List V → S → R β} : ∀ {l r s}, (∀ v s, K v s ↔ y = k v s) → (FieldNames w y l r s K ↔ y = Then (fieldNames l w s) fun v s => k (r ++ v) s)
  | [], r, _, h => by unfold FieldNames fieldNames; rw [pure_run, then_ok, List.append_nil]; exact h _ _
  | f :: l, r, _, h => by
    unfold FieldNames fieldNames; simp only [bind_run, then_then, pure_run, then_ok]
    exact readP_iff fun _ _ => (fieldNames_iff h).trans (by simp only [List.append_assoc, List.cons_append, List.nil_append])
/-- `o._mock_children[c] = v`; whether c can be a key is for the dict to say. -/
def keepIn (o : V) (c v : V) : M V := do let d ← readP o "_mock_children"; if plain d = true then raise (noSetX d c) else call "[]=" [d, c, v]
def KeepIn {β : Type} (o c v : V) (w : World) (s : S) (y : R β) (K : S → Prop) : Prop := ReadP o "_mock_children" w s y fun d s => (plain d = true → y = (.error (noSetX d c), s)) ∧ (¬plain d = true → On (w.ask "[]=" [d, c, v] s) y fun _ s => K s)
theorem keepIn_iff {β : Type} {o c v w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K s ↔ y = k v s) : KeepIn o c v w s y K ↔ y = Then (keepIn o c v w s) k := by
  unfold KeepIn keepIn; simp only [bind_run, ite_run, then_then, then_ite]
  exact readP_iff fun _ _ => if_iff Iff.rfl (on_iff fun _ _ => h _ _)
/-- What the loop needs of the call -/
structure Kid where
  spec : V
  specSet : V
  inst : V
  isType : V
  wrapped : V
  mock : V
def newKid (c : Kid) (n : T) (original : V) (kw : Names) (parent : V) : M V := do
  let skip ← call "_must_skip" [c.spec, .str n, c.isType]
  let k := if (← isA "iscoroutinefunction" [original]) = true then "AsyncMock" else "MagicMock"
  let new ← call k [] ([(cs "parent", parent), (cs "name", .str n), (cs "_new_name", .str n), (cs "_new_parent", parent)] ++ kw ++ [(cs "_eat_self", skip)])
  let _ ← keepIn c.mock (.str n) new
  let _ ← setV new "return_value" (← call k)
  let _ ← call "_check_signature" [original, new] [(cs "skipfirst", skip)]
  return new
def NewKid (c : Kid) (n : T) (original : V) (kw : Names) (w : World) (y : R V) (K : V → S → Prop) (parent : V) (s : S) : Prop :=
  On (w.ask "_must_skip" [c.spec, .str n, c.isType] s) y fun skip s => IsA "iscoroutinefunction" [original] w s y fun b s => ∀ k, k = (if b = true then "AsyncMock" else "MagicMock") →
    On (w.ask k [] s ([(cs "parent", parent), (cs "name", .str n), (cs "_new_name", .str n), (cs "_new_parent", parent)] ++ kw ++ [(cs "_eat_self", skip)])) y fun new s => KeepIn c.mock (.str n) new w s y fun s =>
      On (w.ask k [] s) y fun r s => Put new "return_value" r w s y fun s => On (w.ask "_check_signature" [original, new] s [(cs "skipfirst", skip)]) y fun _ s => K new s
theorem newKid_iff {c n o kw p w s y K} {k : V → S → R V} (h : ∀ v s, K v s ↔ y = k v s) : NewKid c n o kw w y K p s ↔ y = Then (newKid c n o kw p w s) k := by
  unfold NewKid newKid; simp only [bind_run, then_then, pure_run, then_ok]
  refine on_iff fun _ _ => isA_iff fun _ _ => ?_
  rw [one_iff fun _ => Iff.rfl]
  exact on_iff fun _ _ => keepIn_iff fun _ _ => on_iff fun _ _ => put_iff fun _ _ => on_iff fun _ _ => h _ _
def funcKid (c : Kid) (n : T) (original : V) (kw : Names) : M V := do
  if (← isA "isinstance" [c.spec, funcTypes]) = true then newKid c n original kw (← readP c.mock "mock") else newKid c n original kw c.mock
def FuncKid (c : Kid) (n : T) (original : V) (kw : Names) (w : World) (s : S) (y : R V) (K : V → S → Prop) : Prop :=
  IsA "isinstance" [c.spec, .cons (.meth (cs "function")) (.cons (.meth (cs "method")) .nil)] w s y fun b s => (b = true → ReadP c.mock "mock" w s y (NewKid c n original kw w y K)) ∧ (¬b = true → NewKid c n original kw w y K c.mock s)
theorem funcKid_iff {c n o kw w s y K} {k : V → S → R V} (h : ∀ v s, K v s ↔ y = k v s) : FuncKid c n o kw w s y K ↔ y = Then (funcKid c n o kw w s) k := by
  unfold FuncKid funcKid; simp only [bind_run, ite_run, then_then, then_ite]
  exact isA_iff fun _ _ => if_iff (readP_iff fun _ _ => newKid_iff h) (newKid_iff h)
/-- The spec of a child: `wraps` only beside `spec` -/
def kidKw (c : Kid) (n : T) (original : V) : M Names := do
  let kw ← (do if (← truthM c.wrapped) = true then do if (← hasT c.wrapped n) = true then return [(cs "spec", original), (cs "wraps", original)] else return [(cs "spec", original)] else return [(cs "spec", original)] : M Names)
  if (← truthM c.specSet) = true then return [(cs "spec_set", original)] else return kw
def KidKw (c : Kid) (n : T) (original : V) (w : World) (s : S) (y : R V) (K : Names → S → Prop) : Prop :=
  let End : Names → S → Prop := fun kw s => Truth c.specSet w s y fun b s => (b = true → K [(cs "spec_set", original)] s) ∧ (¬b = true → K kw s)
  Truth c.wrapped w s y fun b s => (b = true → HasT c.wrapped n w s y fun b s => (b = true → End [(cs "spec", original), (cs "wraps", original)] s) ∧ (¬b = true → End [(cs "spec", original)] s)) ∧ (¬b = true → End [(cs "spec", original)] s)
theorem kidKw_iff {c n o w s y K} {k : Names → S → R V} (h : ∀ v s, K v s ↔ y = k v s) : KidKw c n o w s y K ↔ y = Then (kidKw c n o w s) k := by
  unfold KidKw kidKw; simp only [bind_run, ite_run, then_then, then_ite, pure_run, then_ok]
  exact truth_iff fun _ _ => if_iff (hasT_iff fun _ _ => if_iff (truth_iff fun _ _ => if_iff (h _ _) (h _ _)) (truth_iff fun _ _ => if_iff (h _ _) (h _ _))) (truth_iff fun _ _ => if_iff (h _ _) (h _ _))
def oneKid (c : Kid) (n : T) (original : V) : M Unit := do
  let kw ← kidKw c n original
  let new ← (do if (← isA "isinstance" [original, funcTypes]) = false then do let x ← call "_SpecState" [original, c.specSet, c.mock, .str n, c.inst]; let _ ← keepIn c.mock (.str n) x; return x else funcKid c n original kw : M V)
  if (← isA "isinstance" [new, funcTypes]) = true then do let _ ← call "setattr" [c.mock, .str n, new]; return () else return ()
def OneKid (c : Kid) (n : T) (original : V) (w : World) (s : S) (y : R V) (K : S → Prop) : Prop :=
  let End : V → S → Prop := fun new s => IsA "isinstance" [new, .cons (.meth (cs "function")) (.cons (.meth (cs "method")) .nil)] w s y fun b s => (b = true → On (w.ask "setattr" [c.mock, .str n, new] s) y fun _ s => K s) ∧ (¬b = true → K s)
  KidKw c n original w s y fun kw s => IsA "isinstance" [original, .cons (.meth (cs "function")) (.cons (.meth (cs "method")) .nil)] w s y fun b s =>
    (b = false → On (w.ask "_SpecState" [original, c.specSet, c.mock, .str n, c.inst] s) y fun x s => KeepIn c.mock (.str n) x w s y fun s => End x s) ∧ (¬b = false → FuncKid c n original kw w s y End)
theorem oneKid_iff {c n o w s y K} {k : Unit → S → R V} (h : ∀ s, K s ↔ y = k () s) : OneKid c n o w s y K ↔ y = Then (oneKid c n o w s) k := by
  unfold OneKid oneKid; simp only [bind_run, ite_run, then_then, then_ite, pure_run, then_ok]
  exact kidKw_iff fun _ _ => isA_iff fun _ _ => if_iff (on_iff fun _ _ => keepIn_iff fun _ _ => isA_iff fun _ _ => if_iff (on_iff fun _ _ => h _) (h _)) (funcKid_iff fun _ _ => isA_iff fun _ _ => if_iff (on_iff fun _ _ => h _) (h _))
/-- `for entry, original in entries`; none is _missing. -/
def allKids (c : Kid) : List (T × Option V) → M Unit
  | [] => return ()
  | (n, original) :: l => do
    if (← isA "_is_magic" [.str n]) = true then allKids c l
    else match original with
      | some v => do oneKid c n v; allKids c l
      | none => do match (← tryX (do return some (← call "getattr" [c.spec, .str n])) ["AttributeError"] fun _ => return none) with | some v => do oneKid c n v; allKids c l | none => allKids c l
def AllKids (c : Kid) (w : World) (y : R V) (K : S → Prop) : List (T × Option V) → S → Prop
  | [], s => K s
  | (n, original) :: l, s => IsA "_is_magic" [.str n] w s y fun b s => (b = true → AllKids c w y K l s) ∧ (¬b = true →
    (∀ v, original = some v → OneKid c n v w s y fun s => AllKids c w y K l s) ∧
    (original = none → Or (w.ask "getattr" [c.spec, .str n] s) ["AttributeError"] y (fun _ s => AllKids c w y K l s) fun v s => OneKid c n v w s y fun s => AllKids c w y K l s))
theorem allKids_iff {c w y K} {k : Unit → S → R V} (h : ∀ s, K s ↔ y = k () s) : ∀ {l s}, AllKids c w y K l s ↔ y = Then (allKids c l w s) k
  | [], _ => h _
  | (n, original) :: l, _ => by
    unfold AllKids allKids; simp only [bind_run, ite_run, then_then, then_ite]
    refine isA_iff fun _ s => if_iff (allKids_iff h) ?_
    rw [opt_iff]
    cases original with
    | some v => simp only [bind_run, then_then]; exact oneKid_iff fun _ => allKids_iff h
    | none =>
      have e1 : tryX (do return some (← call "getattr" [c.spec, .str n]) : M (Option V)) ["AttributeError"] (fun _ => return none) w s = Else (w.ask "getattr" [c.spec, .str n] s) ["AttributeError"] (fun _ s => (.ok none, s)) fun v s => (.ok (some v), s) := by
        rw [try_run, bind_run]; show Else (Then (w.ask "getattr" [c.spec, .str n] s) _) _ _ _ = _; unfold Else; rcases w.ask "getattr" [c.spec, .str n] s with ⟨_ | _, _⟩ <;> rfl
      simp only [bind_run]; rw [e1, then_else, then_else]
      refine or_iff (fun _ _ => allKids_iff h) fun _ _ => ?_
      simp only [then_ok, bind_run, then_then]; exact oneKid_iff fun _ => allKids_iff h
/-- The fields of a dataclass as more entries, and their names; a StopIteration in the first of the two loops, a generator expression, is a RuntimeError. -/
def dataOf (spec : V) : M (List (T × Option V) × List V) := do
  let f ← call "fields" [spec]
  let l ← iterM f; let e ← noStopM (fieldPairs l)
  let l ← iterM f; let n ← fieldNames l; return (e, n)
def DataOf (spec : V) (w : World) (s : S) (y : R V) (K : List (T × Option V) × List V → S → Prop) : Prop := On (w.ask "fields" [spec] s) y fun f s => Iter f w s y fun l s =>
  ∀ q, FieldPairs w q l [] s (fun v s => q = (.ok v, s)) → ∀ r, NoStop q r → On r y fun e s => Iter f w s y fun l s => FieldNames w y l [] s fun n s => K (e, n) s
theorem dataOf_iff {o w s y K} {k : List (T × Option V) × List V → S → R V} (h : ∀ v s, K v s ↔ y = k v s) : DataOf o w s y K ↔ y = Then (dataOf o w s) k := by
  unfold DataOf dataOf; simp only [bind_run, then_then, pure_run, then_ok]
  refine on_iff fun _ _ => iter_iff fun l s => ?_
  rw [one_iff fun q => (fieldPairs_iff (k := fun v s => (.ok v, s)) fun _ _ => Iff.rfl).trans (c := q = fieldPairs l w s) (by simp only [List.nil_append, then_pure]), one_iff fun _ => noStop_iff]
  exact on_iff fun _ _ => iter_iff fun _ _ => (fieldNames_iff fun _ _ => h _ _).trans (by simp only [List.nil_append])
/-- The keyword arguments for the new mock that come from the spec -/
def specGives (spec specSet inst : V) : M Names := do
  let ss ← truthM specSet
  let l := if ss = true then [(cs "spec_set", spec)] else if spec = .none then [] else [(cs "spec", spec)]
  if l ≠ [] then do if (← truthM inst) = true then return l ++ [(cs "_spec_as_instance", .bool true)] else return l
  else return l
def SpecGives (spec specSet inst : V) (w : World) (s : S) (y : R V) (K : Names → S → Prop) : Prop :=
  let With : Names → S → Prop := fun l s => Truth inst w s y fun b s => (b = true → K (l ++ [(cs "_spec_as_instance", .bool true)]) s) ∧ (¬b = true → K l s)
  Truth specSet w s y fun ss s => (ss = true → With [(cs "spec_set", spec)] s) ∧ (¬ss = true → (spec = .none → K [] s) ∧ (¬spec = .none → With [(cs "spec", spec)] s))
theorem specGives_iff {a b c w s y K} {k : Names → S → R V} (h : ∀ v s, K v s ↔ y = k v s) : SpecGives a b c w s y K ↔ y = Then (specGives a b c w s) k := by
  unfold SpecGives specGives; simp only [bind_run, then_then]
  refine truth_iff fun ss s => ?_
  cases ss with
  | true => simp only [bind_run, ite_run, then_then, then_ite, pure_run, then_ok, if_true, true_implies, not_true, false_implies, and_true, ne_eq, reduceCtorEq, not_false_eq_true]; exact truth_iff fun _ _ => if_iff (h _ _) (h _ _)
  | false =>
    by_cases g : a = .none
    · simp [g, h, pure_run, then_ok]
    · simp only [g, bind_run, ite_run, then_then, then_ite, pure_run, then_ok, if_false, reduceCtorEq, false_implies, true_and, not_false_eq_true, true_implies, ne_eq, if_true]; exact truth_iff fun _ _ => if_iff (h _ _) (h _ _)
def noInstX : X := builtinX "RuntimeError" [] (cs "Instance can not be True when create_autospec is mocking an async function")
/-- The class of the new mock, and its keyword arguments -/
def autoClass (spec isType isAsync inst : V) (kw : Names) : M (String × Names) := do
  if (← isA "inspect.isdatadescriptor" [spec]) = true then return ("MagicMock", [])
  else if (← truthM isAsync) = true then do if (← truthM inst) = true then raise noInstX else return ("AsyncMock", kw)
  else if (← isA "_callable" [spec]) = false then return ("NonCallableMagicMock", kw)
  else if (← bothV isType inst) = true then do if (← isA "_instance_callable" [spec]) = false then return ("NonCallableMagicMock", kw) else return ("MagicMock", kw)
  else return ("MagicMock", kw)
def AutoClass (spec isType isAsync inst : V) (kw : Names) (w : World) (s : S) (y : R V) (K : String × Names → S → Prop) : Prop := IsA "inspect.isdatadescriptor" [spec] w s y fun b s => (b = true → K ("MagicMock", []) s) ∧ (¬b = true →
  Truth isAsync w s y fun b s => (b = true → Truth inst w s y fun b s => (b = true → y = (.error (builtinX "RuntimeError" [] (cs "Instance can not be True when create_autospec is mocking an async function")), s)) ∧ (¬b = true → K ("AsyncMock", kw) s)) ∧ (¬b = true →
    IsA "_callable" [spec] w s y fun b s => (b = false → K ("NonCallableMagicMock", kw) s) ∧ (¬b = false →
      BothV isType inst w s y fun b s => (b = true → IsA "_instance_callable" [spec] w s y fun b s => (b = false → K ("NonCallableMagicMock", kw) s) ∧ (¬b = false → K ("MagicMock", kw) s)) ∧ (¬b = true → K ("MagicMock", kw) s))))
theorem autoClass_iff {a b c d kw w s y K} {k : String × Names → S → R V} (h : ∀ v s, K v s ↔ y = k v s) : AutoClass a b c d kw w s y K ↔ y = Then (autoClass a b c d kw w s) k := by
  unfold AutoClass autoClass; simp only [bind_run, ite_run, then_then, then_ite, pure_run, then_ok]
  exact isA_iff fun _ _ => if_iff (h _ _) (truth_iff fun _ _ => if_iff (truth_iff fun _ _ => if_iff Iff.rfl (h _ _)) (isA_iff fun _ _ => if_iff (h _ _) (bothV_iff fun _ _ => if_iff (isA_iff fun _ _ => if_iff (h _ _) (h _ _)) (h _ _))))
/-- The signature of the spec, for the mock: a function around it, or a check -/
def signed (spec isType isAsync inst mock : V) : M V := do
  if (← isA "isinstance" [spec, funcTypes]) = true then do if (← truthM isAsync) = true then call "_set_async_signature" [mock, spec] else call "_set_signature" [mock, spec]
  else do let _ ← call "_check_signature" [spec, mock, isType, inst]; return mock
def Signed (spec isType isAsync inst mock : V) (w : World) (s : S) (y : R V) (K : V → S → Prop) : Prop := IsA "isinstance" [spec, .cons (.meth (cs "function")) (.cons (.meth (cs "method")) .nil)] w s y fun b s =>
  (b = true → Truth isAsync w s y fun b s => (b = true → On (w.ask "_set_async_signature" [mock, spec] s) y K) ∧ (¬b = true → On (w.ask "_set_signature" [mock, spec] s) y K)) ∧ (¬b = true → On (w.ask "_check_signature" [spec, mock, isType, inst] s) y fun _ s => K mock s)
theorem signed_iff {a b c d m w s y K} {k : V → S → R V} (h : ∀ v s, K v s ↔ y = k v s) : Signed a b c d m w s y K ↔ y = Then (signed a b c d m w s) k := by
  unfold Signed signed; simp only [bind_run, ite_run, then_then, then_ite, pure_run, then_ok]
  exact isA_iff fun _ _ => if_iff (truth_iff fun _ _ => if_iff (on_iff h) (on_iff h)) (on_iff fun _ _ => h _ _)
/-- The mock of an instance as the return value of the mock -/
def ofInst (spec specSet inst isType mock wrapped : V) (kw : Names) : M Unit := do
  if (← truthM isType) = true then do
    if (← truthM inst) = false then
      if lookIn kw "return_value" = none then do
        let r ← call "create_autospec" [spec, specSet] [(cs "instance", .bool true), (cs "_name", st "()"), (cs "_parent", mock), (cs "wraps", wrapped)]
        let _ ← setV mock "return_value" r; return ()
      else return ()
    else return ()
  else return ()
def OfInst (spec specSet inst isType mock wrapped : V) (kw : Names) (w : World) (y : R V) (K : S → Prop) (s : S) : Prop :=
  Truth isType w s y fun b s => (b = true → Truth inst w s y fun b s => (b = false → (lookIn kw "return_value" = none →
    On (w.ask "create_autospec" [spec, specSet] s [(cs "instance", .bool true), (cs "_name", .str (cs "()")), (cs "_parent", mock), (cs "wraps", wrapped)]) y fun r s => Put mock "return_value" r w s y K) ∧ (¬lookIn kw "return_value" = none → K s)) ∧ (¬b = false → K s)) ∧ (¬b = true → K s)
theorem ofInst_iff {a b c d m x kw w s y K} {k : Unit → S → R V} (h : ∀ s, K s ↔ y = k () s) : OfInst a b c d m x kw w y K s ↔ y = Then (ofInst a b c d m x kw w s) k := by
  unfold OfInst ofInst; simp only [bind_run, ite_run, then_then, then_ite, pure_run, then_ok]
  exact truth_iff fun _ _ => if_iff (truth_iff fun _ _ => if_iff (if_iff (on_iff fun _ _ => put_iff fun _ _ => h _) (h _)) (h _)) (h _)
/-- The mock among the children of its parent, and what follows -/
def kinBound (spec specSet inst isType parent name mock wrapped : V) (kw : Names) : M Unit := do
  if parent ≠ .none then do if (← truthM inst) = false then do let _ ← keepIn parent name mock; ofInst spec specSet inst isType mock wrapped kw else ofInst spec specSet inst isType mock wrapped kw
  else ofInst spec specSet inst isType mock wrapped kw
def KinBound (spec specSet inst isType parent name mock wrapped : V) (kw : Names) (w : World) (s : S) (y : R V) (K : S → Prop) : Prop :=
  (parent ≠ .none → Truth inst w s y fun b s => (b = false → KeepIn parent name mock w s y (OfInst spec specSet inst isType mock wrapped kw w y K)) ∧ (¬b = false → OfInst spec specSet inst isType mock wrapped kw w y K s)) ∧
  (¬parent ≠ .none → OfInst spec specSet inst isType mock wrapped kw w y K s)
theorem kinBound_iff {a b c d p n m x kw w s y K} {k : Unit → S → R V} (h : ∀ s, K s ↔ y = k () s) : KinBound a b c d p n m x kw w s y K ↔ y = Then (kinBound a b c d p n m x kw w s) k := by
  unfold KinBound kinBound; simp only [bind_run, ite_run, then_then, then_ite]
  exact if_iff (truth_iff fun _ _ => if_iff (keepIn_iff fun _ _ => ofInst_iff h) (ofInst_iff h)) (ofInst_iff h)
/-- Behind the call of the class -/
def autoEnd (spec specSet iN pN isType isAsync mock name : V) (entries : List (T × Option V)) (kw : Names) : M V := do
  let mock ← signed spec isType isAsync iN mock
  let wrapped := dflt (lookIn kw "wraps") .none
  let kw := dropName kw "wraps"
  kinBound spec specSet iN isType pN name mock wrapped kw
  allKids ⟨spec, specSet, iN, isType, wrapped, mock⟩ entries
  if (← isA "_is_instance_mock" [mock]) = true then
    if kw ≠ [] then do let _ ← callV (← readP mock "configure_mock") [] kw; return mock else return mock
  else return mock
def AutoEnd (spec specSet iN pN isType isAsync : V) (w : World) (y : R V) (mock name : V) (entries : List (T × Option V)) (kw : Names) (s : S) : Prop := Signed spec isType isAsync iN mock w s y fun mock s => ∀ wrapped, Arg (lookIn kw "wraps") .none wrapped → ∀ left, left = dropName kw "wraps" →
  KinBound spec specSet iN isType pN name mock wrapped left w s y fun s => AllKids ⟨spec, specSet, iN, isType, wrapped, mock⟩ w y (fun s => IsA "_is_instance_mock" [mock] w s y fun b s =>
    (b = true → (left ≠ [] → ReadP mock "configure_mock" w s y fun f s => Called f [] left w s y fun _ s => y = (.ok mock, s)) ∧ (¬left ≠ [] → y = (.ok mock, s))) ∧ (¬b = true → y = (.ok mock, s))) entries s
theorem autoEnd_iff {a b c d e f w y m n l kw s} : AutoEnd a b c d e f w y m n l kw s ↔ y = autoEnd a b c d e f m n l kw w s := by
  unfold AutoEnd autoEnd; simp only [bind_run, ite_run, pure_run]
  refine signed_iff fun _ _ => ?_
  rw [one_iff fun _ => arg_iff, one_iff fun _ => Iff.rfl]
  exact kinBound_iff fun _ => allKids_iff fun _ => isA_iff fun _ _ => if_iff (if_iff (readP_iff fun _ _ => called_iff fun _ _ => Iff.rfl) Iff.rfl) Iff.rfl
/-- The call of the class; the names parent, _new_parent and _new_name among the keyword arguments are out of scope. -/
def autoGo (spec specSet iN pN nN isType isAsync : V) (kw k : Names) (entries : List (T × Option V)) (data : Option (List (T × Option V) × List V)) : M V := do
  let name := dflt (lookIn kw "name") nN
  let kw := dropName kw "name"
  let c ← autoClass spec isType isAsync iN (joinKw k kw)
  if c.2.any (fun p => decide (p.1 = cs "parent" ∨ p.1 = cs "_new_parent" ∨ p.1 = cs "_new_name")) = true then raise badShape
  else do
    let mock ← call c.1 [] ([(cs "parent", pN), (cs "_new_parent", pN), (cs "_new_name", if pN = .none then st "" else name), (cs "name", name)] ++ c.2)
    match data with
    | some d => do let _ ← meth mock "_mock_extend_spec_methods" [listV d.2]; autoEnd spec specSet iN pN isType isAsync mock name (entries ++ d.1) kw
    | none => autoEnd spec specSet iN pN isType isAsync mock name entries kw
def AutoGo (spec specSet iN pN nN isType isAsync : V) (kw k : Names) (entries : List (T × Option V)) (data : Option (List (T × Option V) × List V)) (w : World) (s : S) (y : R V) : Prop :=
  ∀ name, Arg (lookIn kw "name") nN name → ∀ left, left = dropName kw "name" → AutoClass spec isType isAsync iN (joinKw k left) w s y fun c s =>
    (c.2.any (fun p => decide (p.1 = cs "parent" ∨ p.1 = cs "_new_parent" ∨ p.1 = cs "_new_name")) = true → y = (.error badShape, s)) ∧ (¬c.2.any (fun p => decide (p.1 = cs "parent" ∨ p.1 = cs "_new_parent" ∨ p.1 = cs "_new_name")) = true →
      On (w.ask c.1 [] s ([(cs "parent", pN), (cs "_new_parent", pN), (cs "_new_name", if pN = .none then .str (cs "") else name), (cs "name", name)] ++ c.2)) y fun mock s =>
        (∀ d, data = some d → Meth mock "_mock_extend_spec_methods" [listV d.2] w s y fun _ s => AutoEnd spec specSet iN pN isType isAsync w y mock name (entries ++ d.1) left s) ∧ (data = none → AutoEnd spec specSet iN pN isType isAsync w y mock name entries left s))
theorem autoGo_iff {a b c d e f g kw k l x w s y} : AutoGo a b c d e f g kw k l x w s y ↔ y = autoGo a b c d e f g kw k l x w s := by
  unfold AutoGo autoGo; rw [one_iff fun _ => arg_iff, one_iff fun _ => Iff.rfl]; simp only [bind_run, ite_run]
  refine autoClass_iff fun _ _ => if_iff Iff.rfl (on_iff fun _ _ => ?_)
  rw [opt_iff]
  cases x with
  | some d => simp only [bind_run]; exact meth_iff fun _ _ => autoEnd_iff
  | none => exact autoEnd_iff
/-- Behind the first check: iN is `instance`, pN `_parent`, nN `_name`. -/
def autoKw (spec specSet iN pN nN uns isType isAsync : V) (kw : Names) (entries : List (T × Option V)) (data : Option (List (T × Option V) × List V)) : M V := do
  let k ← specGives spec specSet iN
  if (← truthM uns) = false then do let _ ← call "_check_spec_arg_typos" [dictV kw]; autoGo spec specSet iN pN nN isType isAsync kw k entries data else autoGo spec specSet iN pN nN isType isAsync kw k entries data
def AutoKw (spec specSet iN pN nN uns isType isAsync : V) (kw : Names) (entries : List (T × Option V)) (data : Option (List (T × Option V) × List V)) (w : World) (s : S) (y : R V) : Prop := SpecGives spec specSet iN w s y fun k s => Truth uns w s y fun b s =>
  (b = false → On (w.ask "_check_spec_arg_typos" [dictV kw] s) y fun _ s => AutoGo spec specSet iN pN nN isType isAsync kw k entries data w s y) ∧ (¬b = false → AutoGo spec specSet iN pN nN isType isAsync kw k entries data w s y)
theorem autoKw_iff {a b c d e f g h kw l x w s y} : AutoKw a b c d e f g h kw l x w s y ↔ y = autoKw a b c d e f g h kw l x w s := by
  unfold AutoKw autoKw; simp only [bind_run, ite_run]; exact specGives_iff fun _ _ => truth_iff fun _ _ => if_iff (on_iff fun _ _ => autoGo_iff) autoGo_iff
def autoRest (spec specSet iN pN nN uns isType : V) (kw : Names) : M V := do
  let isAsync ← call "_is_async_func" [spec]
  let names ← namesT (← iterM (← call "dir" [spec]))
  if (← bothV isType iN) = true then do
    if (← isA "is_dataclass" [spec]) = true then do let d ← dataOf spec; autoKw spec specSet iN pN nN uns isType isAsync kw (names.map fun n => (n, none)) (some d)
    else autoKw spec specSet iN pN nN uns isType isAsync kw (names.map fun n => (n, none)) none
  else autoKw spec specSet iN pN nN uns isType isAsync kw (names.map fun n => (n, none)) none
def AutoRest (spec specSet iN pN nN uns isType : V) (kw : Names) (w : World) (s : S) (y : R V) : Prop := On (w.ask "_is_async_func" [spec] s) y fun isAsync s => On (w.ask "dir" [spec] s) y fun d s => Iter d w s y fun l s => NamesT l s y fun names =>
  let Make : Option (List (T × Option V) × List V) → S → Prop := fun data s => AutoKw spec specSet iN pN nN uns isType isAsync kw (names.map fun n => (n, none)) data w s y
  BothV isType iN w s y fun b s => (b = true → IsA "is_dataclass" [spec] w s y fun b s => (b = true → DataOf spec w s y fun d s => Make (some d) s) ∧ (¬b = true → Make none s)) ∧ (¬b = true → Make none s)
theorem autoRest_iff {a b c d e f g kw w s y} : AutoRest a b c d e f g kw w s y ↔ y = autoRest a b c d e f g kw w s := by
  unfold AutoRest autoRest; simp only [bind_run, ite_run]
  exact on_iff fun _ _ => on_iff fun _ _ => iter_iff fun _ _ => namesT_iff fun _ => bothV_iff fun _ _ => if_iff (isA_iff fun _ _ => if_iff (dataOf_iff fun _ _ => autoKw_iff) autoKw_iff) autoKw_iff
def autoFrom (a : AutoArgs) (spec : V) : M V := do
  let isType ← call "isinstance" [spec, cls "type"]
  if (← isA "_is_instance_mock" [spec]) = true then do let t ← reprM spec; raise (specX (cs "Cannot autospec a Mock object. [object=" ++ (t ++ cs "]")))
  else autoRest spec (dflt a.specSet (.bool false)) (dflt a.inst (.bool false)) (dflt a.parent .none) (dflt a.name .none) (dflt a.unsafe_ (.bool false)) isType a.kw
def createAuto (a : AutoArgs) : M V := do if (← isA "_is_list" [a.spec]) = true then autoFrom a (← call "type" [a.spec]) else autoFrom a a.spec
def AutoFrom (spec specSet inst parent name uns : V) (kw : Names) (w : World) (s : S) (y : R V) : Prop := On (w.ask "isinstance" [spec, .meth (cs "type")] s) y fun isType s => IsA "_is_instance_mock" [spec] w s y fun b s =>
  (b = true → Repr spec w s y fun t s => y = (.error (builtinX "InvalidSpecError" [] (cs "Cannot autospec a Mock object. [object=" ++ (t ++ cs "]"))), s)) ∧ (¬b = true → AutoRest spec specSet inst parent name uns isType kw w s y)
theorem autoFrom_iff {a spec w s y} : AutoFrom spec (dflt a.specSet (.bool false)) (dflt a.inst (.bool false)) (dflt a.parent .none) (dflt a.name .none) (dflt a.unsafe_ (.bool false)) a.kw w s y ↔ y = autoFrom a spec w s := by
  unfold AutoFrom autoFrom; simp only [bind_run, ite_run]; exact on_iff fun _ _ => isA_iff fun _ _ => if_iff (repr_iff fun _ _ => Iff.rfl) autoRest_iff
def CreateAutoAt (a : AutoArgs) (w : World) (s : S) (y : R V) : Prop := ∀ specSet, Arg a.specSet (.bool false) specSet → ∀ inst, Arg a.inst (.bool false) inst → ∀ parent, Arg a.parent .none parent → ∀ name, Arg a.name .none name → ∀ uns, Arg a.unsafe_ (.bool false) uns →
  IsA "_is_list" [a.spec] w s y fun b s => (b = true → On (w.ask "type" [a.spec] s) y fun c s => AutoFrom c specSet inst parent name uns a.kw w s y) ∧ (¬b = true → AutoFrom a.spec specSet inst parent name uns a.kw w s y)
theorem createAuto_iff {a w s y} : CreateAutoAt a w s y ↔ y = createAuto a w s := by
  unfold CreateAutoAt createAuto; rw [one_iff fun _ => arg_iff, one_iff fun _ => arg_iff, one_iff fun _ => arg_iff, one_iff fun _ => arg_iff, one_iff fun _ => arg_iff]; simp only [bind_run, ite_run]
  exact isA_iff fun _ _ => if_iff (on_iff fun _ _ => autoFrom_iff) autoFrom_iff
end PyLean.TextLibs.Pdb.Out.Dt.Ut
