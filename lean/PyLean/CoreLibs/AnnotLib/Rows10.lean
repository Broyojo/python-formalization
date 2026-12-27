import PyLean.CoreLibs.AnnotLib.Rows7
import PyLean.CoreLibs.AnnotLib.Rows9

/-! What the registry names for Lib/annotationlib.py, tenth part: `ForwardRef.evaluate`, `_evaluate`, `__eq__`, `__hash__`, `__or__`, `__ror__`, `__repr__`. -/

namespace PyLean.CoreLibs.AnnotLib

open PyLean.CoreLibs.Cli (PStr cs)
open PyLean.CoreLibs.InspectMod (OnlyP notOnlyP)

variable {τ : Type} (W : RefWorld τ)

/-! ### Names over names -/

/-- The names of `new` that `l` does not have, at the end, in their order; the first value of a name counts. -/
def addNew (l new : Names) : Names := new.foldl (fun l p => setdefault l p.1 p.2) l
theorem lookup_app (l m : Names) (n : PStr) : (l ++ m).lookup n = (l.lookup n).or (m.lookup n) := by
  induction l with
  | nil => rfl
  | cons p l ih => obtain ⟨k, v⟩ := p; show (match n == k with | true => some v | false => (l ++ m).lookup n) = (match n == k with | true => some v | false => l.lookup n : Option V).or _; cases n == k <;> simp [ih]
theorem lookup1 (k : PStr) (v : V) (l : Names) (n : PStr) : List.lookup n ((k, v) :: l) = if n = k then some v else l.lookup n := by
  show (match n == k with | true => some v | false => l.lookup n) = _; by_cases h : n = k
  · simp [h]
  · rw [beq_eq_false_iff_ne.2 h, if_neg h]
/-- What the names mean then: a name that was there keeps its value. -/
theorem addNew_lookup (new : Names) : ∀ (l : Names) (n : PStr), (addNew l new).lookup n = (l.lookup n).or (new.lookup n) := by
  induction new with
  | nil => intro l n; show l.lookup n = (l.lookup n).or none; simp
  | cons p new ih =>
    intro l n; obtain ⟨k, v⟩ := p
    show (addNew (setdefault l k v) new).lookup n = _; rw [ih]; unfold setdefault
    have hc := lookup1 k v new n
    rw [hc]; split
    · rename_i h; by_cases e : n = k
      · subst e; rcases hl : l.lookup n with _ | x <;> simp_all
      · simp [e]
    · rename_i h; rw [lookup_app]
      have h1 := lookup1 k v [] n
      rw [h1]; by_cases e : n = k
      · subst e; rcases hl : l.lookup n with _ | x <;> simp_all
      · simp [e]
theorem addParams_eq : ∀ (ps : List V) (l : Names), addParams W ps l = (seqM W.paramName ps >>= fun ns => pure (addNew l (ns.zip ps)))
  | [], l => rfl
  | p :: ps, l => by
    unfold addParams seqM; rw [bindA]; congr 1; funext n; rw [addParams_eq ps, bindA]; rfl
/-- The cells that are not empty, with their contents. -/
def full (cells : List (PStr × Nat)) (s : St × τ) : Names := cells.filterMap fun p => (W.cell p.2 s).map fun v => (p.1, v)
theorem addCells_eq : ∀ (cells : List (PStr × Nat)) (l : Names) (s : St × τ), addCells W cells l s = (.ok (addNew l (full W cells s)), s)
  | [], l, s => rfl
  | (n, c) :: cells, l, s => by
    unfold addCells; rw [addCells_eq cells]; unfold full; rw [List.filterMap_cons]; dsimp only; cases W.cell c s <;> rfl

/-! ### The namespaces -/

/-- The globals of the owner. A class: the `__dict__` of its module, if the name is true, the module is in `sys.modules` and is true. A module: its `__dict__`. A callable: its `__globals__`. Or else None. An attribute that is not there is None. -/
def OwnerGlobalsIs (owner : Option Nat) (s : St × τ) (r : R (Option Nat) × (St × τ)) : Prop := let o := ownV owner
  (W.isType o = true → Then (W.getattr o (cs "__module__") s) r fun name s1 => let there := fun m => W.truthy (orNone name) s1 = true ∧ W.module (orNone name) s1 = some m ∧ W.truthy m s1 = true
    (∀ m, there m → r = W.dictAttr m (cs "__dict__") s1) ∧ ((∀ m, ¬ there m) → r = (.ok none, s1))) ∧ (¬ W.isType o = true →
  (W.isModule o = true → r = W.dictAttr o (cs "__dict__") s) ∧ (¬ W.isModule o = true → (W.callable o = true → r = W.dictAttr o (cs "__globals__") s) ∧ (¬ W.callable o = true → r = (.ok none, s))))
theorem bindGetOr {β : Type} (x : V) (n : String) (f : V → M (St × τ) β) (s : St × τ) : (getOr W.toWorld x n >>= f) s = (W.getattr x (cs n) >>= fun a => f (orNone a)) s := by
  show ((W.getattr x (cs n) >>= fun a => pure (a.getD (.k .none))) >>= f) s = _; rw [bindA]; rfl
theorem ownerGlobalsC (owner : Option Nat) (s) (r) : OwnerGlobalsIs W owner s r ↔ r = ownerGlobals W owner s := by
  unfold OwnerGlobalsIs ownerGlobals; dsimp only; rw [iteApp, iteApp, iteApp]
  refine iteC ?_ (iteC Iff.rfl (iteC Iff.rfl Iff.rfl))
  rw [bindGetOr]; refine thenC (W.getattr (ownV owner) (cs "__module__")) _ s r _ fun name s1 => ?_
  unfold classGlobals
  by_cases h : W.truthy (orNone name) s1 = true
  · rw [if_pos h]; show _ ↔ r = match W.module (orNone name) s1 with | some m => _ | none => _
    cases hm : W.module (orNone name) s1 with
    | none => simp
    | some m => by_cases h2 : W.truthy m s1 = true <;> simp [h, h2]
  · rw [if_neg h]; simp [h]
/-- The globals. Those that are given; or else, if `__forward_module__` is not None, the `__dict__` of that module; if that is None, `__globals__`; if that is None, those of the owner; and if that is None, a new empty dict. -/
def GlobalsIs (f : Fr) (globals owner : Option Nat) (s : St × τ) (r : R Nat × (St × τ)) : Prop :=
  (∀ g, globals = some g → r = (.ok g, s)) ∧ (globals = none → ∀ o : R (Option Nat) × (St × τ),
    ((f.module = .k .none ∨ W.module f.module s = none → o = (.ok none, s)) ∧ (¬ f.module = .k .none → ∀ m, W.module f.module s = some m → o = W.dictAttr m (cs "__dict__") s)) → Then o r fun g s1 =>
      (∀ x, g = some x → r = (.ok x, s1)) ∧ (g = none → (∀ x, f.globals = some x → r = (.ok x, s1)) ∧ (f.globals = none → ∀ o, OwnerGlobalsIs W owner s1 o → Then o r fun g s2 => (∀ x, g = some x → r = (.ok x, s2)) ∧ (g = none → r = W.newGlobals s2))))
theorem globalsC (f : Fr) (globals owner : Option Nat) (s) (r) : GlobalsIs W f globals owner s r ↔ r = pickGlobals W f globals owner s := by
  unfold GlobalsIs pickGlobals; cases globals with
  | some g => simp; exact Iff.rfl
  | none =>
    simp only [reduceCtorEq, false_implies, implies_true, true_and, forall_const]
    have hm : ∀ o : R (Option Nat) × (St × τ), ((f.module = .k .none ∨ W.module f.module s = none → o = (.ok none, s)) ∧ (¬ f.module = .k .none → ∀ m, W.module f.module s = some m → o = W.dictAttr m (cs "__dict__") s)) ↔ o = moduleDict W f s := by
      intro o; unfold moduleDict; by_cases h : f.module = .k .none
      · simp [h]
      · cases W.module f.module s <;> simp [h]
    rw [via hm fun o => Then o r _]; refine thenC (moduleDict W f) _ s r _ fun g s1 => ?_
    cases g with
    | some x => simp; exact Iff.rfl
    | none =>
      simp only [reduceCtorEq, false_implies, implies_true, true_and, forall_const]
      cases f.globals with
      | some x => simp; exact Iff.rfl
      | none =>
        simp only [reduceCtorEq, false_implies, implies_true, true_and, forall_const]
        rw [via (ownerGlobalsC W owner s1) fun o => Then o r _]; refine thenC (ownerGlobals W owner) _ s1 r _ fun g s2 => ?_
        cases g <;> simp <;> exact Iff.rfl
/-- Is there anything to add to the locals? -/
def Adds (f : Fr) (tps : Option (List V)) : Prop := tps ≠ none ∨ (∃ l, f.cell = .dict l) ∨ f.extra.getD [] ≠ []
/-- The type parameters and the locals. The parameters are those that are given, or else those of the owner, if there is one. The locals are: those that are given, the dict itself if nothing is to be added and a copy if something is, or else a new dict with the `vars` of an owner that is a class. Under these come the type parameters by their names, and under those the contents of the cells of a dict of cells; an empty cell gives nothing. Over all of them come the extra names. -/
def LocalsIs (f : Fr) (locals : Option Names) (tps : Option (List V)) (owner : Option Nat) (s : St × τ) (r : R Loc × (St × τ)) : Prop :=
  ∀ o : R (Option (List V)) × (St × τ), ((tps = none ∧ owner ≠ none → o = W.typeParams (ownV owner) s) ∧ (¬ (tps = none ∧ owner ≠ none) → o = (.ok tps, s))) → Then o r fun tps s1 =>
    ∀ o : R Loc × (St × τ), ((∀ l, locals = some l → ∀ b, (b = true ↔ ¬ Adds f tps) → o = (.ok ⟨b, l⟩, s1)) ∧ (locals = none → (W.isType (ownV owner) = true → Then (W.varsOf (ownV owner) s1) o fun l s2 => o = (.ok ⟨false, l⟩, s2)) ∧ (¬ W.isType (ownV owner) = true → o = (.ok ⟨false, []⟩, s1)))) → Then o r fun l s2 =>
      Loop W.paramName (tps.getD []) s2 r fun ns s3 => ∀ cells, ((∀ c, f.cell = .dict c → cells = full W c s3) ∧ ((∀ c, f.cell ≠ .dict c) → cells = [])) → r = (.ok ⟨l.given, upd (addNew (addNew l.items (ns.zip (tps.getD []))) cells) (f.extra.getD [])⟩, s3)
theorem adds_iff (f : Fr) (tps : Option (List V)) (b : Bool) : (b = true ↔ ¬ Adds f tps) ↔ b = !(tps.isSome || isDict f.cell || !(f.extra.getD []).isEmpty) := by
  have : Adds f tps ↔ (tps.isSome || isDict f.cell || !(f.extra.getD []).isEmpty) = true := by
    unfold Adds; cases tps <;> cases f.cell <;> simp [isDict]
  rw [this]; cases b <;> cases (tps.isSome || isDict f.cell || !(f.extra.getD []).isEmpty) <;> simp
theorem localsC (f : Fr) (locals : Option Names) (tps : Option (List V)) (owner : Option Nat) (s) (r) : LocalsIs W f locals tps owner s r ↔ r = pickLocals W f locals tps owner s := by
  let G := fun (l : Loc) (tps : Option (List V)) (ns : List PStr) (s3 : St × τ) => ((.ok ⟨l.given, upd (addNew (addNew l.items (ns.zip (tps.getD []))) (full W (cellsOf f.cell) s3)) (f.extra.getD [])⟩, s3) : R Loc × (St × τ))
  have e : pickLocals W f locals tps owner = (tpsM W tps owner >>= fun tps => startM W f locals tps owner >>= fun l => seqM W.paramName (tps.getD []) >>= G l tps) := by
    unfold pickLocals; congr 1; funext tps; congr 1; funext l; rw [addParams_eq, bindA]; congr 1; funext ns; rw [pureB]; funext s3; rw [bind_eq, addCells_eq]; rfl
  rw [e]; unfold LocalsIs
  have h1 : ∀ o : R (Option (List V)) × (St × τ), ((tps = none ∧ owner ≠ none → o = W.typeParams (ownV owner) s) ∧ (¬ (tps = none ∧ owner ≠ none) → o = (.ok tps, s))) ↔ o = tpsM W tps owner s := by
    intro o; unfold tpsM; rw [iteApp]; exact iteC Iff.rfl Iff.rfl
  rw [via h1 fun o => Then o r _]; refine thenC (tpsM W tps owner) _ s r _ fun tps s1 => ?_
  have h2 : ∀ o : R Loc × (St × τ), ((∀ l, locals = some l → ∀ b, (b = true ↔ ¬ Adds f tps) → o = (.ok ⟨b, l⟩, s1)) ∧ (locals = none → (W.isType (ownV owner) = true → Then (W.varsOf (ownV owner) s1) o fun l s2 => o = (.ok ⟨false, l⟩, s2)) ∧ (¬ W.isType (ownV owner) = true → o = (.ok ⟨false, []⟩, s1)))) ↔ o = startM W f locals tps owner s1 := by
    intro o; unfold startM; simp only [adds_iff, forall_eq]; cases locals with
    | some l => simp; exact Iff.rfl
    | none =>
      simp only [reduceCtorEq, false_implies, implies_true, true_and, forall_const]; rw [iteApp]
      exact iteC (thenC (W.varsOf (ownV owner)) _ s1 o _ fun _ _ => Iff.rfl) Iff.rfl
  rw [via h2 fun o => Then o r _]; refine thenC (startM W f locals tps owner) _ s1 r _ fun l s2 => ?_
  refine (loop_congr (k' := fun ns s3 => r = G l tps ns s3) fun ns s3 => ?_).trans (loop_iff W.paramName (G l tps) (tps.getD []) s2 r)
  have h3 : ∀ cells, ((∀ c, f.cell = .dict c → cells = full W c s3) ∧ ((∀ c, f.cell ≠ .dict c) → cells = [])) ↔ cells = full W (cellsOf f.cell) s3 := by
    intro cells; cases f.cell <;> simp [cellsOf, full]
  rw [via h3 fun cells => r = _]

/-! ### `evaluate` -/

/-- A single name. Its value is that in the locals, or else in the globals, or else in builtins. A lazy import is resolved; with FORWARDREF an Exception of that gives the ForwardRef itself. A name without a value: FORWARDREF gives the ForwardRef itself, VALUE raises NameError with at most 200 characters of the name. -/
def NameValueIs (i : Nat) (fwd : Bool) (t : PStr) (g : Nat) (l : Names) (s : St × τ) (r : R V × (St × τ)) : Prop := let value := fun v => l.lookup t = some v ∨ (l.lookup t = none ∧ (W.globalsOf g s).lookup t = some v) ∨ (l.lookup t = none ∧ (W.globalsOf g s).lookup t = none ∧ (W.builtin s).lookup t = some v)
  (∀ v, value v → (W.isLazy v = true → (∀ x, (W.resolve v s).1 = .ok x → r = W.resolve v s) ∧ ∀ e, (W.resolve v s).1 = .error e → (W.isa e.1 "Exception" = true ∧ fwd = true → r = (.ok (.st i), (W.resolve v s).2)) ∧ (¬ (W.isa e.1 "Exception" = true ∧ fwd = true) → r = W.resolve v s)) ∧ (¬ W.isLazy v = true → r = (.ok v, s))) ∧
  ((∀ v, ¬ value v) → (fwd = true → r = (.ok (.st i), s)) ∧ (¬ fwd = true → r = (.error ("NameError", cs "name '" ++ t.take 200 ++ cs "' is not defined"), s)))
theorem catchC {α σ : Type} (m : R α × σ) (r : R α × σ) (C : Er → Prop) [∀ e, Decidable (C e)] (v : α) : ((∀ x, m.1 = .ok x → r = m) ∧ ∀ e, m.1 = .error e → (C e → r = (.ok v, m.2)) ∧ (¬ C e → r = m)) ↔ r = match m with | (.error e, s) => if C e then (.ok v, s) else (.error e, s) | r => r := by
  rcases m with ⟨e | x, s⟩
  · simp only [reduceCtorEq, false_implies, implies_true, true_and, Except.error.injEq, forall_eq']; exact iteC Iff.rfl Iff.rfl
  · simp
theorem isNone {α : Type} {A : Prop} {B : α → Prop} : ((∀ x, (none : Option α) = some x → B x) ∧ ((∀ x, ¬ (none : Option α) = some x) → A)) ↔ A := by simp
theorem isSome {α : Type} {A : Prop} {B : α → Prop} (v : α) : ((∀ x, some v = some x → B x) ∧ ((∀ x, ¬ some v = some x) → A)) ↔ B v :=
  ⟨fun h => h.1 v rfl, fun h => ⟨fun v' e => by cases e; exact h, fun k => absurd rfl (k v)⟩⟩
theorem nameC (i : Nat) (fwd : Bool) (t : PStr) (g : Nat) (l : Names) (s) (r) : NameValueIs W i fwd t g l s r ↔ r = evalName W i fwd t g l s := by
  unfold NameValueIs evalName; dsimp only
  have hv : ∀ v, (l.lookup t = some v ∨ (l.lookup t = none ∧ (W.globalsOf g s).lookup t = some v) ∨ (l.lookup t = none ∧ (W.globalsOf g s).lookup t = none ∧ (W.builtin s).lookup t = some v)) ↔ ((l.lookup t).or ((W.globalsOf g s).lookup t)).or ((W.builtin s).lookup t) = some v := by
    intro v; cases l.lookup t <;> cases (W.globalsOf g s).lookup t <;> simp
  simp only [hv]
  generalize ((l.lookup t).or ((W.globalsOf g s).lookup t)).or ((W.builtin s).lookup t) = o; cases o with
  | some v =>
    refine (isSome v).trans (iteC ((catchC (W.resolve v s) r (fun e => W.isa e.1 "Exception" = true ∧ fwd = true) (.st i)).trans (Iff.of_eq (congrArg (r = ·) ?_))) Iff.rfl)
    generalize W.resolve v s = m; rcases m with ⟨_ | _, _⟩ <;> rfl
  | none => exact isNone.trans (iteC Iff.rfl Iff.rfl)
/-- An expression. Its code is evaluated in the globals and the locals. An Exception of that passes with VALUE; with FORWARDREF the code is evaluated again, with the same globals and with a `_StringifierDict` as the locals, which has the names of builtins, over them those of the globals, over them those of the locals as they are now, with the owner and the class flag of the ForwardRef and the format FORWARDREF. An Exception of the second evaluation gives the ForwardRef itself, and what was made by then stays what it is; or else the new objects become ForwardRefs with the cell of this one, and the value is the result. What is no Exception always passes. -/
def ExprIs (i : Nat) (fwd : Bool) (g : Nat) (l : Loc) (owner : Option Nat) (s : St × τ) (r : R V × (St × τ)) : Prop := ∀ o, CodeIs W i s o → Then o r fun c s1 => let one := W.evalDict c g l s1
  (∀ v, one.1.1 = .ok v → r = (.ok v, one.2)) ∧ ∀ e, one.1.1 = .error e → (¬ (W.isa e.1 "Exception" = true ∧ fwd = true) → r = (.error e, one.2)) ∧ (W.isa e.1 "Exception" = true ∧ fwd = true →
    ∀ sd, InitDIs (upd (upd (W.builtin one.2) (W.globalsOf g one.2)) one.1.2, some g, owner, (one.2.1.fr i).isClass, 3) sd → let d := one.2.1.sds.length
      Try W.isa "Exception" (W.evalFake c g d ({ one.2.1 with sds := one.2.1.sds ++ [sd] }, one.2.2)) r (fun v s3 => r = (.ok v, transmogrify d (s3.1.fr i).cell s3.1, s3.2)) fun _ s3 => r = (.ok (.st i), s3))
theorem exprC (i : Nat) (fwd : Bool) (g : Nat) (l : Loc) (owner : Option Nat) (s) (r) : ExprIs W i fwd g l owner s r ↔ r = evalExpr W i fwd g l owner s := by
  unfold ExprIs evalExpr
  rw [via (codeC W i s) fun o => Then o r _]; refine thenC (codeOf W i) _ s r _ fun c s1 => ?_
  dsimp only; generalize W.evalDict c g l s1 = one; rcases one with ⟨⟨e | v, l'⟩, s2⟩
  · simp only [reduceCtorEq, false_implies, implies_true, true_and, Except.error.injEq, forall_eq']
    unfold afterFirst; rw [and_comm]; refine iteC ?_ Iff.rfl
    rw [via (initDE (_, _, _, _, _)) fun sd => Try W.isa "Exception" _ r _ _]
    refine Iff.trans (tryC W.isa "Exception" _ r _ _ (fun v s3 => (.ok v, transmogrify s2.1.sds.length (s3.1.fr i).cell s3.1, s3.2)) (fun _ s3 => (.ok (.st i), s3)) (fun _ _ => Iff.rfl) fun _ _ => Iff.rfl) (Iff.of_eq (congrArg (r = ·) ?_))
    unfold again; dsimp only; generalize W.evalFake _ _ _ _ = m; rcases m with ⟨_ | _, _⟩ <;> rfl
  · simp [afterFirst]
/-- After the format: the globals, the locals with the slots as they are then, the text, and a name or an expression. The owner is that which is given, or else `__owner__`. -/
def RestIs (i : Nat) (a : EvalArgs) (fwd : Bool) (s : St × τ) (r : R V × (St × τ)) : Prop := let (globals, locals, tps, owner, _) := a
  ∀ w, (∀ o, owner = some o → w = some o) → (owner = none → w = (s.1.fr i).owner) → ∀ o, GlobalsIs W (s.1.fr i) globals w s o → Then o r fun g s1 => ∀ o, LocalsIs W (s1.1.fr i) locals tps w s1 o → Then o r fun l s2 => ∀ o, ArgIs W i s2 o → Then o r fun t s3 =>
    (W.ident t = true → NameValueIs W i fwd t g l.items s3 r) ∧ (¬ W.ident t = true → ExprIs W i fwd g l w s3 r)
theorem restC (i : Nat) (a : EvalArgs) (fwd : Bool) (s) (r) : RestIs W i a fwd s r ↔ r = evalRest W i a fwd s := by
  obtain ⟨globals, locals, tps, owner, format⟩ := a; unfold RestIs; dsimp only
  have hw : ∀ (P : Option Nat → Prop), (∀ w, (∀ o, owner = some o → w = some o) → (owner = none → w = (s.1.fr i).owner) → P w) ↔ P (owner.or (s.1.fr i).owner) := by
    intro P; cases owner <;> simp
  rw [hw]; generalize ho : owner.or (s.1.fr i).owner = w
  have e : evalRest W i (globals, locals, tps, owner, format) fwd s = (pickGlobals W (s.1.fr i) globals w >>= fun g => fun s1 => (pickLocals W (s1.1.fr i) locals tps w >>= fun l => argOf W i >>= fun t => if W.ident t then evalName W i fwd t g l.items else evalExpr W i fwd g l w) s1) s := by
    unfold evalRest; dsimp only; subst ho; rfl
  rw [e, via (globalsC W _ globals w s) fun o => Then o r _]; refine thenC (pickGlobals W _ globals w) _ s r _ fun g s1 => ?_
  rw [via (localsC W _ locals tps w s1) fun o => Then o r _]; refine thenC (pickLocals W _ locals tps w) _ s1 r _ fun l s2 => ?_
  rw [via (argC W i s2) fun o => Then o r _]; refine thenC (argOf W i) _ s2 r _ fun t s3 => ?_
  rw [iteApp]; exact iteC (nameC W i fwd t g l.items s3 r) (exprC W i fwd g l w s3 r)
/-- `ref.evaluate(globals=, locals=, type_params=, owner=, format=)`. STRING is `__resolved_str__`, and nothing is evaluated. A format that is not STRING, VALUE or FORWARDREF is a NotImplementedError. A single cell that is not empty gives its contents, before anything else is looked at. -/
def EvaluateRefIs (i : Nat × EvalArgs × (St × τ)) (r : R V × (St × τ)) : Prop := let (i, a, s) := i; let format := a.2.2.2.2
  (fmtIs format 4 = true → ∀ o, ResolvedIs W i s o → Then o r fun t s1 => r = (.ok (.k (.str t)), s1)) ∧ (¬ fmtIs format 4 = true →
  (¬ (fmtIs format 1 = true ∨ fmtIs format 3 = true) → r = (.error ("NotImplementedError", W.formatText format), s)) ∧ ((fmtIs format 1 = true ∨ fmtIs format 3 = true) →
    let holds := fun v => ∃ c, (s.1.fr i).cell = .cell c ∧ W.cell c s = some v
    (∀ v, holds v → r = (.ok v, s)) ∧ ((∀ v, ¬ holds v) → RestIs W i a (fmtIs format 3) s r)))
theorem evaluateRefE : OnlyP (EvaluateRefIs W) (fun i => evaluateRef W i.1 i.2.1 i.2.2) := by
  rintro ⟨i, a, s⟩ r; unfold EvaluateRefIs evaluateRef; dsimp only; rw [iteApp, iteApp]
  refine iteC ?_ ?_
  · rw [via (resolvedC W i s) fun o => Then o r _]; exact thenC (resolvedStr W i) _ s r _ fun _ _ => Iff.rfl
  · by_cases h : fmtIs a.2.2.2.2 1 = true ∨ fmtIs a.2.2.2.2 3 = true
    · rw [if_neg (by simp only [h, not_true_eq_false, not_false_eq_true])]; simp only [h, not_true_eq_false, false_implies, true_and, forall_const]; unfold orCell
      have hc : ∀ v, (∃ c, (s.1.fr i).cell = .cell c ∧ W.cell c s = some v) ↔ single W i s = some v := by
        intro v; unfold single; cases (s.1.fr i).cell <;> simp
      simp only [hc]; generalize single W i s = o; cases o with
      | some v => exact (isSome v).trans Iff.rfl
      | none => exact isNone.trans (restC W i a _ s r)
    · rw [if_pos (by exact h)]; simp only [h, not_false_eq_true, forall_const, false_implies, and_true]; exact Iff.rfl
/-- `ref._evaluate(globalns, localns, type_params, recursive_guard=)`. Without `type_params` there is first a warning about that and `()` is taken; then always a warning that the method goes away in 3.16; then `typing.evaluate_forward_ref` with the same four things is the outcome. A warning that is an exception passes, and nothing after it is done. -/
def OldIs (i : Nat × V × V × Option V × V × (St × τ)) (r : R V × (St × τ)) : Prop := let (i, globals, locals, tps, guard, s) := i
  ∀ o : R Unit × (St × τ), ((tps = none → o = W.warnParams (cs "typing.ForwardRef._evaluate") s) ∧ (¬ tps = none → o = (.ok (), s))) → Then o r fun _ s1 => Then (W.deprecated (cs "ForwardRef._evaluate") deprecatedText (3, 16) s1) r fun _ s2 =>
    (tps = none → r = W.evalFwd i globals locals (.tup []) guard s2) ∧ ∀ t, tps = some t → r = W.evalFwd i globals locals t guard s2
theorem oldE : OnlyP (OldIs W) (fun i => evaluateOld W i.1 i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2.1 i.2.2.2.2.2) := by
  rintro ⟨i, globals, locals, tps, guard, s⟩ r; unfold OldIs; dsimp only
  have e : evaluateOld W i globals locals tps guard = ((if tps = none then W.warnParams (cs "typing.ForwardRef._evaluate") else pure () : M (St × τ) Unit) >>= fun _ => W.deprecated (cs "ForwardRef._evaluate") deprecatedText (3, 16) >>= fun _ => W.evalFwd i globals locals (tps.getD (.tup [])) guard) := by
    unfold evaluateOld; cases tps <;> rfl
  rw [e]; have h1 : ∀ o : R Unit × (St × τ), ((tps = none → o = W.warnParams (cs "typing.ForwardRef._evaluate") s) ∧ (¬ tps = none → o = (.ok (), s))) ↔ o = (if tps = none then W.warnParams (cs "typing.ForwardRef._evaluate") else pure () : M (St × τ) Unit) s := by
    intro o; rw [iteApp]; exact iteC Iff.rfl Iff.rfl
  rw [via h1 fun o => Then o r _]; refine thenC _ _ s r _ fun _ s1 => thenC (W.deprecated (cs "ForwardRef._evaluate") deprecatedText (3, 16)) _ s1 r _ fun _ s2 => ?_
  cases tps <;> simp
end PyLean.CoreLibs.AnnotLib
