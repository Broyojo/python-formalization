import PyLean.CoreLibs.InspectMod.FromStr

/-! Lib/inspect.py, CPython 3.15.2: `_signature_fromstr`, :2159-2304. What `ast.parse` gives is a tree; names are looked up outside. -/

namespace PyLean.CoreLibs.InspectMod

open PyLean PyLean.CoreLibs.Cli
set_option linter.unusedSimpArgs false

inductive BinOp where
  | add | sub | or_ | other
  deriving DecidableEq, Repr
/-- An expression, as far as RewriteSymbolics looks at it. `node k cs` is any other node, with its children; a list of children is `nil` or `cons`. -/
inductive Expr (U : Type) where
  | const (v : U)
  | name (id : PStr) (load : Bool)
  | attr (e : Expr U) (a : PStr)
  | bin (l : Expr U) (op : BinOp) (r : Expr U)
  | node (k : Nat) (cs : Expr U)
  | nil
  | cons (a b : Expr U)
  deriving DecidableEq, Repr
/-- A parameter: its name, and whether it has an annotation. -/
abbrev PArg := PStr × Bool
/-- `module.body[0].args`; `defaults` are those of the last of the positional ones, `kwDefaults` has None for a parameter without one. -/
structure FnArgs (U : Type) where
  posonly : List PArg := []
  args : List PArg := []
  defaults : List (Expr U) := []
  vararg : Option PArg := none
  kwonly : List PArg := []
  kwDefaults : List (Option (Expr U)) := []
  kwarg : Option PArg := none
/-- More questions. `parse` is `ast.parse(program)`; `evalMod m s` is `eval(s, module_dict)` with the dict of the module `m`, or the empty one for none; `evalSys s` is `eval(s, sys_module_dict)`; `simple` is `isinstance(value, (str, int, float, bytes, bool, type(None), sentinel))`;
`binop` is `+`, `-` or `|` of two values; `lit` is `ast.literal_eval`; `sysModule n` is `sys.modules.get(n, None)`. -/
structure SQ (ω U : Type) extends I ω U where
  tok : List PStr → Toks U
  space : Nat → Bool
  parse : PStr → Except (Exc U) (FnArgs U)
  isSyntaxError : Exc U → Bool
  isNameError : Exc U → Bool
  isValueError : Exc U → Bool
  evalMod : Option U → PStr → M ω U U
  evalSys : PStr → M ω U U
  simple : U → M ω U Bool
  binop : BinOp → U → U → M ω U U
  lit : Expr U → M ω U U
  sysModule : U → M ω U U

section
variable {ω U β : Type} [DecidableEq U] (W : SQ ω U)
def vErr {A : Type} : M ω U A := err "ValueError" []
/-- `wrap_value`, :2208-2220. -/
def wrapValue (m : Option U) (s : PStr) : M ω U (Expr U) := do
  let v ← tryX (W.evalMod m s) fun e => if W.isNameError e then some (tryX (W.evalSys s) fun e => if W.isNameError e then some vErr else none) else none
  if ← W.simple v then pure (.const v) else vErr
/-- `a.b.c` of a chain of attributes down to a name, :2224-2232. -/
def chainText : Expr U → Option PStr
  | .name id _ => some id
  | .attr e a => (chainText e).map fun s => s ++ [46] ++ a
  | _ => none
/-- `RewriteSymbolics().visit`, :2222-2255. -/
def visit (m : Option U) : Expr U → M ω U (Expr U)
  | .const v => pure (.const v)
  | .name id load => if load then wrapValue W m id else vErr
  | .attr e a => match chainText (.attr e a) with
    | some s => wrapValue W m s
    | none => vErr
  | .bin l op r => do
    let l ← visit m l
    let r ← visit m r
    match l, r with
    | .const a, .const b => if op = .other then vErr else do let v ← W.binop op a b; pure (.const v)
    | _, _ => vErr
  | .node k cs => do let cs ← visit m cs; pure (.node k cs)
  | .nil => pure .nil
  | .cons a b => do let a ← visit m a; let b ← visit m b; pure (.cons a b)
/-- `p`, :2257-2266: `d` is the default node; `none` for None and for `_empty`. -/
def addParam (obj : U) (m : Option U) (k : Kind) (a : PArg) (d : Option (Expr U)) : M ω U (Param U) := do
  if a.2 then err "ValueError" (cs "Annotations are not currently supported") else
  let v ← (match d with
    | none => pure none
    | some e => tryX (do let e ← visit W m e; let v ← W.lit e; pure (some v)) fun x => if W.isValueError x then some (do let r ← W.repr obj; err "ValueError" (r ++ cs " builtin has invalid signature")) else none : M ω U (Option U))
  ofE (newP k a.1 v none)
def addAll (obj : U) (m : Option U) : List (Kind × PArg × Option (Expr U)) → M ω U (List (Param U))
  | [] => pure []
  | (k, a, d) :: l => do let p ← addParam W obj m k a d; let ps ← addAll obj m l; pure (p :: ps)
/-- The parameters in the order of :2268-2295, each with its kind and its default. -/
def FnArgs.order (f : FnArgs U) : List (Kind × PArg × Option (Expr U)) :=
  let ds := List.replicate (f.posonly.length + f.args.length - f.defaults.length) none ++ f.defaults.map some
  (f.posonly.zip ds).map (fun x => (.posOnly, x)) ++ (f.args.zip (ds.drop f.posonly.length)).map (fun x => (.posKw, x)) ++ (f.vararg.map fun a => (Kind.varPos, a, none)).toList ++
    (f.kwonly.zip f.kwDefaults).map (fun x => (.kwOnly, x)) ++ (f.kwarg.map fun a => (Kind.varKw, a, none)).toList
/-- The module whose names are looked up, :2188-2199. -/
def findModule (obj : U) : M ω U (Option U) := do
  let n ← getD W.toI obj "__module__" W.none
  let n ← (do if ← W.truth n then pure n else (do let c ← getD W.toI obj "__objclass__" W.none; getD W.toI c "__module__" W.none) : M ω U U)
  if ← W.truth n then
    let m ← W.sysModule n
    if ← W.truth m then (do let d ← W.get m "__dict__"; pure (some d)) else pure none
  else pure none
structure StrI (U : Type) where
  cls : U
  obj : U
  sig : PStr
  skip : Bool := true
/-- `_signature_fromstr`: the class, and what the signature that it makes has in it. -/
def fromstr (i : StrI U) : M ω U (U × Sig U) := do
  let c ← ofE (stripSyntax W.space W.tok i.sig)
  let f ← (match W.parse (cs "def foo" ++ c.1 ++ cs ": pass") with
    | .ok f => pure f
    | .error e => if W.isSyntaxError e then (do let r ← W.repr i.obj; err "ValueError" (r ++ cs " builtin has invalid signature")) else raise e : M ω U (FnArgs U))
  let m ← findModule W i.obj
  let ps ← addAll W i.obj m f.order
  let ps ← (if c.2.isSome then (match ps with
    | [] => err "AssertionError" []
    | p :: r => do
      let o ← getD W.toI i.obj "__self__" W.none
      let mod ← W.isinst o .module
      if o ≠ W.none ∧ (mod = true ∨ i.skip = true) then pure r else (do let p ← ofE (newP .posOnly p.name p.dflt p.ann); pure (p :: r)))
    else pure ps : M ω U (List (Param U)))
  let g ← ofE (withParams ⟨[], none⟩ ps)
  pure (i.cls, g)

/-! ### What they have to do -/

variable (R : Out (Exc U) ω β)
/-- The value of the text in the module, or, only after a NameError, among the modules; a NameError there too, or a value that is not of a simple class, is a ValueError. Other exceptions pass. -/
def ValueIs (m : Option U) (t : PStr) (k : Expr U → ω → Prop) (s : ω) : Prop :=
  let fin (v : U) (s : ω) : Prop := Then (W.simple v s) R fun b s => (b = true → k (.const v) s) ∧ (b = false → R = (.error (.py "ValueError" []), s))
  Tries (W.evalMod m t s) fin fun e s => (W.isNameError e = false → R = (.error e, s)) ∧ (W.isNameError e = true → Tries (W.evalSys t s) fin fun e s => R = (.error (if W.isNameError e then .py "ValueError" [] else e), s))
/-- `t` is the text of `e`: names with dots between them. -/
inductive Path : Expr U → PStr → Prop where
  | name (id : PStr) (load : Bool) : Path (.name id load) id
  | attr {e : Expr U} {s : PStr} (a : PStr) : Path e s → Path (.attr e a) (s ++ cs "." ++ a)
/-- The tree with every name, chain of names and sum replaced by a constant. The nodes are visited in their order, the left side first. -/
def VisitIs (m : Option U) : Expr U → (Expr U → ω → Prop) → ω → Prop
  | .const v, k, s => k (.const v) s
  | .name id load, k, s => (load = true → ValueIs W R m id k s) ∧ (load = false → R = (.error (.py "ValueError" []), s))
  | .attr e a, k, s => (∀ t, Path (.attr e a) t → ValueIs W R m t k s) ∧ ((∀ t, ¬ Path (.attr e a) t) → R = (.error (.py "ValueError" []), s))
  | .bin l op r, k, s => VisitIs m l (fun l s => VisitIs m r (fun r s => (∀ a b, l = .const a → r = .const b → op ≠ .other → Then (W.binop op a b s) R fun v s => k (.const v) s) ∧
      ((op = .other ∨ (∀ a, l ≠ .const a) ∨ ∀ b, r ≠ .const b) → R = (.error (.py "ValueError" []), s))) s) s
  | .node n cs, k, s => VisitIs m cs (fun cs s => k (.node n cs) s) s
  | .nil, k, s => k .nil s
  | .cons a b, k, s => VisitIs m a (fun a s => VisitIs m b (fun b s => k (.cons a b) s) s) s
/-- The text of the error. -/
def Invalid (obj : U) (s : ω) : Prop := Then (W.repr obj s) R fun r s => R = (.error (.py "ValueError" (r ++ cs " builtin has invalid signature")), s)
end
section
variable {ω U β : Type} [DecidableEq U] (W : SQ ω U)
/-- One parameter: no annotation; a default is rewritten and evaluated as a literal, and each ValueError of these two (`r` is their outcome) becomes the error that names the object. -/
def ParamIs (obj : U) (m : Option U) (k : Kind) (a : PArg) (d : Option (Expr U)) (R : Out (Exc U) ω β) (c : Param U → ω → Prop) (s : ω) : Prop :=
  let fin (v : Option U) (s : ω) : Prop := Then ((newP k a.1 v none, s) : Out (Exc U) ω (Param U)) R c
  (a.2 = true → R = (.error (.py "ValueError" (cs "Annotations are not currently supported")), s)) ∧ (a.2 = false → (d = none → fin none s) ∧ ∀ e, d = some e →
    ∃ r : Out (Exc U) ω U, VisitIs W r m e (fun e s => Then (W.lit e s) r fun v s => r = (.ok v, s)) s ∧ Tries r (fun v s => fin (some v) s) fun e s => (W.isValueError e = true → Invalid W R obj s) ∧ (W.isValueError e = false → R = (.error e, s)))
def ParamsIs (obj : U) (m : Option U) (R : Out (Exc U) ω β) : List (Kind × PArg × Option (Expr U)) → (List (Param U) → ω → Prop) → ω → Prop
  | [], c, s => c [] s
  | (k, a, d) :: l, c, s => ParamIs W obj m k a d R (fun p s => ParamsIs obj m R l (fun ps s => c (p :: ps) s) s) s
variable (R : Out (Exc U) ω β)
/-- `__module__` of the object, or, if this is false or missing, of its `__objclass__`; then the `__dict__` of the module with this name, if it is there. -/
def ModuleOf (obj : U) (k : Option U → ω → Prop) (s : ω) : Prop :=
  let find (n : U) (s : ω) : Prop := Then (W.truth n s) R fun b s => if b then Then (W.sysModule n s) R fun m s => Then (W.truth m s) R fun b s => if b then Then (W.get m "__dict__" s) R fun d s => k (some d) s else k none s else k none s
  Get W.toI R obj "__module__" W.none (fun n s => Then (W.truth n s) R fun b s => if b then find n s else Get W.toI R obj "__objclass__" W.none (fun c s => Get W.toI R c "__module__" W.none find s) s) s
/-- The text without the marks of Argument Clinic is parsed as a function; a SyntaxError is the error that names the object. The parameters are made in their order. With a `$` the first one goes, if the object has a `__self__` that is a module, or any with `skip_bound_arg`; else it becomes positional-only. The class gets
the parameters, without a return annotation, and checks them. -/
def FromstrIs (i : StrI U) (s : ω) (R : Out (Exc U) ω β) (k : U × Sig U → ω → Prop) : Prop :=
  ∀ c, StripIs W.space W.tok i.sig c → Then ((c, s) : Out (Exc U) ω (PStr × Option Nat)) R fun c s =>
    (∀ e, W.parse (cs "def foo" ++ c.1 ++ cs ": pass") = .error e → (W.isSyntaxError e = true → Invalid W R i.obj s) ∧ (W.isSyntaxError e = false → R = (.error e, s))) ∧
    ∀ f, W.parse (cs "def foo" ++ c.1 ++ cs ": pass") = .ok f → ModuleOf W R i.obj (fun m s => ParamsIs W i.obj m R f.order (fun ps s =>
      let fin (ps : List (Param U)) (s : ω) : Prop := Then ((withParams ⟨[], none⟩ ps, s) : Out (Exc U) ω (Sig U)) R fun g s => k (i.cls, g) s
      (c.2 = none → fin ps s) ∧ (c.2 ≠ none → (ps = [] → R = (.error (.py "AssertionError" []), s)) ∧ ∀ p r, ps = p :: r → Get W.toI R i.obj "__self__" W.none (fun o s => Inst W.toI R o .module (fun mod s =>
        if o ≠ W.none ∧ (mod = true ∨ i.skip = true) then fin r s else Then ((newP .posOnly p.name p.dflt p.ann, s) : Out (Exc U) ω (Param U)) R fun p s => fin (p :: r) s) s) s)) s) s

theorem value_iff (m : Option U) (t : PStr) (k : Expr U → ω → Prop) (s : ω) : Then (wrapValue W m t s) R k ↔ ValueIs W R m t k s := by
  unfold wrapValue ValueIs
  have hf : ∀ (v : U) (s : ω), Then ((do if ← W.simple v then pure (.const v) else vErr : M ω U (Expr U)) s) R k ↔ Then (W.simple v s) R fun b s => (b = true → k (.const v) s) ∧ (b = false → R = (.error (.py "ValueError" []), s)) := fun v s => by
    rw [then_bind]; refine then_congr fun b s => ?_
    cases b <;> simp [then_pure, vErr, then_err]
  rw [then_bind, then_try]
  refine tries_congr (fun v s => hf v s) fun e s => ?_
  cases W.isNameError e with
  | false => simp
  | true =>
    simp only [if_true, reduceCtorEq, false_implies, true_and, true_implies]
    rw [then_try]
    refine tries_congr (fun v s => hf v s) fun e s => ?_
    cases W.isNameError e <;> simp [vErr, then_err]
theorem chainText_iff : ∀ (e : Expr U) (t : PStr), chainText e = some t ↔ Path e t
  | .name id l, t => ⟨fun h => by cases h; exact .name id l, fun h => by cases h; rfl⟩
  | .attr e a, t => by
    unfold chainText; rw [Option.map_eq_some_iff]
    exact ⟨fun ⟨s, h, h'⟩ => by subst h'; exact .attr a ((chainText_iff e s).1 h), fun h => by cases h with | attr _ h => exact ⟨_, (chainText_iff e _).2 h, rfl⟩⟩
  | .const _, _ => ⟨fun h => (by cases h), fun h => (by cases h)⟩
  | .bin .., _ => ⟨fun h => (by cases h), fun h => (by cases h)⟩
  | .node .., _ => ⟨fun h => (by cases h), fun h => (by cases h)⟩
  | .nil, _ => ⟨fun h => (by cases h), fun h => (by cases h)⟩
  | .cons .., _ => ⟨fun h => (by cases h), fun h => (by cases h)⟩
theorem visit_iff (m : Option U) : ∀ (e : Expr U) (k : Expr U → ω → Prop) (s : ω), Then (visit W m e s) R k ↔ VisitIs W R m e k s
  | .const v, k, s => then_pure _ _ _ _
  | .name id load, k, s => by unfold visit VisitIs; rw [then_ite, value_iff]; cases load <;> simp [vErr, then_err]
  | .attr e a, k, s => by
    unfold visit VisitIs
    cases h : chainText (.attr e a) with
    | some t =>
      have ht := (chainText_iff _ _).1 h
      have h1 : ∀ t', Path (.attr e a) t' ↔ t' = t := fun t' => by rw [← chainText_iff, h]; simp [eq_comm]
      simp only [h1, value_iff]
      exact ⟨fun H => ⟨fun t' h' => h' ▸ H, fun H' => absurd rfl (H' t)⟩, fun H => H.1 t rfl⟩
    | none =>
      have h1 : ∀ t', ¬ Path (.attr e a) t' := fun t' h' => by rw [← chainText_iff, h] at h'; cases h'
      simp [h1, vErr, then_err]
  | .bin l op r, k, s => by
    unfold visit VisitIs
    rw [then_bind, visit_iff m l]
    apply iff_of_eq; congr 1; funext l s; apply propext
    rw [then_bind, visit_iff m r]; apply iff_of_eq; congr 1; funext r s; apply propext
    cases l <;> cases r <;> by_cases ho : op = .other <;> simp [ho, vErr, then_err, then_bind, then_pure]
  | .node n cs, k, s => by unfold visit VisitIs; rw [then_bind, visit_iff m cs]; simp only [then_pure]
  | .nil, k, s => then_pure _ _ _ _
  | .cons a b, k, s => by unfold visit VisitIs; rw [then_bind, visit_iff m a]; simp only [then_bind, visit_iff m b, then_pure]
theorem visitE (m : Option U) : Only (fun e s (R : Out (Exc U) ω (Expr U)) k => VisitIs W R m e k s) (visit W m) := only fun e s R k => (visit_iff W R m e k s).symm
theorem param_iff (obj : U) (m : Option U) (k : Kind) (a : PArg) (d : Option (Expr U)) (c : Param U → ω → Prop) (s : ω) : Then (addParam W obj m k a d s) R c ↔ ParamIs W obj m k a d R c s := by
  unfold addParam ParamIs
  rw [then_ite]
  cases a.2 with
  | true => simp [then_err]
  | false =>
    simp only [Bool.false_eq_true, if_false, reduceCtorEq, false_implies, true_and, true_implies]
    rw [then_bind]
    cases d with
    | none => simp only [then_pure, true_implies, reduceCtorEq, false_implies, implies_true, and_true, then_ofE]
    | some e =>
      simp only [reduceCtorEq, false_implies, true_and, Option.some.injEq, forall_eq', then_ofE]
      have h : ∀ r : Out (Exc U) ω U, VisitIs W r m e (fun e s => Then (W.lit e s) r fun v s => r = (.ok v, s)) s ↔ r = (do let e ← visit W m e; W.lit e : M ω U U) s := fun r => by
        rw [← visit_iff, ← then_bind (visit W m e) (fun e => W.lit e)]; exact then_last ..
      simp only [h, exists_eq_left]
      rw [then_try]
      have e1 : (do let e ← visit W m e; let v ← W.lit e; pure (some v) : M ω U (Option U)) = ((do let e ← visit W m e; W.lit e : M ω U U) >>= fun v => pure (some v)) := by
        funext s; simp only [bind_run]; rcases visit W m e s with ⟨_ | _, _⟩ <;> rfl
      rw [e1, tries_map]
      refine tries_congr (fun _ _ => Iff.rfl) fun e s => ?_
      cases W.isValueError e <;> simp [Invalid, then_bind, then_err]
theorem params_iff (obj : U) (m : Option U) : ∀ (l : List (Kind × PArg × Option (Expr U))) (c : List (Param U) → ω → Prop) (s : ω), Then (addAll W obj m l s) R c ↔ ParamsIs W obj m R l c s
  | [], c, s => then_pure _ _ _ _
  | (k, a, d) :: l, c, s => by unfold addAll ParamsIs; rw [then_bind, param_iff]; simp only [then_bind, params_iff obj m l, then_pure]
theorem module_iff (obj : U) (k : Option U → ω → Prop) (s : ω) : Then (findModule W obj s) R k ↔ ModuleOf W R obj k s := by
  have ite_f : ∀ (b : Bool) (f g : U → ω → Prop) (n : U) (s : ω), (if b then f n s else g n s) = (if b then f n s else g n s) := fun _ _ _ _ _ => rfl
  unfold findModule ModuleOf
  simp only [then_bind, getD_iff, then_ite, then_pure]
theorem fromstrE : Only (FromstrIs W) (fromstr W) := only fun i s R k => by
  unfold FromstrIs fromstr
  simp only [stripE W.space W.tok _ _, forall_eq]
  rw [then_bind, then_ofE]; refine then_congr fun c s => ?_
  rw [then_bind]
  cases W.parse (cs "def foo" ++ c.1 ++ cs ": pass") with
  | error e =>
    simp only [Except.error.injEq, forall_eq', reduceCtorEq, false_implies, implies_true, and_true]
    cases W.isSyntaxError e <;> simp [Invalid, then_bind, then_err, then_raise]
  | ok f =>
    simp only [Except.ok.injEq, forall_eq', reduceCtorEq, false_implies, implies_true, true_and, then_pure]
    rw [then_bind, module_iff]
    simp only [then_bind, params_iff]
    have key : ∀ (ps : List (Param U)) (s : ω), Then ((if c.2.isSome then (match ps with
        | [] => err "AssertionError" []
        | p :: r => do
          let o ← getD W.toI i.obj "__self__" W.none
          let mod ← W.isinst o .module
          if o ≠ W.none ∧ (mod = true ∨ i.skip = true) then pure r else (do let p ← ofE (newP .posOnly p.name p.dflt p.ann); pure (p :: r)))
        else pure ps : M ω U (List (Param U))) s) R (fun ps s => Then ((ofE (withParams ⟨[], none⟩ ps) : M ω U (Sig U)) s) R fun g s => Then ((pure (i.cls, g) : M ω U (U × Sig U)) s) R k) ↔
        ((c.2 = none → Then ((withParams ⟨[], none⟩ ps, s) : Out (Exc U) ω (Sig U)) R fun g s => k (i.cls, g) s) ∧ (c.2 ≠ none → (ps = [] → R = (.error (.py "AssertionError" []), s)) ∧ ∀ p r, ps = p :: r → Get W.toI R i.obj "__self__" W.none (fun o s => Inst W.toI R o .module (fun mod s =>
          if o ≠ W.none ∧ (mod = true ∨ i.skip = true) then Then ((withParams ⟨[], none⟩ r, s) : Out (Exc U) ω (Sig U)) R (fun g s => k (i.cls, g) s) else Then ((newP .posOnly p.name p.dflt p.ann, s) : Out (Exc U) ω (Param U)) R fun p s => Then ((withParams ⟨[], none⟩ (p :: r), s) : Out (Exc U) ω (Sig U)) R fun g s => k (i.cls, g) s) s) s)) := by
      intro ps s
      cases c.2 with
      | none => simp [then_pure, then_ofE]
      | some n => cases ps with
        | nil => simp [then_err]
        | cons p r =>
          simp only [Option.isSome_some, if_true, reduceCtorEq, false_implies, true_and, ne_eq, not_false_eq_true, true_implies, List.cons.injEq, and_imp, forall_eq', forall_apply_eq_imp_iff, then_bind, getD_iff, Inst, then_ite, then_pure, then_ofE]
    simp only [key]
end
end PyLean.CoreLibs.InspectMod
