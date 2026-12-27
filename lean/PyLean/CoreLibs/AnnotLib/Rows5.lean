import PyLean.CoreLibs.AnnotLib.Rows4
import PyLean.CoreLibs.AnnotLib.Fun

/-! What the registry names for Lib/annotationlib.py, fifth part: the texts, `_build_closure`, `get_annotate_from_class_namespace` and the two ways to the annotations of an object. -/

namespace PyLean.CoreLibs.AnnotLib

open PyLean.CoreLibs.Cli (PStr cs)
open PyLean.CoreLibs.InspectMod (OnlyP notOnlyP)
open PyLean.CoreLibs.TypingMod (iteE viaE)

variable {τ : Type} (W : World τ)

/-! ### Tools -/

theorem and2 {a b c d : Prop} (h1 : a ↔ b) (h2 : c ↔ d) : a ∧ c ↔ b ∧ d := and_congr h1 h2
/-- A choice where one side is the outcome of a condition. -/
theorem iteC {α : Type} {P : Prop} [Decidable P] {A B : Prop} {a b r : α} (h1 : A ↔ r = a) (h2 : B ↔ r = b) : ((P → A) ∧ (¬ P → B)) ↔ r = if P then a else b := by
  rw [h1, h2]; exact iteE P a b r
theorem thenC {σ α β : Type} (m : M σ α) (f : α → M σ β) (s : σ) (r : R β × σ) (k : α → σ → Prop) (h : ∀ a s', k a s' ↔ r = f a s') : Then (m s) r k ↔ r = (m >>= f) s := (then_congr h).trans (then_iff m f s r)
/-- An exception of the class `c` that is caught: `caught` holds; another one passes; a value goes to `k`. -/
def Try {σ α β : Type} (isa : String → String → Bool) (c : String) (m : R α × σ) (r : R β × σ) (k : α → σ → Prop) (caught : Er → σ → Prop) : Prop :=
  (∀ a, m.1 = .ok a → k a m.2) ∧ ∀ e, m.1 = .error e → (isa e.1 c = true → caught e m.2) ∧ (isa e.1 c = false → r = (.error e, m.2))
theorem tryC {σ α β : Type} (isa : String → String → Bool) (c : String) (m : R α × σ) (r : R β × σ) (k : α → σ → Prop) (caught : Er → σ → Prop) (f : α → σ → R β × σ) (g : Er → σ → R β × σ) (h : ∀ a s, k a s ↔ r = f a s) (h' : ∀ e s, caught e s ↔ r = g e s) :
    Try isa c m r k caught ↔ r = match m with | (.ok a, s) => f a s | (.error e, s) => if isa e.1 c = true then g e s else (.error e, s) := by
  unfold Try; rcases m with ⟨e | a, s⟩ <;> simp only [reduceCtorEq, false_implies, implies_true, true_and, and_true, Except.error.injEq, Except.ok.injEq, forall_eq', h, h']
  cases isa e.1 c <;> simp
/-- A choice between `none` and `some`. -/
theorem optC {α β : Type} {r : β} {A : Prop} {B : α → Prop} {a : β} {b : α → β} (o : Option α) (h1 : A ↔ r = a) (h2 : ∀ x, B x ↔ r = b x) : ((o = none → A) ∧ ∀ x, o = some x → B x) ↔ r = match o with | none => a | some x => b x := by
  cases o <;> simp [h1, h2]

/-! ### Texts -/

/-- A text whose first character that is no white space is `*` gets `(` before it and `,)[0]` after it; every other text stays. -/
def RewriteIs (a r : PStr) : Prop := ((∃ w t, a = w ++ 42 :: t ∧ ∀ c ∈ w, isSpace c = true) → r = cs "(" ++ a ++ cs ",)[0]") ∧ ((¬ ∃ w t, a = w ++ 42 :: t ∧ ∀ c ∈ w, isSpace c = true) → r = a)
theorem starts (a : PStr) : (a.dropWhile isSpace).head? = some 42 ↔ ∃ w t, a = w ++ 42 :: t ∧ ∀ c ∈ w, isSpace c = true := by
  induction a with
  | nil => simp
  | cons c a ih =>
    by_cases h : isSpace c = true
    · rw [List.dropWhile_cons_of_pos h, ih]; constructor
      · rintro ⟨w, t, rfl, hw⟩; exact ⟨c :: w, t, rfl, fun d hd => (List.mem_cons.1 hd).elim (fun e => e ▸ h) (hw d)⟩
      · rintro ⟨w, t, e, hw⟩; cases w with
        | nil => cases e; exact absurd h (by decide)
        | cons d w => cases e; exact ⟨w, t, rfl, fun d hd => hw d (.tail _ hd)⟩
    · rw [List.dropWhile_cons_of_neg h]; constructor
      · intro e; cases e; exact ⟨[], a, rfl, nofun⟩
      · rintro ⟨w, t, e, hw⟩; cases w with
        | nil => cases e; rfl
        | cons d w => cases e; exact absurd (hw c (.head _)) h
theorem rewriteE : OnlyP RewriteIs rewriteStar := fun a r => by unfold RewriteIs rewriteStar; rw [← starts]; exact iteE _ _ _ _
/-- The outside of `_template_to_ast` in the world `W`. -/
def envOf : Env := { parse := W.parse, unparse := fun _ _ => .ok [], repr := fun _ _ => .ok [] }
/-- The text of a template: `ast.unparse` of the tree of `_template_to_ast`; an exception of either passes. -/
def TmplTextIs (l : List V) (s : St × τ) (r : R PStr × (St × τ)) : Prop := ∀ t, TmplIs (envOf W) l t → (∀ e, t = .error e → r = (.error e, s)) ∧ ∀ a, t = .ok a → r = W.unparse a s
theorem tmplTextE (l s) (r) : TmplTextIs W l s r ↔ r = tmplText W l s := by
  unfold TmplTextIs tmplText; rw [viaE (tmplE (envOf W)) l fun t => (∀ e, t = .error e → r = (.error e, s)) ∧ ∀ a, t = .ok a → r = W.unparse a s]
  rw [show ({ parse := W.parse, unparse := fun _ _ => .ok [], repr := fun _ _ => .ok [] } : Env) = envOf W from rfl, bind_eq]; unfold lift; cases tmplAst (envOf W) l <;> simp
/-- `type_repr`. A class, a function or a builtin function: its `__qualname__`, after `__module__` and a dot if the module is not None and not 'builtins'. If `__module__` is None, the module is that of `__self__`: of the object itself if it is a class, or else of its class; without `__self__` there is none. A template: its text. `...` is `...`. For everything else `repr`. The exceptions pass, in the order module, self, the module of self, the text of the module, `__qualname__`. -/
def TypeReprIs (i : V × (St × τ)) (r : R PStr × (St × τ)) : Prop := let (v, s) := i
  (∀ n, W.named v = some n → ∀ m : R V, ((∀ e, n.module = .error e → m = .error e) ∧ (∀ x, n.module = .ok x → x ≠ .k .none → m = .ok x) ∧
      (n.module = .ok (.k .none) → (∀ e, n.self = .error e → m = .error e) ∧ (n.self = .ok none → m = .ok (.k .none)) ∧ ∀ o, n.self = .ok (some o) → (o.isType = true → m = o.own) ∧ (o.isType = false → m = o.ofType))) →
    (∀ e, m = .error e → r = (.error e, s)) ∧ ∀ x, m = .ok x → (x = .k .none ∨ x = .k (.str (cs "builtins")) → r = (n.qual, s)) ∧
      (¬ (x = .k .none ∨ x = .k (.str (cs "builtins"))) → Then (W.str x s) r fun a s' => r = (n.qual.map fun q => a ++ [46] ++ q, s'))) ∧
  (W.named v = none → (∀ l, v = .tmpl l → TmplTextIs W l s r) ∧ (v = .k .ell → r = (.ok (cs "..."), s)) ∧ ((∀ l, v ≠ .tmpl l) → v ≠ .k .ell → r = W.repr v s))
theorem moduleOfE (n : Named) (m : R V) : ((∀ e, n.module = .error e → m = .error e) ∧ (∀ x, n.module = .ok x → x ≠ .k .none → m = .ok x) ∧
      (n.module = .ok (.k .none) → (∀ e, n.self = .error e → m = .error e) ∧ (n.self = .ok none → m = .ok (.k .none)) ∧ ∀ o, n.self = .ok (some o) → (o.isType = true → m = o.own) ∧ (o.isType = false → m = o.ofType))) ↔ m = moduleOf n := by
  unfold moduleOf; rcases n.module with e | x
  · simp
  · by_cases h : x = .k .none
    · subst h; rcases n.self with e | _ | o <;> simp
      cases o.isType <;> simp
    · simp [h]
theorem typeReprE : OnlyP (TypeReprIs W) (fun i => typeRepr W i.1 i.2) := by
  rintro ⟨v, s⟩ r; unfold TypeReprIs typeRepr; dsimp only
  cases hn : W.named v with
  | none =>
    simp only [reduceCtorEq, false_implies, implies_true, true_and, forall_const]
    cases v with
    | tmpl l => simp [tmplTextE]
    | k c => cases c <;> simp <;> rfl
    | _ => simp
  | some n =>
    simp only [Option.some.injEq, forall_eq', reduceCtorEq, false_implies, and_true, moduleOfE, forall_eq]
    rcases moduleOf n with e | x
    · simp; rfl
    · simp only [reduceCtorEq, false_implies, implies_true, true_and, Except.ok.injEq, forall_eq']
      have h2 := thenC (W.str x) (fun a => (lift n.qual : M (St × τ) PStr) >>= fun q => pure (a ++ cs "." ++ q)) s r (fun a s' => r = (n.qual.map fun q => a ++ [46] ++ q, s')) fun a s' => by
        rw [bind_eq, show (lift n.qual : M (St × τ) PStr) s' = (n.qual, s') from rfl]; cases n.qual <;> exact Iff.rfl
      have := iteC (P := x = .k .none ∨ x = .k (.str (cs "builtins"))) (r := r) (a := (n.qual, s)) Iff.rfl h2
      rw [this]; show _ ↔ r = (if x = .k .none ∨ x = .k (.str (cs "builtins")) then (lift n.qual : M (St × τ) PStr) else _) s
      split <;> rfl
/-- `isinstance(v, str)`: a str, or an object of a subclass. -/
def IsStr (v : V) : Prop := (∃ t, v = .k (.str t)) ∨ ((∀ t, v ≠ .k (.str t)) ∧ W.isStr v = true)
theorem isStr_iff (v : V) : isStrV W v = true ↔ IsStr W v := by
  unfold IsStr isStrV; cases v with
  | k c => cases c <;> simp
  | _ => simp
/-- `_stringify_single`: `...` is the text `...`; a str, also of a subclass, is the same object; a template is its text; everything else is its `repr`. -/
def SingleIs (i : V × (St × τ)) (r : R V × (St × τ)) : Prop := let (v, s) := i
  (v = .k .ell → r = (.ok (.k (.str (cs "..."))), s)) ∧ (v ≠ .k .ell → (IsStr W v → r = (.ok v, s)) ∧ (¬ IsStr W v →
    (∀ l, v = .tmpl l → ∀ t, TmplTextIs W l s t → Then t r fun t s' => r = (.ok (.k (.str t)), s')) ∧ ((∀ l, v ≠ .tmpl l) → Then (W.repr v s) r fun t s' => r = (.ok (.k (.str t)), s'))))
theorem singleE : OnlyP (SingleIs W) (fun i => stringifySingle W i.1 i.2) := by
  rintro ⟨v, s⟩ r; unfold SingleIs stringifySingle; dsimp only; rw [← isStr_iff]
  by_cases h : v = .k .ell
  · subst h; simp; rfl
  rw [if_neg h]; simp only [h, false_implies, true_and, ne_eq, not_false_eq_true, forall_const]
  by_cases h2 : isStrV W v = true
  · rw [if_pos h2]; simp only [h2, not_true_eq_false, false_implies, and_true, forall_const]; rfl
  rw [if_neg h2]
  have key : ((∀ l, v = .tmpl l → ∀ t, TmplTextIs W l s t → Then t r fun t s' => r = (.ok (.k (.str t)), s')) ∧ ((∀ l, v ≠ .tmpl l) → Then (W.repr v s) r fun t s' => r = (.ok (.k (.str t)), s'))) ↔ Then (singleText W v s) r fun t s' => r = (.ok (.k (.str t)), s') := by
    by_cases h3 : ∃ l, v = .tmpl l
    · obtain ⟨l, rfl⟩ := h3; exact ⟨fun k => k.1 l rfl _ ((tmplTextE W l s _).2 rfl), fun k => ⟨fun l' e t ht => by cases e; rw [(tmplTextE W l s t).1 ht]; exact k, fun h => absurd rfl (h _)⟩⟩
    · have hn : ∀ l, v ≠ .tmpl l := fun l e => h3 ⟨l, e⟩
      have e : singleText W v = W.repr v := by unfold singleText; cases v <;> first | rfl | exact absurd rfl (hn _)
      rw [e]; exact ⟨fun k => k.2 hn, fun k => ⟨fun l e => absurd e (hn l), fun _ => k⟩⟩
  have k2 := thenC (singleText W v) (fun t => (pure (.k (.str t)) : M (St × τ) V)) s r (fun t s' => r = (.ok (.k (.str t)), s')) fun _ _ => Iff.rfl
  exact ⟨fun k => k2.1 (key.1 (k.2 h2)), fun k => ⟨fun h => absurd h h2, fun _ => key.2 (k2.2 k)⟩⟩
/-- A dict with the keys of `l` in their order, and as values what `f` gives for the values of `l`, called in this order; the first exception passes. -/
def ValsIs {β : Type} (f : V → M (St × τ) V) (l : List (V × V)) (s : St × τ) (r : R β × (St × τ)) (k : List (V × V) → St × τ → Prop) : Prop :=
  Loop (fun p : V × V => f p.2) l s r fun bs s' => k ((l.map (·.1)).zip bs) s'
theorem mapVals_seq (f : V → M (St × τ) V) : ∀ l, mapVals f l = (seqM (fun p : V × V => f p.2) l >>= fun bs => pure ((l.map (·.1)).zip bs))
  | [] => rfl
  | (k, v) :: l => by unfold mapVals seqM; rw [mapVals_seq f l]; simp only [bindA, pureB]; rfl
theorem valsC {β : Type} (f : V → M (St × τ) V) (l : List (V × V)) (g : List (V × V) → M (St × τ) β) (s : St × τ) (r : R β × (St × τ)) (k : List (V × V) → St × τ → Prop) (h : ∀ a s, k a s ↔ r = g a s) : ValsIs f l s r k ↔ r = (mapVals f l >>= g) s := by
  unfold ValsIs; rw [loop_congr (fun bs s' => h _ s'), loop_iff (fun p : V × V => f p.2) (fun bs => g ((l.map (·.1)).zip bs)), mapVals_seq, bindA]; simp only [pureB]
/-- `annotations_to_string(annotations)`: a new dict with the same keys in their order; a value that is a str is the same object, and every other one has its `type_repr`. -/
def StringsIs (i : V × (St × τ)) (r : R V × (St × τ)) : Prop := Then (W.items i.1 i.2) r fun l s => ∀ f : V → M (St × τ) V, (∀ v s, (IsStr W v → f v s = (.ok v, s)) ∧ (¬ IsStr W v → ∀ t, TypeReprIs W (v, s) t → f v s = (t.1.map fun t => .k (.str t), t.2))) →
  ValsIs f l s r fun d s' => r = (.ok (.dict d), s')
theorem stringsE : OnlyP (StringsIs W) (fun i => toStrings W i.1 i.2) := by
  rintro ⟨v, s⟩ r; unfold StringsIs toStrings
  refine thenC (W.items v) _ s r _ fun l s => ?_
  have key : ∀ f : V → M (St × τ) V, (∀ v s, (IsStr W v → f v s = (.ok v, s)) ∧ (¬ IsStr W v → ∀ t, TypeReprIs W (v, s) t → f v s = (t.1.map fun t => .k (.str t), t.2))) ↔ f = (fun t => if isStrV W t then pure t else (do let x ← typeRepr W t; pure (.k (.str x)))) := fun f => by
    constructor
    · intro h; funext v s; obtain ⟨h1, h2⟩ := h v s; by_cases hs : IsStr W v
      · rw [h1 hs, if_pos ((isStr_iff W v).2 hs)]; rfl
      · rw [h2 hs _ ((typeReprE W (v, s) _).2 rfl), if_neg fun h => hs ((isStr_iff W v).1 h), bind_eq]; dsimp only; rcases typeRepr W v s with ⟨_ | _, _⟩ <;> rfl
    · rintro rfl v s; refine ⟨fun hs => by show (if isStrV W v = true then _ else _ : M (St × τ) V) s = _; rw [if_pos ((isStr_iff W v).2 hs)]; rfl, fun hs t ht => ?_⟩
      have := (typeReprE W (v, s) t).1 ht; subst this; show (if isStrV W v = true then _ else _ : M (St × τ) V) s = _; rw [if_neg fun h => hs ((isStr_iff W v).1 h), bind_eq]; dsimp only; rcases typeRepr W v s with ⟨_ | _, _⟩ <;> rfl
  simp only [key, forall_eq]; exact valsC _ l (fun r => pure (.dict r)) s r _ fun _ _ => Iff.rfl

/-! ### `get_annotate_from_class_namespace` -/

/-- `obj['__annotate__']`; if this is a KeyError, `obj.get('__annotate_func__', None)`; another exception passes. `item` and `get` are any methods. -/
def NamespaceIs {σ : Type} (isa : String → String → Bool) (item : PStr → M σ V) (get : PStr → V → M σ V) (s : σ) (r : R V × σ) : Prop :=
  Try isa "KeyError" (item (cs "__annotate__") s) r (fun v s' => r = (.ok v, s')) fun _ s' => r = get (cs "__annotate_func__") (.k .none) s'
theorem namespaceE {σ : Type} (isa) (item : PStr → M σ V) (get : PStr → V → M σ V) : OnlyP (NamespaceIs isa item get) (fromNamespace isa item get) := fun s r => by
  unfold NamespaceIs fromNamespace; rw [tryC (f := fun v s => (.ok v, s)) (g := fun _ s => get (cs "__annotate_func__") (.k .none) s) (h := fun _ _ => Iff.rfl) (h' := fun _ _ => Iff.rfl)]
  rcases item (cs "__annotate__") s with ⟨_ | _, _⟩ <;> rfl

/-! ### `_build_closure` -/

/-- The contents of the cells, the function, `owner`, `is_class`, the number of the dict, and `allow_evaluation`. -/
abbrev ClosureIn := (Nat → Option V) × Fn × Option Nat × V × Nat × Bool × St
/-- For a function without cells: None and None, and nothing changes. Or else a cell for each cell, and the dict of the free names with their cells. With `allow_evaluation` a cell that is not empty is kept; every other one is a new cell with a new stringifier for its name, which knows the cell, `owner`, `is_class`, the globals of the function and the dict, and has no other names. The new stringifiers are the last objects and are appended to `stringifiers` in the order of the names; nothing else changes, also not the cells. -/
def ClosureIs (i : ClosureIn) (r : (Option (List Cl) × Cell) × St) : Prop := let (contents, f, owner, isClass, d, allow, s) := i
  let kept := fun (p : PStr × Nat) => allow && (contents p.2).isSome; let cells := f.freevars.zip f.closure; let news := cells.filter fun p => !kept p
  (f.closure = [] → r = ((none, .none), s)) ∧ (f.closure ≠ [] → ∃ l : List Cl, r.1 = (some l, .dict cells) ∧ l.length = cells.length ∧
    (∀ (j : Nat) p, cells[j]? = some p → (kept p = true → l[j]? = some (.old p.2)) ∧ (kept p = false → l[j]? = some (.new (.st (s.frs.length + ((cells.take j).filter fun p => !kept p).length))))) ∧
    r.2.frs = s.frs ++ news.map (fun p => { isRef := false, node := .name p.1, cell := .cell p.2, owner := owner, globals := some f.globals, isClass := isClass, sd := some d }) ∧
    r.2.sds = s.sds.set d { s.sd d with made := (s.sd d).made ++ List.range' s.frs.length news.length })
theorem closeLoop_spec (contents : Nat → Option V) (g : Nat) (owner : Option Nat) (isClass : V) (d : Nat) (allow : Bool) : ∀ (cells : List (PStr × Nat)) (s : St), let r := closeLoop contents g owner isClass d allow cells s; let kept := fun (p : PStr × Nat) => allow && (contents p.2).isSome
    r.1.length = cells.length ∧ (∀ (j : Nat) p, cells[j]? = some p → (kept p = true → r.1[j]? = some (.old p.2)) ∧ (kept p = false → r.1[j]? = some (.new (.st (s.frs.length + ((cells.take j).filter fun p => !kept p).length))))) ∧
    r.2.frs = s.frs ++ (cells.filter fun p => !kept p).map (fun p => { isRef := false, node := .name p.1, cell := .cell p.2, owner := owner, globals := some g, isClass := isClass, sd := some d }) ∧
    r.2.sds = s.sds.set d { s.sd d with made := (s.sd d).made ++ List.range' s.frs.length (cells.filter fun p => !kept p).length }
  | [], s => by
    refine ⟨rfl, fun j p h => by simp at h, by simp [closeLoop], ?_⟩
    apply List.ext_getElem?; intro j; by_cases h : j = d
    · subst h; by_cases hl : j < s.sds.length
      · rw [List.getElem?_set_self hl]; simp [closeLoop, St.sd, List.getD, List.getElem?_eq_getElem hl]
      · rw [List.getElem?_eq_none (by show s.sds.length ≤ j; omega), List.getElem?_eq_none (by simpa using hl)]
    · rw [List.getElem?_set_ne (Ne.symm h)]; rfl
  | (n, c) :: cells, s => by
    dsimp only
    by_cases hk : (allow && (contents c).isSome) = true
    · have hk' : allow = true ∧ (contents c).isSome = true := by simpa using hk
      obtain ⟨h1, h2, h3, h4⟩ := closeLoop_spec contents g owner isClass d allow cells s
      have e : closeLoop contents g owner isClass d allow ((n, c) :: cells) s = (.old c :: (closeLoop contents g owner isClass d allow cells s).1, (closeLoop contents g owner isClass d allow cells s).2) := by
        conv => lhs; unfold closeLoop closeCell
        dsimp only; rw [if_pos hk']
      rw [e]; refine ⟨by simp [h1], fun j p h => ?_, by rw [h3, List.filter_cons_of_neg (by simp [hk'])], by rw [h4, List.filter_cons_of_neg (by simp [hk'])]⟩
      cases j with
      | zero => cases h; exact ⟨fun _ => rfl, fun h => by dsimp only at h; rw [hk] at h; cases h⟩
      | succ j => obtain ⟨a, b⟩ := h2 j p h; exact ⟨a, fun h => by rw [List.take_succ_cons, List.filter_cons_of_neg (by simp [hk'])]; exact b h⟩
    · have hk' : ¬ (allow = true ∧ (contents c).isSome = true) := by simpa using hk
      let s1 := (s.add { isRef := false, node := .name n, cell := .cell c, owner := owner, globals := some g, isClass := isClass, sd := some d }).setSd d { s.sd d with made := (s.sd d).made ++ [s.frs.length] }
      obtain ⟨h1, h2, h3, h4⟩ := closeLoop_spec contents g owner isClass d allow cells s1
      have e : closeLoop contents g owner isClass d allow ((n, c) :: cells) s = (.new (.st s.frs.length) :: (closeLoop contents g owner isClass d allow cells s1).1, (closeLoop contents g owner isClass d allow cells s1).2) := by
        conv => lhs; unfold closeLoop closeCell
        dsimp only; rw [if_neg hk']
      have hf : (fun p : PStr × Nat => !(allow && (contents p.2).isSome)) (n, c) = true := by show (!(allow && (contents c).isSome)) = true; rw [Bool.eq_false_iff.2 hk]; rfl
      have hl : s1.frs.length = s.frs.length + 1 := by simp [s1, St.add, St.setSd]
      rw [e]; refine ⟨by simp [h1], fun j p h => ?_, ?_, ?_⟩
      · cases j with
        | zero => cases h; exact ⟨fun h => absurd h hk, fun _ => rfl⟩
        | succ j =>
          obtain ⟨a, b⟩ := h2 j p h; refine ⟨a, fun h => ?_⟩
          rw [List.take_succ_cons, List.filter_cons_of_pos (p := fun p : PStr × Nat => !(allow && (contents p.2).isSome)) hf]; refine (b h).trans ?_; rw [hl]; simp only [List.length_cons, Nat.add_assoc, Nat.add_comm 1]
      · dsimp only; rw [h3, List.filter_cons_of_pos (p := fun p : PStr × Nat => !(allow && (contents p.2).isSome)) hf]; simp [s1, St.add, St.setSd]
      · dsimp only; rw [h4, List.filter_cons_of_pos (p := fun p : PStr × Nat => !(allow && (contents p.2).isSome)) hf, hl, List.length_cons, List.range'_succ]
        apply List.ext_getElem?; intro j; by_cases h : j = d
        · subst h; by_cases hlt : j < s.sds.length
          · rw [List.getElem?_set_self (by simpa [s1, St.add, St.setSd] using hlt), List.getElem?_set_self hlt]; simp [s1, St.sd, St.add, St.setSd, List.getD, hlt]
          · rw [List.getElem?_eq_none (by simpa [s1, St.add, St.setSd] using hlt), List.getElem?_eq_none (by simpa using hlt)]
        · rw [List.getElem?_set_ne (Ne.symm h), List.getElem?_set_ne (Ne.symm h)]; show (s.sds.set d _)[j]? = _; rw [List.getElem?_set_ne (Ne.symm h)]
theorem closureE : OnlyP ClosureIs (fun i => buildClosure i.1 i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2.1 i.2.2.2.2.2.1 i.2.2.2.2.2.2) := by
  rintro ⟨contents, f, owner, isClass, d, allow, s⟩ r; unfold ClosureIs buildClosure; dsimp only
  obtain ⟨h1, h2, h3, h4⟩ := closeLoop_spec contents f.globals owner isClass d allow (f.freevars.zip f.closure) s
  by_cases h : f.closure = []
  · rw [if_pos h]; exact ⟨fun k => k.1 h, fun k => ⟨fun _ => k, fun h' => absurd h h'⟩⟩
  · rw [if_neg h]; constructor
    · intro k; obtain ⟨l, k1, k2, k3, k4, k5⟩ := k.2 h
      have hl : l = (closeLoop contents f.globals owner isClass d allow (f.freevars.zip f.closure) s).1 := by
        apply List.ext_getElem?; intro j; cases hj : (f.freevars.zip f.closure)[j]? with
        | none => rw [List.getElem?_eq_none_iff] at hj; rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
        | some p =>
          obtain ⟨a, b⟩ := k3 j p hj; obtain ⟨a', b'⟩ := h2 j p hj
          cases hk : (allow && (contents p.2).isSome) with
          | true => rw [a hk, a' hk]
          | false => rw [b hk, b' hk]
      rw [← h3] at k4; rw [← h4] at k5; obtain ⟨r1, ⟨r2, r3⟩⟩ := r; dsimp only at k1 k4 k5; subst k1 k4 k5 hl; rfl
    · rintro rfl; exact ⟨fun h' => absurd h' h, fun _ => ⟨_, rfl, h1, h2, h3, h4⟩⟩

/-! ### The annotations of an object -/

/-- The check for a dict. `none` is None. -/
def DictOr (obj ann : V) (text : String) (s : St × τ) (r : R (Option V) × (St × τ)) : Prop := ((W.asDict ann s).isSome = true → r = (.ok (some ann), s)) ∧ (¬ (W.asDict ann s).isSome = true → Then (W.repr obj s) r fun t s' => r = (.error ("ValueError", t ++ cs text), s'))
def dictOrM (obj ann : V) (text : String) : M (St × τ) (Option V) := fun s => if (W.asDict ann s).isSome = true then (.ok (some ann), s) else (W.repr obj >>= fun t => valueErr (t ++ cs text)) s
theorem dictOrC (obj ann : V) (text : String) (s : St × τ) (r) : DictOr W obj ann text s r ↔ r = dictOrM W obj ann text s :=
  iteC Iff.rfl (thenC (W.repr obj) _ s r _ fun _ _ => Iff.rfl)
/-- `_get_dunder_annotations(obj)`. For a class the descriptor of `type` is asked and not the attribute, so a class without its own annotations does not give those of a base; an AttributeError is None. For another object `getattr(obj, '__annotations__', None)`, and None is None. What is then no dict is a ValueError with the repr of the object; a dict is given back as it is, not a copy. -/
def DunderIs (i : V × (St × τ)) (r : R (Option V) × (St × τ)) : Prop := let (obj, s) := i
  (W.isType obj = true → Try W.isa "AttributeError" (W.baseAnn obj s) r (fun ann s' => DictOr W obj ann ".__annotations__ is neither a dict nor None" s' r) fun _ s' => r = (.ok none, s')) ∧
  (¬ W.isType obj = true → Then (W.getattr obj (cs "__annotations__") s) r fun a s' => (a = none ∨ a = some (.k .none) → r = (.ok none, s')) ∧ ∀ ann, a = some ann → ann ≠ .k .none → DictOr W obj ann ".__annotations__ is neither a dict nor None" s' r)
theorem getOr_eq (x : V) (n : String) : getOr W x n = (W.getattr x (cs n) >>= fun a => pure (a.getD (.k .none))) := rfl
theorem noneC {β : Type} (a : Option V) (r : β) (x : β) (f : V → β) (B : V → Prop) (h : ∀ v, B v ↔ r = f v) : ((a = none ∨ a = some (.k .none) → r = x) ∧ ∀ ann, a = some ann → ann ≠ .k .none → B ann) ↔ r = if a.getD (.k .none) = .k .none then x else f (a.getD (.k .none)) := by
  cases a with
  | none => simp
  | some v => by_cases hv : v = .k .none <;> simp [hv, h]
theorem iteApp {σ α : Type} (P : Prop) [Decidable P] (a b : M σ α) (s : σ) : (if P then a else b) s = if P then a s else b s := by split <;> rfl
theorem dunderE : OnlyP (DunderIs W) (fun i => dunder W i.1 i.2) := by
  rintro ⟨obj, s⟩ r; unfold DunderIs dunder; dsimp only
  let t := ".__annotations__ is neither a dict nor None"
  refine iteC (Iff.trans (tryC _ _ _ _ _ _ _ _ (fun ann s' => dictOrC W obj ann _ s' r) (fun _ _ => Iff.rfl)) ?_)
    (Iff.trans (thenC (W.getattr obj (cs "__annotations__")) (fun a => if a.getD (.k .none) = .k .none then pure none else dictOrM W obj (a.getD (.k .none)) t) s r _ fun a s' => ?_) ?_)
  · rcases W.baseAnn obj s with ⟨_ | _, _⟩ <;> exact Iff.rfl
  · rw [iteApp]; exact noneC a r _ (fun v => dictOrM W obj v t s') _ fun v => dictOrC W obj v _ s' r
  · rw [getOr_eq, bindA]; exact Iff.rfl
end PyLean.CoreLibs.AnnotLib
