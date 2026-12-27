import PyLean.TextLibs.Pp.PrintersSpec

/-! `_safe_repr`, Lib/pprint.py:818-945, CPython 3.15.2, on any objects, and what it does on every path. -/

namespace PyLean.TextLibs.Pp

open PyLean PyLean.CoreLibs.Cli

/-- What `_safe_repr` asks of the type of an object, by `in _builtin_scalars`, `issubclass` and `is` on `typ.__repr__`: the first of the tests that
holds. None of them runs code of the object. -/
inductive Kind where
  /-- `typ in _builtin_scalars` -/
  | scalar
  /-- a subclass of `int`, `dict`, `frozendict`, `list` or `tuple` that has the `__repr__` of it -/
  | int
  | dict
  | frozendict
  | list
  | tuple
  /-- a subclass of `MappingView` whose `__repr__` is in `_view_reprs`; whether it is one of a view of items, and `hasattr(typ, "_mapping")` -/
  | view (items : Bool) (mapping : Bool)
  | other
  deriving DecidableEq

structure World3 (U O : Type) extends World2 U O where
  kind : O → Kind
  /-- `f"{o:_d}"` -/
  grouped : O → M U O T
  /-- `level >= o`, and its truth -/
  geLevel : Int → O → M U O Bool
  /-- `", ".join(l)` -/
  join : List O → M U O T
  /-- `hasattr(o, "_mapping")` -/
  hasMapping : O → M U O Bool
  /-- `typ.__name__` is `typeName`. `not rep.startswith('<')` -/
  notAngle : O → M U O O

section
variable {U O : Type} (W : World3 U O)
abbrev Tri (O : Type) := O × O × O

/-- `maxlevels and level >= maxlevels` -/
def tooDeep (maxlevels : O) (level : Int) : M U O Bool := do
  if (← W.truth maxlevels) = true then W.geLevel level maxlevels else return false
/-- `a and b and c`, for `and` of two objects `a and b` -/
def andO (a b : O) : M U O O := do if (← W.truth a) = true then return b else return a
/-- The variables of the loops: `components`, `readable`, `recursive`. -/
structure Acc (O : Type) where
  comps : List O := []
  readable : O
  recursive : Bool := false
/-- `for x in it: body` -/
def accLoop (body : O → Acc O → M U O (Acc O)) (it : O) : Nat → Acc O → M U O (Acc O)
  | 0, _ => raise .modelFuel
  | n + 1, a => do
    match ← W.next it with
    | none => return a
    | some x =>
      let a ← body x a
      accLoop body it n a
/-- :859-867 -/
def dictBody (fmt : O → M U O (Tri O)) (x : O) (a : Acc O) : M U O (Acc O) := do
  let (k, v) ← W.unpack x
  let p ← fmt k
  let q ← fmt v
  let s ← W.text p.1
  let t ← W.text q.1
  let r ← if (← W.truth a.readable) = true then andO W p.2.1 q.2.1 else pure a.readable
  let c ← if (← W.truth p.2.2) = true then pure true else W.truth q.2.2
  return ⟨a.comps ++ [W.str (s ++ cs ": " ++ t)], r, a.recursive || c⟩
/-- :897-904 -/
def listBody (fmt : O → M U O (Tri O)) (x : O) (a : Acc O) : M U O (Acc O) := do
  let p ← fmt x
  let r ← W.truth p.2.1
  let c ← W.truth p.2.2
  return ⟨a.comps ++ [p.1], if r = true then a.readable else W.bool false, a.recursive || c⟩
/-- :934-940 -/
def viewBody (fmt : O → M U O (Tri O)) (x : O) (a : Acc O) : M U O (Acc O) := do
  let p ← fmt x
  let r ← andO W a.readable p.2.1
  let c ← W.truth p.2.2
  return ⟨a.comps ++ [p.1], r, a.recursive || c⟩

/-- `context[objid] = 1`, the loop over `items`, `del context[objid]` -/
def within (o ctx : O) (items : M U O O) (body : O → Acc O → M U O (Acc O)) (fuel : Nat) : M U O (Acc O) := do
  W.add ctx (W.id o)
  let l ← items
  let it ← W.iter l
  let a ← accLoop W body it fuel ⟨[], W.bool true, false⟩
  W.del ctx (W.id o)
  return a
/-- Too deep: `deep`, not readable, and recursive if the object is in the context. In the context: a recursion. Else the rest. -/
def guard (o ctx maxlevels : O) (level : Int) (deep : M U O O) (rest : M U O (Tri O)) : M U O (Tri O) := do
  if (← tooDeep W maxlevels level) = true then
    let t ← deep
    let b ← W.has ctx (W.id o)
    return (t, W.bool false, W.bool b)
  else if (← W.has ctx (W.id o)) = true then
    let t ← recursion W.toWorld o
    return (t, W.bool false, W.bool true)
  else rest
/-- `f"{object.__class__.__name__}({t})"` for a frozendict, else `t` -/
def frozen (b : Bool) (o : O) (t : T) : M U O O := do
  if b = true then
    let n ← W.clsName o
    return W.str (n ++ [40] ++ t ++ [41])
  else return W.str t

/-- `_safe_repr`; `S` is `self.format` -/
def safeReprB (S : O → O → O → Int → M U O (Tri O)) (fuel : Nat) (o ctx maxlevels : O) (level : Int) : M U O (Tri O) := do
  let yes (r : M U O O) : M U O (Tri O) := do
    let t ← r
    return (t, W.bool true, W.bool false)
  let fmt (x : O) : M U O (Tri O) := S x ctx maxlevels (level + 1)
  let dict (b : Bool) : M U O (Tri O) := do
    if (← W.truth o) = false then yes (if b = true then frozen W true o [] else return W.str (cs "{}"))
    else guard W o ctx maxlevels level (frozen W b o (cs "{...}")) do
      let a ← within W o ctx (itemsOf W.toWorld2 o) (dictBody W fmt) fuel
      let t ← W.join a.comps
      let t ← frozen W b o ([123] ++ t ++ [125])
      return (t, a.readable, W.bool a.recursive)
  let seq (l r : T) : M U O (Tri O) := guard W o ctx maxlevels level (return W.str (l ++ cs "..." ++ r)) do
    let a ← within W o ctx (pure o) (listBody W fmt) fuel
    let t ← W.join a.comps
    return (W.str (l ++ t ++ r), a.readable, W.bool a.recursive)
  match W.kind o with
  | .scalar => yes (W.reprO o)
  | .int => if (← W.truth (← get (·.underscore))) = true then yes (do return W.str (← W.grouped o)) else yes (W.reprO o)
  | .dict => dict false
  | .frozendict => dict true
  | .list => if (← W.truth o) = false then yes (return W.str (cs "[]")) else seq [91] [93]
  | .tuple =>
    if (← W.len o) = 1 then seq [40] (cs ",)")
    else if (← W.truth o) = false then yes (return W.str (cs "()")) else seq [40] [41]
  | .view items mapping => guard W o ctx maxlevels level (return W.str (cs "{...}")) do
    if (← W.hasMapping o) = true then
      let m ← W.attr "_mapping" o
      let r ← S m ctx maxlevels level
      let n ← W.typeName o
      let t ← W.text r.1
      return (W.str (n ++ [40] ++ t ++ [41]), r.2.1, r.2.2)
    else if mapping = true then yes (W.reprO o)
    else
      let l ← if (← W.truth (← get (·.sort))) = true then W.sorted items o else pure o
      let a ← within W o ctx (pure l) (viewBody W fmt) fuel
      let n ← W.typeName o
      let t ← W.join a.comps
      return (W.str (n ++ cs "([" ++ t ++ cs "])"), a.readable, W.bool a.recursive)
  | .other =>
    let r ← W.reprO o
    let b ← if (← W.truth r) = true then W.notAngle r else pure r
    return (r, b, W.bool false)
end

/-! ### The statement -/

section
variable {U O β : Type} (W : World3 U O)

/-- `a`, if it is false, else `b`. -/
def AndO (a b : O) (s : PS U O) (R : Res U O β) (k : O → PS U O → Prop) : Prop := Then (W.truth a s) R fun x s => if x = true then k b s else k a s
/-- The next step is a loop of at most `n` rounds over what `it` gives; `round` is one, from the variables so far. -/
def Rounds (round : O → Acc O → PS U O → (Acc O → PS U O → Prop) → Prop) (it : O) (R : Res U O β) (k : Acc O → PS U O → Prop) : Nat → Acc O → PS U O → Prop
  | 0, _, s => Err R .modelFuel s
  | n + 1, a, s => Then (W.next it s) R fun x s => match x with
    | none => k a s
    | some x => round x a s (Rounds round it R k n)
/-- The `id` of the object is in the context during the loop. It stays there after an exception. -/
def Inside (o ctx : O) (items : PS U O → (O → PS U O → Prop) → Prop) (round : O → Acc O → PS U O → (Acc O → PS U O → Prop) → Prop) (fuel : Nat) (s : PS U O) (R : Res U O β)
    (k : Acc O → PS U O → Prop) : Prop :=
  Then (W.add ctx (W.id o) s) R fun _ s => items s fun l s => Then (W.iter l s) R fun it s =>
    Rounds W round it R (fun a s => Then (W.del ctx (W.id o) s) R fun _ s => k a s) fuel ⟨[], W.bool true, false⟩ s
/-- `deep` is asked for the text if `maxlevels` is true and `level >= maxlevels`. -/
def Guarded (o ctx maxlevels : O) (level : Int) (deep : PS U O → (O → PS U O → Prop) → Prop) (s : PS U O) (R : Res U O (Tri O)) (rest : PS U O → Prop) : Prop :=
  let known (s : PS U O) : Prop := Then (W.has ctx (W.id o) s) R fun b s =>
    if b = true then Then (recursion W.toWorld o s) R fun t s => Ret R (t, W.bool false, W.bool true) s else rest s
  Then (W.truth maxlevels s) R fun m s =>
    if m = true then Then (W.geLevel level maxlevels s) R fun d s =>
      if d = true then deep s fun t s => Then (W.has ctx (W.id o) s) R fun b s => Ret R (t, W.bool false, W.bool b) s else known s
    else known s
/-- A text, for a frozendict in parentheses behind the name of the class. -/
def Frozen (b : Bool) (o : O) (t : T) (s : PS U O) (R : Res U O β) (k : O → PS U O → Prop) : Prop :=
  if b = true then Named W.toWorld2 o s R fun n s => k (W.str (n ++ cs "(" ++ t ++ cs ")")) s else k (W.str t) s

/-- The triple `(text, readable, recursive)`, by the kind of the object. -/
def SafeReprSteps (S : O → O → O → Int → M U O (Tri O)) (fuel : Nat) (x : O × O × O × Int) (s : PS U O) (R : Res U O (Tri O)) : Prop :=
  let (o, ctx, maxlevels, level) := x
  let yes (t : O) (s : PS U O) : Prop := Ret R (t, W.bool true, W.bool false) s
  let fmt (x : O) (s : PS U O) (k : Tri O → PS U O → Prop) : Prop := Then (S x ctx maxlevels (level + 1) s) R k
  let dict (b : Bool) : Prop := Then (W.truth o s) R fun t s =>
    if t = false then (if b = true then Frozen W true o [] s R yes else yes (W.str (cs "{}")) s)
    else Guarded W o ctx maxlevels level (Frozen W b o (cs "{...}") · R) s R fun s =>
      -- `key: value`; readable if all are; recursive if one is
      Inside W o ctx (Items W.toWorld2 o · R) (fun x a s next => Then (W.unpack x s) R fun kv s => fmt kv.1 s fun p s => fmt kv.2 s fun q s =>
          Then (W.text p.1 s) R fun t s => Then (W.text q.1 s) R fun u s =>
            let rest (r : O) (s : PS U O) : Prop :=
              let go (c : Bool) (s : PS U O) : Prop := next ⟨a.comps ++ [W.str (t ++ cs ": " ++ u)], r, a.recursive || c⟩ s
              Then (W.truth p.2.2 s) R fun c s => if c = true then go true s else Then (W.truth q.2.2 s) R go
            Then (W.truth a.readable s) R fun x s => if x = true then AndO W p.2.1 q.2.1 s R rest else rest a.readable s) fuel s R fun a s =>
        Then (W.join a.comps s) R fun t s => Frozen W b o (cs "{" ++ t ++ cs "}") s R fun t s => Ret R (t, a.readable, W.bool a.recursive) s
  let seq (l r : T) (s : PS U O) : Prop := Guarded W o ctx maxlevels level (fun s k => k (W.str (l ++ cs "..." ++ r)) s) s R fun s =>
    Inside W o ctx (fun s k => k o s) (fun x a s next => fmt x s fun p s => Then (W.truth p.2.1 s) R fun r s => Then (W.truth p.2.2 s) R fun c s =>
        next ⟨a.comps ++ [p.1], if r = true then a.readable else W.bool false, a.recursive || c⟩ s) fuel s R fun a s =>
      Then (W.join a.comps s) R fun t s => Ret R (W.str (l ++ t ++ r), a.readable, W.bool a.recursive) s
  match W.kind o with
  | .scalar => Then (W.reprO o s) R yes
  | .int => Then (W.truth s.underscore s) R fun u s => if u = true then Then (W.grouped o s) R fun t s => yes (W.str t) s else Then (W.reprO o s) R yes
  | .dict => dict false
  | .frozendict => dict true
  | .list => Then (W.truth o s) R fun t s => if t = false then yes (W.str (cs "[]")) s else seq (cs "[") (cs "]") s
  | .tuple => Then (W.len o s) R fun n s => if n = 1 then seq (cs "(") (cs ",)") s else Then (W.truth o s) R fun t s =>
    if t = false then yes (W.str (cs "()")) s else seq (cs "(") (cs ")") s
  | .view items mapping => Guarded W o ctx maxlevels level (fun s k => k (W.str (cs "{...}")) s) s R fun s => Then (W.hasMapping o s) R fun m s =>
    if m = true then
      -- the mapping behind the view, at the same level
      Then (W.attr "_mapping" o s) R fun m s => Then (S m ctx maxlevels level s) R fun r s => Then (W.typeName o s) R fun n s => Then (W.text r.1 s) R fun t s =>
        Ret R (W.str (n ++ cs "(" ++ t ++ cs ")"), r.2.1, r.2.2) s
    else if mapping = true then Then (W.reprO o s) R yes
    else
      let entries (l : O) (s : PS U O) : Prop := Inside W o ctx (fun s k => k l s) (fun x a s next => fmt x s fun p s => AndO W a.readable p.2.1 s R fun r s =>
          Then (W.truth p.2.2 s) R fun c s => next ⟨a.comps ++ [p.1], r, a.recursive || c⟩ s) fuel s R fun a s =>
        Then (W.typeName o s) R fun n s => Then (W.join a.comps s) R fun t s => Ret R (W.str (n ++ cs "([" ++ t ++ cs "])"), a.readable, W.bool a.recursive) s
      Then (W.truth s.sort s) R fun b s => if b = true then Then (W.sorted items o s) R entries else entries o s
  | .other => Then (W.reprO o s) R fun r s => Then (W.truth r s) R fun x s =>
    if x = true then Then (W.notAngle r s) R fun b s => Ret R (r, b, W.bool false) s else Ret R (r, r, W.bool false) s
end

section
variable {U O β : Type} (W : World3 U O)
set_option allowUnsafeReducibility true in
attribute [local reducible] XM

theorem andO_iff (a b : O) (s : PS U O) (R : Res U O β) (k : O → PS U O → Prop) : Then (andO W a b s) R k ↔ AndO W a b s R k := by steps [andO, AndO]
theorem frozen_iff (b : Bool) (o : O) (t : T) (s : PS U O) (R : Res U O β) (k : O → PS U O → Prop) : Then (frozen W b o t s) R k ↔ Frozen W b o t s R k := by
  steps [frozen, Frozen, Named]; exact Iff.rfl
theorem rounds_iff {body : O → Acc O → M U O (Acc O)} {round : O → Acc O → PS U O → (Acc O → PS U O → Prop) → Prop} {it : O} {R : Res U O β} {k : Acc O → PS U O → Prop}
    (h : ∀ x a s k, Then (body x a s) R k ↔ round x a s k) : ∀ (n : Nat) (a : Acc O) (s : PS U O), Then (accLoop W body it n a s) R k ↔ Rounds W round it R k n a s
  | 0, a, s => by steps [accLoop, Rounds]
  | n + 1, a, s => by
    steps [accLoop, Rounds]
    refine then_congr fun x s => ?_
    cases x with
    | none => steps []
    | some x =>
      steps [h]
      have : (fun a s => Then (accLoop W body it n a s) R k) = Rounds W round it R k n := by funext a s; exact propext (rounds_iff h n a s)
      rw [this]
theorem inside_iff {o ctx : O} {items : M U O O} {items' : PS U O → (O → PS U O → Prop) → Prop} {body : O → Acc O → M U O (Acc O)}
    {round : O → Acc O → PS U O → (Acc O → PS U O → Prop) → Prop} {fuel : Nat} {s : PS U O} {R : Res U O β} {k : Acc O → PS U O → Prop}
    (hi : ∀ s k, Then (items s) R k ↔ items' s k) (h : ∀ x a s k, Then (body x a s) R k ↔ round x a s k) :
    Then (within W o ctx items body fuel s) R k ↔ Inside W o ctx items' round fuel s R k := by
  steps [within, Inside, hi]
  have : ∀ (it : O) (s : PS U O), (Then (accLoop W body it fuel ⟨[], W.bool true, false⟩ s) R fun a s => Then (W.del ctx (W.id o) s) R fun _ s => k a s) ↔ _ := fun it s =>
    rounds_iff W h fuel _ s
  simp only [this]
theorem guard_iff {o ctx maxlevels : O} {level : Int} {deep : M U O O} {deep' : PS U O → (O → PS U O → Prop) → Prop} {rest : M U O (Tri O)} {rest' : PS U O → Prop}
    {s : PS U O} {R : Res U O (Tri O)} (hd : ∀ s k, Then (deep s) R k ↔ deep' s k) (hr : ∀ s, Then (rest s) R (fun a s => R = (.ok a, s)) ↔ rest' s) :
    Then (guard W o ctx maxlevels level deep rest s) R (fun a s => R = (.ok a, s)) ↔ Guarded W o ctx maxlevels level deep' s R rest' := by
  steps [guard, Guarded, tooDeep, hd, hr]
  refine then_congr fun m s => ?_
  cases m <;> simp

theorem safeRepr_only (S : O → O → O → Int → M U O (Tri O)) (fuel : Nat) : Only (SafeReprSteps W S fuel) (fun x => safeReprB W S fuel x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  rintro ⟨o, ctx, maxlevels, level⟩ s R
  rw [← then_last]
  have hdict : ∀ (f : O → M U O (Tri O)) (x : O) (a : Acc O) (s : PS U O) (k : Acc O → PS U O → Prop), Then (dictBody W f x a s) R k ↔ _ := fun f x a s k => by
    steps [dictBody, andO_iff]; exact Iff.rfl
  have hlist : ∀ (f : O → M U O (Tri O)) (x : O) (a : Acc O) (s : PS U O) (k : Acc O → PS U O → Prop), Then (listBody W f x a s) R k ↔ _ := fun f x a s k => by
    steps [listBody]; exact Iff.rfl
  have hview : ∀ (f : O → M U O (Tri O)) (x : O) (a : Acc O) (s : PS U O) (k : Acc O → PS U O → Prop), Then (viewBody W f x a s) R k ↔ _ := fun f x a s k => by
    steps [viewBody, andO_iff]; exact Iff.rfl
  unfold safeReprB SafeReprSteps
  dsimp only
  cases hk : W.kind o with
  | scalar => steps []
  | int => steps []
  | other => steps []
  | dict =>
    steps []
    refine then_congr fun t s => ite_iff Iff.rfl (guard_iff W (fun s k => frozen_iff W _ _ _ _ _ _) fun s => ?_).symm
    steps []
    refine (inside_iff W (fun s k => items_iff W.toWorld2 o s R k) (hdict _)).trans ?_
    try steps [frozen_iff]
    try exact Iff.rfl
  | frozendict =>
    steps [frozen_iff]
    refine then_congr fun t s => ite_iff Iff.rfl (guard_iff W (fun s k => frozen_iff W _ _ _ _ _ _) fun s => ?_).symm
    steps []
    refine (inside_iff W (fun s k => items_iff W.toWorld2 o s R k) (hdict _)).trans ?_
    try steps [frozen_iff]
    try exact Iff.rfl
  | list =>
    steps []
    refine then_congr fun t s => ite_iff Iff.rfl (guard_iff W (fun s k => then_pure ..) fun s => ?_).symm
    steps []
    exact inside_iff W (fun s k => then_pure ..) (hlist _)
  | tuple =>
    steps []
    refine then_congr fun n s => ite_iff (guard_iff W (fun s k => then_pure ..) fun s => ?_).symm
      (then_congr fun t s => ite_iff Iff.rfl (guard_iff W (fun s k => then_pure ..) fun s => ?_).symm) <;>
    · steps []
      exact inside_iff W (fun s k => then_pure ..) (hlist _)
  | view items mapping =>
    dsimp only
    refine (guard_iff W (fun s k => then_pure ..) fun s => ?_).symm
    steps []
    refine then_congr fun m s => ite_iff Iff.rfl (ite_iff Iff.rfl (then_congr fun b s => ite_iff (then_congr fun l s => ?_) ?_)) <;>
    exact inside_iff W (fun s k => then_pure ..) (hview _)
end

end PyLean.TextLibs.Pp
