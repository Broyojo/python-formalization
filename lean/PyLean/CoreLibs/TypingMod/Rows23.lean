import PyLean.CoreLibs.TypingMod.Rows22
import PyLean.CoreLibs.TypingMod.Attrs

/-! What the registry names for Lib/typing.py, twenty-third part: the attributes of a new alias, the decorator `_tp_cache`, the pairs of Literal, the results of the decorators, NewType with `|`, and the globals after `__getattr__`. -/

namespace PyLean.CoreLibs.TypingMod

open PyLean.CoreLibs.Cli (PStr cs)
open PyLean.CoreLibs.InspectMod (OnlyP notOnlyP)

variable (E : Env)

/-! ### The attributes of a new alias -/

/-- `_BaseGenericAlias.__init__`: exactly four assignments, in this order. -/
def BaseAttrsIs (i : Ob × Bool × Option PStr) (r : Attrs) : Prop := ∃ b n, r = [(cs "_inst", b), (cs "_name", n), (cs "__origin__", i.1), (cs "__slots__", .none)] ∧
  (i.2.1 = true → b = .val 1 1) ∧ (i.2.1 = false → b = .val 0 1) ∧ (i.2.2 = none → n = .none) ∧ ∀ s, i.2.2 = some s → n = .str s
theorem baseAttrsE : OnlyP BaseAttrsIs (fun i => baseAttrs i.1 i.2.1 i.2.2) := by
  rintro ⟨o, b, n⟩ r; unfold BaseAttrsIs baseAttrs boolOb strOr; cases b <;> cases n <;> simp <;> constructor <;> intro h <;> first | (obtain ⟨_, _, h, rfl, rfl⟩ := h; exact h) | exact ⟨_, _, h, rfl, rfl⟩
/-- `origin`, `args`, `inst`, `name`, and the outcome of `origin.__module__`. -/
abbrev GenAttrIn := Ob × Ob × Bool × Option PStr × R Ob
/-- `_GenericAlias.__init__`: the four of the base class; `__args__` is the tuple of the arguments, or of the one argument that is no tuple, with `...` for each `_TypingEllipsis`; `__parameters__` is the tuple that `_collect_type_parameters` gives for the arguments as they came, with the order of defaults enforced for Generic and Protocol, and its exception passes; and, for None or an empty text as the name, `__module__` is that of the origin, whose exception passes. -/
def GenAttrsIs (i : GenAttrIn) (r : R Attrs) : Prop := let (origin, args, inst, name, module) := i
  ∀ a l as, BaseAttrsIs (origin, inst, name) a → (∀ m, args = .tup m → l = m) → ((∀ m, args ≠ .tup m) → l = [args]) → Each (fun a b => (a = typingEll → b = .ell) ∧ (a ≠ typingEll → b = a)) l as →
  ∀ c, CollectIs E (isGP origin, false, l) c → After c r fun ps => let s := a ++ [(cs "__args__", .tup as), (cs "__parameters__", .tup ps)]
    (name = none ∨ name = some [] → After module r fun m => r = .ok (s ++ [(cs "__module__", m)])) ∧ (¬ (name = none ∨ name = some []) → r = .ok s)
theorem tupArgsE (args : Ob) (l : List Ob) : ((∀ m, args = .tup m → l = m) ∧ ((∀ m, args ≠ .tup m) → l = [args])) ↔ l = tupArgs args := by
  unfold tupArgs; cases args with
  | tup m => simp
  | _ => simp
theorem genAttrsE : OnlyP (GenAttrsIs E) (fun i => genAttrs E i.1 i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2) := by
  rintro ⟨o, args, b, n, md⟩ r; unfold GenAttrsIs genAttrs; dsimp only
  have he : ∀ a b : Ob, ((a = typingEll → b = .ell) ∧ (a ≠ typingEll → b = a)) ↔ b = if a = typingEll then .ell else a := fun a b => by by_cases h : a = typingEll <;> simp [h]
  refine Iff.trans (b := ∀ c, CollectIs E (isGP o, false, tupArgs args) c → After c r _) ⟨fun h => h _ _ _ ((baseAttrsE _ _).2 rfl) ((tupArgsE _ _).2 rfl).1 ((tupArgsE _ _).2 rfl).2 ((forall2_map _ _ he _ _).2 rfl), fun h a l as h1 h2 h3 h4 => ?_⟩ ?_
  · have e1 := (baseAttrsE _ _).1 h1; have e2 := (tupArgsE _ _).1 ⟨h2, h3⟩; have e3 := (forall2_map _ _ he _ _).1 h4; subst e1; subst e2; subst e3; exact h
  rw [viaE (collectE E) (isGP o, false, tupArgs args) fun m => After m r _]
  refine (afterC fun ps => ?_)
  rw [show (n = none ∨ n = some []) ↔ n.getD [] = [] from by cases n <;> simp]
  simp only [List.append_assoc]
  exact iteC (after_iff _ _ _) Iff.rfl
/-- `origin`, `metadata`, and the outcome of `origin.__module__`, which is not asked. -/
abbrev AnnAttrIn := Ob × List Ob × R Ob
/-- `_AnnotatedAlias.__init__`: for an Annotated as the origin its origin, and its metadata before the new ones. Of this origin the attributes of `_GenericAlias.__init__(origin, origin, name='Annotated')`, so `_name` is 'Annotated', `_inst` is True and `__args__` is `(origin,)`; then `__metadata__`. There is no `__module__`. -/
def AnnAttrsIs (i : AnnAttrIn) (r : R Attrs) : Prop := ∀ o md, ((∃ m, i.1 = .ann o m ∧ md = m ++ i.2.1) ∨ ((∀ o' m, i.1 ≠ .ann o' m) ∧ o = i.1 ∧ md = i.2.1)) →
  ∀ g, GenAttrsIs E (o, o, true, some (cs "Annotated"), i.2.2) g → After g r fun a => r = .ok (a ++ [(cs "__metadata__", .tup md)])
theorem annAttrsE : OnlyP (AnnAttrsIs E) (fun i => annAttrs E i.1 i.2.1 i.2.2) := by
  rintro ⟨o, md, m⟩ r
  have key : ∀ o md, (∀ g, GenAttrsIs E (o, o, true, some (cs "Annotated"), m) g → After g r fun a => r = .ok (a ++ [(cs "__metadata__", .tup md)])) ↔ r = (do let a ← genAttrs E o o true (some (cs "Annotated")) m; pure (a ++ [(cs "__metadata__", .tup md)])) := fun o md => by
    rw [viaE (genAttrsE E) (o, o, true, some (cs "Annotated"), m) fun g => After g r _]; exact after_iff _ _ _
  unfold AnnAttrsIs; dsimp only; simp only [key]
  by_cases h : ∃ o' m, o = .ann o' m
  · obtain ⟨o', m', rfl⟩ := h
    exact ⟨fun k => k o' _ (.inl ⟨m', rfl, rfl⟩), fun k o2 m2 h2 => by
      rcases h2 with ⟨x, e, e'⟩ | ⟨h3, _⟩
      · cases e; subst e'; exact k
      · exact absurd rfl (h3 _ _)⟩
  · have hn : ∀ o' m, o ≠ .ann o' m := fun a b e => h ⟨a, b, e⟩
    have hm : annAttrs E o md m = (do let a ← genAttrs E o o true (some (cs "Annotated")) m; pure (a ++ [(cs "__metadata__", .tup md)])) := by
      unfold annAttrs; cases o with
      | ann o' m => exact absurd rfl (hn _ _)
      | _ => rfl
    rw [hm]; exact ⟨fun k => k o md (.inr ⟨hn, rfl, rfl⟩), fun k o2 m2 h2 => by
      rcases h2 with ⟨x, e, _⟩ | ⟨_, rfl, rfl⟩
      · exact absurd e (hn _ _)
      · exact k⟩
/-- `...` in the place of `_TypingEllipsis` is nothing to `_collect_type_parameters`. -/
theorem collect_ell (e a : Bool) (l : List Ob) : collect E e a (l.map fun x => if x = typingEll then .ell else x) = collect E e a l := by
  have h : ∀ (l : List Ob) (s : St), (((l.map fun x => if x = typingEll then Ob.ell else x).map fun x => (view E x).1).foldlM (step E e a) s) = ((l.map fun x => (view E x).1).foldlM (step E e a) s) := by
    intro l; induction l with
    | nil => intro s; rfl
    | cons x l ih =>
      intro s; simp only [List.map_cons, List.foldlM_cons, ih]
      by_cases hx : x = typingEll
      · subst hx; obtain ⟨d, t, p, f⟩ := s; cases t <;> rfl
      · rw [if_neg hx]
  unfold collect collectV; rw [views_map, views_map]; simp only [List.map_map]
  have := h l {}; rw [List.map_map] at this; simp only [Function.comp_def] at this ⊢; rw [this]
/-- The trees agree with the attributes: a new alias has the arguments and the `__parameters__` that are assigned, and there is an alias exactly if the attributes can be assigned. So the copy of an alias, its text and its equality, which read the tree, read these. -/
def TreeAgrees : Prop := (∀ k o l n i m a, genAttrs E o (.tup l) i (n.map cs) (.ok m) = .ok a → ∃ as ps, mkGen E k o l n i = .ok (.gen k o as n i) ∧ a.lookup (cs "__args__") = some (.tup as) ∧ a.lookup (cs "__parameters__") = some (.tup ps) ∧
    a.lookup (cs "__origin__") = some o ∧ params E (.gen k o as n i) = ps) ∧
  (∀ k o l n i m e, genAttrs E o (.tup l) i (n.map cs) (.ok m) = .error e ↔ mkGen E k o l n i = .error e)
theorem treeAgrees : TreeAgrees E := by
  refine ⟨fun k o l n i m a h => ?_, fun k o l n i m e => ?_⟩
  · unfold genAttrs at h; rw [show tupArgs (.tup l) = l from rfl] at h; dsimp only at h
    unfold mkGen; cases hc : collect E (isGP o) false l with
    | error e => rw [hc] at h; cases h
    | ok ps =>
      rw [hc] at h
      refine ⟨_, ps, rfl, ?_⟩
      have hp : params E (.gen k o (l.map fun a => if a = typingEll then .ell else a) n i) = ps := by
        have hv : ∀ l, params E (.gen k o l n i) = match collect E (isGP o) false l with | .ok l => l | .error _ => [] := fun _ => rfl
        rw [hv, collect_ell, hc]
      have : a = baseAttrs o i (n.map cs) ++ [(cs "__args__", .tup (l.map fun x => if x = typingEll then .ell else x))] ++ [(cs "__parameters__", .tup ps)] ∨ a = baseAttrs o i (n.map cs) ++ [(cs "__args__", .tup (l.map fun x => if x = typingEll then .ell else x))] ++ [(cs "__parameters__", .tup ps)] ++ [(cs "__module__", m)] := by
        simp only [bind, Except.bind, pure, Except.pure] at h; split at h <;> cases h
        · exact .inr rfl
        · exact .inl rfl
      rcases this with rfl | rfl <;> exact ⟨rfl, rfl, rfl, hp⟩
  · unfold genAttrs mkGen; rw [show tupArgs (.tup l) = l from rfl]; dsimp only
    cases collect E (isGP o) false l with
    | error e => simp [bind, Except.bind]
    | ok ps => simp only [bind, Except.bind, pure, Except.pure]; split <;> simp
/-- Wrong for the base: no `__slots__`; None is no name. For `_GenericAlias`: the `__parameters__` are empty; no `__module__`; a `__module__` although there is a name; one argument is not put into a tuple; `_TypingEllipsis` stays; the exception of `__module__` is dropped. For Annotated: another name; the metadata as `__args__`; empty `__parameters__`; the inner Annotated as the origin; no `__metadata__`. -/
theorem attrsWrong : (let S := BaseAttrsIs; let f := fun (i : Ob × Bool × Option PStr) => baseAttrs i.1 i.2.1 i.2.2; ¬ OnlyP S (fun i => (f i).take 3) ∧ ¬ OnlyP S (fun i => f (i.1, i.2.1, some (i.2.2.getD []))) ∧ ¬ OnlyP S (fun i => f (i.1, true, i.2.2))) ∧
    (let S := GenAttrsIs E0; let f := fun (i : GenAttrIn) => genAttrs E0 i.1 i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2; let on := fun (n : String) (v : Ob → Ob) (r : R Attrs) => r.map fun a => a.map fun p => if p.1 = cs n then (p.1, v p.2) else p;
      ¬ OnlyP S (fun i => on "__parameters__" (fun _ => .tup []) (f i)) ∧ ¬ OnlyP S (fun i => (f i).map fun a => a.filter (·.1 ≠ cs "__module__")) ∧ ¬ OnlyP S (fun (o, a, b, n, m) => do pure ((← f (o, a, b, n, m)).filter (·.1 ≠ cs "__module__") ++ [(cs "__module__", ← m)])) ∧
      ¬ OnlyP S (fun (o, a, r) => on "__args__" (fun _ => a) (f (o, a, r))) ∧ ¬ OnlyP S (fun (o, a, r) => on "__args__" (fun _ => .tup (tupArgs a)) (f (o, a, r))) ∧ ¬ OnlyP S (fun (o, a, b, n, m) => f (o, a, b, n, .ok (m.toOption.getD .none)))) ∧
    (let S := AnnAttrsIs E0; let f := fun (i : AnnAttrIn) => annAttrs E0 i.1 i.2.1 i.2.2; let on := fun (n : String) (v : Ob → Ob) (r : R Attrs) => r.map fun a => a.map fun p => if p.1 = cs n then (p.1, v p.2) else p;
      ¬ OnlyP S (fun i => on "_name" (fun _ => .none) (f i)) ∧ ¬ OnlyP S (fun i => on "__args__" (fun _ => .tup i.2.1) (f i)) ∧ ¬ OnlyP S (fun i => on "__parameters__" (fun _ => .tup []) (f i)) ∧ ¬ OnlyP S (fun i => on "__origin__" (fun _ => i.1) (f i)) ∧ ¬ OnlyP S (fun i => (f i).map List.dropLast)) :=
  ⟨⟨notOnlyP baseAttrsE (intT, true, none) (by decide +kernel), notOnlyP baseAttrsE (intT, true, none) (by decide +kernel), notOnlyP baseAttrsE (intT, false, none) (by decide +kernel)⟩,
   ⟨notOnlyP (genAttrsE E0) (listT, .tv 1, true, some (cs "L"), .ok .none) (by decide +kernel), notOnlyP (genAttrsE E0) (listT, intT, true, none, .ok .none) (by decide +kernel), notOnlyP (genAttrsE E0) (listT, intT, true, some (cs "L"), .ok .none) (by decide +kernel),
    notOnlyP (genAttrsE E0) (listT, intT, true, none, .ok .none) (by decide +kernel), notOnlyP (genAttrsE E0) (tupleT, .tup [intT, typingEll], true, none, .ok .none) (by decide +kernel), notOnlyP (genAttrsE E0) (listT, intT, true, none, .error ("AttributeError", [])) (by decide +kernel)⟩,
   notOnlyP (annAttrsE E0) (intT, [.none], .ok .none) (by decide +kernel), notOnlyP (annAttrsE E0) (intT, [.none], .ok .none) (by decide +kernel), notOnlyP (annAttrsE E0) (.tv 1, [.none], .ok .none) (by decide +kernel), notOnlyP (annAttrsE E0) (.ann intT [strT], [.none], .ok .none) (by decide +kernel), notOnlyP (annAttrsE E0) (intT, [.none], .ok .none) (by decide +kernel)⟩
def AttrsRow : Prop := (OnlyP BaseAttrsIs (fun i => baseAttrs i.1 i.2.1 i.2.2) ∧ ∀ E : Env, OnlyP (GenAttrsIs E) (fun i => genAttrs E i.1 i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2) ∧ OnlyP (AnnAttrsIs E) (fun i => annAttrs E i.1 i.2.1 i.2.2) ∧ TreeAgrees E) ∧ (type_of% attrsWrong)
theorem attrsRow_proven : AttrsRow := ⟨⟨baseAttrsE, fun E => ⟨genAttrsE E, annAttrsE E, treeAgrees E⟩⟩, attrsWrong⟩

/-! ### `_tp_cache` -/

/-- `d[k] = v`: a new key goes to the end, and a key that is there keeps its place. -/
def Put {κ β : Type} (old : List (κ × β)) (k : κ) (v : β) (l : List (κ × β)) : Prop :=
  ((∀ p ∈ old, p.1 ≠ k) → l = old ++ [(k, v)]) ∧ ((∃ p ∈ old, p.1 = k) → l.length = old.length ∧ ∀ (i : Nat) p, old[i]? = some p → (p.1 = k → l[i]? = some (k, v)) ∧ (p.1 ≠ k → l[i]? = some p))
theorem putE {κ β : Type} [DecidableEq κ] (old : List (κ × β)) (k : κ) (v : β) (l : List (κ × β)) : Put old k v l ↔ l = if old.any (·.1 = k) then old.map fun p => if p.1 = k then (k, v) else p else old ++ [(k, v)] := by
  unfold Put
  have h0 : old.any (·.1 = k) = true ↔ ∃ p ∈ old, p.1 = k := by simp
  have h1 : (∀ p ∈ old, p.1 ≠ k) ↔ ¬ ∃ p ∈ old, p.1 = k := ⟨fun h ⟨p, hp, e⟩ => h p hp e, fun h p hp e => h ⟨p, hp, e⟩⟩
  rw [h1]; by_cases h : ∃ p ∈ old, p.1 = k
  · rw [if_pos (h0.2 h)]; refine ⟨fun x => ?_, ?_⟩
    · obtain ⟨h2, h3⟩ := x.2 h; apply List.ext_getElem?; intro i; rw [List.getElem?_map]
      cases hi : old[i]? with
      | none => rw [List.getElem?_eq_none_iff] at hi; exact List.getElem?_eq_none_iff.2 (by omega)
      | some p =>
        by_cases hp : p.1 = k
        · rw [(h3 i p hi).1 hp]; simp [hp]
        · rw [(h3 i p hi).2 hp]; simp [hp]
    · rintro rfl; refine ⟨fun x => absurd h x, fun _ => ⟨by simp, fun i p hi => ?_⟩⟩
      rw [List.getElem?_map, hi]; constructor <;> intro hp <;> simp [hp]
  · rw [if_neg fun x => h (h0.1 x)]; exact ⟨fun x => x.1 h, fun x => ⟨fun _ => x, fun y => absurd y h⟩⟩
abbrev TpIn := Option Nat × Bool × Caches
/-- `_tp_cache(func, typed=...)`. Without a function it gives the decorator for this `typed`, and nothing is stored. For a function: a new `lru_cache` of it with this `typed` is its item in `_caches`, and its `cache_clear` is the last item of `_cleanups`; the result is `inner` for the function, with the attributes of the function by `functools.wraps`. -/
def TpCacheIs (i : TpIn) (r : Deco × Caches) : Prop := (i.1 = none → r = (.decorator i.2.1, i.2.2)) ∧
  ∀ f, i.1 = some f → r.1 = .inner f f ∧ Put i.2.2.caches f ⟨f, i.2.1⟩ r.2.caches ∧ r.2.cleanups = i.2.2.cleanups ++ [⟨f, i.2.1⟩]
theorem tpCacheE : OnlyP TpCacheIs (fun i => tpCache i.1 i.2.1 i.2.2) := by
  rintro ⟨f, t, s⟩ ⟨d, c, l⟩; unfold TpCacheIs tpCache; cases f with
  | none => simp
  | some f => simp only [reduceCtorEq, false_implies, true_and, Option.some.injEq, forall_eq', putE]; unfold decorate cset; simp
/-- The decorator that comes without a function does to a function what `_tp_cache` does to it with this `typed`. A call of `inner` goes through the cache of its function, as `CacheIs` says, where two arguments are one key by the `typed` that was given; also after another function got a cache. -/
def TpCallIs : Prop := (∀ t f s, decorate t f s = tpCache (some f) t s) ∧ ∀ (α β : Type) (hash : α → Option Er) (same : Bool → α → α → Bool) (fs : Nat → Nat → α → R β) (t : Bool) (f : Nat) (s : Caches) (i : CacheIn α β) (r : R β × List (α × β) × Nat),
  (CacheIs hash (same t) (fs f) i r ↔ callInner hash same fs (tpCache (some f) t s).2 f i.1 i.2.1 i.2.2 = some r) ∧
  ∀ g t', g ≠ f → (CacheIs hash (same t) (fs f) i r ↔ callInner hash same fs (tpCache (some g) t' (tpCache (some f) t s).2).2 f i.1 i.2.1 i.2.2 = some r)
theorem lookup_cset (d : List (Nat × Lru)) (k : Nat) (v : Lru) (k' : Nat) : (cset d k v).lookup k' = if k = k' then some v else d.lookup k' := by
  unfold cset; split
  · rename_i h; induction d with
    | nil => cases h
    | cons p d ih =>
      obtain ⟨a, b⟩ := p; rw [List.map_cons]; by_cases e : a = k
      · subst e; simp only [if_true, List.lookup_cons]; by_cases e : k' = a
        · subst e; simp
        · have : (k' == a) = false := by simpa using e
          rw [this, if_neg (Ne.symm e)]; dsimp only
          by_cases h2 : d.any (·.1 = a) = true
          · rw [ih h2, if_neg (Ne.symm e)]
          · congr 1; rw [List.map_congr_left (g := id) (fun p hp => by rw [if_neg fun e => h2 (List.any_eq_true.2 ⟨p, hp, by simpa using e⟩)]; rfl)]; simp
      · rw [if_neg e, List.lookup_cons, List.lookup_cons]
        have h2 : d.any (·.1 = k) = true := by rw [List.any_cons, Bool.or_eq_true] at h; exact h.resolve_left (by simpa using e)
        cases h3 : k' == a
        · exact ih h2
        · have : k' = a := by simpa using h3
          subst this; rw [if_neg (Ne.symm e)]
  · rename_i h; induction d with
    | nil => simp only [List.nil_append, List.lookup_cons, List.lookup_nil]; by_cases e : k = k'
             · subst e; simp
             · have : (k' == k) = false := by simpa using Ne.symm e
               rw [this, if_neg e]
    | cons p d ih =>
      obtain ⟨a, b⟩ := p; rw [List.any_cons, Bool.or_eq_true, not_or] at h
      rw [List.cons_append, List.lookup_cons, List.lookup_cons, ih h.2]; have h1 : a ≠ k := by simpa using h.1
      cases h3 : k' == a
      · rfl
      · have : k' = a := by simpa using h3
        subst this; simp [Ne.symm h1]
theorem tpCallIs : TpCallIs := by
  refine ⟨fun _ _ _ => rfl, fun α β hash same fs t f s i r => ?_⟩
  have h1 : (tpCache (some f) t s).2.caches.lookup f = some ⟨f, t⟩ := by show (cset _ _ _).lookup f = _; rw [lookup_cset, if_pos rfl]
  have h : ∀ c : Caches, c.caches.lookup f = some ⟨f, t⟩ → (CacheIs hash (same t) (fs f) i r ↔ callInner hash same fs c f i.1 i.2.1 i.2.2 = some r) := fun c hc => by
    unfold callInner; rw [hc, cacheE hash (same t) (fs f) i r]; simp [eq_comm]
  exact ⟨h _ h1, fun g t' hg => h _ (by show (cset _ _ _).lookup f = _; rw [lookup_cset, if_neg hg]; exact h1)⟩
def s0 : Caches := ⟨[(1, ⟨1, false⟩)], [⟨1, false⟩]⟩
/-- Wrong: `typed` is not used; nothing for `_cleanups`; nothing in `_caches`; the decorator also with a function; no `functools.wraps`, here of another function; the decorator forgets `typed`. -/
theorem tpCacheWrong : let S := TpCacheIs; let f := fun (i : TpIn) => tpCache i.1 i.2.1 i.2.2
    ¬ OnlyP S (fun i => f (i.1, false, i.2.2)) ∧ ¬ OnlyP S (fun i => ((f i).1, { (f i).2 with cleanups := i.2.2.cleanups })) ∧ ¬ OnlyP S (fun i => ((f i).1, { (f i).2 with caches := i.2.2.caches })) ∧ ¬ OnlyP S (fun i => (.decorator i.2.1, i.2.2)) ∧
    ¬ OnlyP S (fun i => match f i with | (.inner g _, s) => (.inner g 0, s) | r => r) ∧ ¬ OnlyP S (fun i => match f i with | (.decorator _, s) => (.decorator false, s) | r => r) :=
  ⟨notOnlyP tpCacheE (some 2, true, s0) (by decide +kernel), notOnlyP tpCacheE (some 2, true, s0) (by decide +kernel), notOnlyP tpCacheE (some 2, true, s0) (by decide +kernel), notOnlyP tpCacheE (some 2, true, s0) (by decide +kernel), notOnlyP tpCacheE (some 2, true, s0) (by decide +kernel), notOnlyP tpCacheE (none, true, s0) (by decide +kernel)⟩
def TpCacheRow : Prop := (OnlyP TpCacheIs (fun i => tpCache i.1 i.2.1 i.2.2) ∧ TpCallIs) ∧ (type_of% tpCacheWrong)
theorem tpCacheRow_proven : TpCacheRow := ⟨⟨tpCacheE, tpCallIs⟩, tpCacheWrong⟩

/-! ### `_value_and_type_iter` -/

/-- One pair for each argument, in their order: the argument and its type. -/
def PairsAre (ps : List Ob) (r : List (Ob × Ty)) : Prop := Each (fun p q => q.1 = p ∧ q.2 = tyOf p) ps r
theorem pairsE : OnlyP PairsAre valueAndType := fun ps r => forall2_map _ _ (fun a b => by rw [Prod.ext_iff]) ps r
/-- For two equal objects the types are one exactly if `sameTy`, by which `==`, the hash and the arguments of `Literal` are stated in the other rows. -/
def TypesAgree : Prop := ∀ a b, oeq a b = true → (tyOf a = tyOf b ↔ sameTy a b = true)
theorem typesAgree : TypesAgree := fun a b h => by
  rw [oeq_step] at h; cases a <;> cases b <;> simp [Step, tyOf, sameTy] at h ⊢ <;> first | exact h | skip
theorem tyPair (a b : Ob) : tyPairEq (a, tyOf a) (b, tyOf b) = pairEq a b := by
  unfold tyPairEq pairEq; cases h : oeq a b with
  | false => rfl
  | true => simp only [Bool.true_and]; rw [Bool.eq_iff_iff, decide_eq_true_iff]; exact typesAgree a b h
theorem firstsBy_pairs : ∀ (l s : List Ob), firstsBy tyPairEq (valueAndType s) (valueAndType l) = valueAndType (firstsBy pairEq s l)
  | [], s => rfl
  | a :: l, s => by
    show firstsBy tyPairEq _ ((a, tyOf a) :: valueAndType l) = _
    rw [firstsBy, firstsBy, ← firstsBy_pairs l]; congr 1
    have : (valueAndType s).any (tyPairEq (a, tyOf a)) = s.any (pairEq a) := by
      unfold valueAndType; rw [List.any_map]; congr 1; funext b; exact tyPair a b
    rw [this]; split <;> simp [valueAndType]
/-- `Literal` by the pairs, as the source has it, is `Literal` by the relation of the pairs. The sets of the pairs of two aliases are equal exactly if each argument of one has an equal one of its type in the other. -/
def PairsUsed (E : Env) : Prop := (∀ s ps, literalPairs E s ps = literalForm E s ps) ∧ ∀ l m : List Ob,
  ((∀ p ∈ valueAndType l, ∃ q ∈ valueAndType m, tyPairEq p q = true) ∧ ∀ q ∈ valueAndType m, ∃ p ∈ valueAndType l, tyPairEq p q = true) ↔ Same (fun a b => oeq a b = true ∧ sameTy a b = true) l m
theorem pairsUsed : PairsUsed E := by
  refine ⟨fun s ps => ?_, fun l m => ?_⟩
  · unfold literalPairs literalForm dedup
    have h1 : (valueAndType (flattenLit ps)).findSome? (fun p => hashErr E p.1) = (flattenLit ps).findSome? (hashErr E) := by unfold valueAndType; rw [List.findSome?_map]; rfl
    have h2 : firstsBy tyPairEq [] (valueAndType (flattenLit ps)) = valueAndType (firstsBy pairEq [] (flattenLit ps)) := firstsBy_pairs _ []
    have h3 : ∀ l, (valueAndType l).map (·.1) = l := fun l => by unfold valueAndType; rw [List.map_map]; exact List.map_id _
    rw [h1, h2]; cases (flattenLit ps).findSome? (hashErr E) with
    | none => show mkGen E _ _ ((valueAndType _).map (·.1)) = _; rw [h3]; rfl
    | some e => obtain ⟨c, t⟩ := e; dsimp only; split
                · show mkGen E _ _ ((valueAndType _).map (·.1)) = _; rw [h3]; rfl
                · rfl
  · have : ∀ a b, (oeq a b = true ∧ sameTy a b = true) ↔ tyPairEq (a, tyOf a) (b, tyOf b) = true := fun a b => by rw [tyPair]; unfold pairEq; rw [Bool.and_eq_true]
    unfold Same valueAndType; simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, this]
    have hx : ∀ (l : List Ob) (P : Ob × Ty → Prop), (∃ q, (∃ a, a ∈ l ∧ (a, tyOf a) = q) ∧ P q) ↔ ∃ a, a ∈ l ∧ P (a, tyOf a) := fun l P => ⟨fun ⟨_, ⟨a, h, e⟩, k⟩ => ⟨a, h, e ▸ k⟩, fun ⟨a, h, k⟩ => ⟨_, ⟨a, h, rfl⟩, k⟩⟩
    simp only [hx]
/-- Wrong: the pair without the type; in the other order; only one pair for equal arguments. -/
theorem pairsWrong : ¬ OnlyP PairsAre (fun ps => ps.map fun p => (p, .none)) ∧ ¬ OnlyP PairsAre (fun ps => (valueAndType ps).reverse) ∧ ¬ OnlyP PairsAre (fun ps => valueAndType (firstItems oeq ps)) :=
  ⟨notOnlyP pairsE [intT] (by decide +kernel), notOnlyP pairsE [intT, strT] (by decide +kernel), notOnlyP pairsE [.val 1 0, .val 1 1] (by decide +kernel)⟩
def PairsRow : Prop := (OnlyP PairsAre valueAndType ∧ TypesAgree ∧ ∀ E, PairsUsed E) ∧ (type_of% pairsWrong)
theorem pairsRow_proven : PairsRow := ⟨⟨pairsE, typesAgree, pairsUsed⟩, pairsWrong⟩

/-! ### The results of `runtime_checkable` and `overload`; `format=None` of `get_type_hints` -/

/-- The class, and what `RcIs` reads. -/
abbrev RcRIn := Nat × RcIn
/-- `runtime_checkable(cls)`: the assignments and the exception of `RcIs`; without an exception the result is the class itself. -/
def RcRIs (i : RcRIn) (r : Rc × R Nat) : Prop := ∀ p, RcIs E i.2 p → r.1 = p.1 ∧ (p.2 = none → r.2 = .ok i.1) ∧ ∀ e, p.2 = some e → r.2 = .error e
theorem rcRE : OnlyP (RcRIs E) (fun i => runtimeCheckableR E i.1 i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2.1 i.2.2.2.2.2) := by
  rintro ⟨c, i⟩ ⟨a, b⟩; unfold RcRIs runtimeCheckableR; rw [viaE (rcE E) i fun p => _ ∧ _]
  dsimp only; cases (runtimeCheckable E i.1 i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2).2 <;> simp
/-- `overload(func)`: the result is `_overload_dummy`, for each function, also one without a `__module__`, `__qualname__` or `__code__`; the registry is as `StepIs` says for each module and name, and has the module of the function. -/
def OverloadIs (i : Reg × Fn) (r : Reg × Back) : Prop := r.2 = .dummy ∧ (∀ m q, StepIs (i.1, i.2, m, q) (look r.1 m q)) ∧ ∀ m, r.1.any (·.1 = m) = true ↔ i.2.module = some m ∨ i.1.any (·.1 = m) = true
theorem overloadIs (i : Reg × Fn) : OverloadIs i (overload i.1 i.2) := ⟨rfl, fun m q => (stepE _ _).2 rfl, hasMod i.1 i.2⟩
abbrev HintIn := Bool × Opt × Option Nat × (List Base ⊕ Fun)
def HintDict (i : HintIn) : Prop := ∀ f, i.2.2.2 = .inr f → IsDict f
/-- `get_type_hints(obj, format=...)`: None is VALUE, another format is taken as it is; a class is done as `ClassHintsIs` says, any other object as `FunHintsIs` says. -/
def HintsAre (O : Outer) (n : Nat) (i : HintIn) (r : R Ns) : Prop := ∀ f, (i.2.2.1 = none → f = 1) → (∀ x, i.2.2.1 = some x → f = x) →
  (∀ mro, i.2.2.2 = .inl mro → ClassHintsIs E O n (i.1, { i.2.1 with fmt := f }, mro) r) ∧ ∀ g, i.2.2.2 = .inr g → FunHintsIs E O n (i.1, { i.2.1 with fmt := f }, g) r
def hintsF (O : Outer) (n : Nat) (i : HintIn) : R Ns := typeHints E O n i.1 i.2.1 i.2.2.1 i.2.2.2
theorem hintsAreE (O : Outer) (n : Nat) (i : HintIn) (hd : HintDict i) (r : R Ns) : HintsAre E O n i r ↔ r = hintsF E O n i := by
  obtain ⟨nc, o, fmt, obj⟩ := i; unfold HintsAre hintsF typeHints; dsimp only
  have hf : ∀ f, ((fmt = none → f = 1) ∧ ∀ x, fmt = some x → f = x) ↔ f = fmt.getD 1 := fun f => by cases fmt <;> simp
  refine Iff.trans ⟨fun h => h (fmt.getD 1) ((hf _).2 rfl).1 ((hf _).2 rfl).2, fun h f h1 h2 => (hf f).1 ⟨h1, h2⟩ ▸ h⟩ ?_
  cases obj with
  | inl mro => simp only [Sum.inl.injEq, forall_eq', reduceCtorEq, false_implies, implies_true, and_true]; exact classHintsE E O n _ r
  | inr g => simp only [Sum.inr.injEq, forall_eq', reduceCtorEq, false_implies, implies_true, true_and]; exact funHintsE E O n _ (hd g rfl) r
theorem notHints {n : Nat} {O : Outer} {g : HintIn → R Ns} (i : HintIn) (hd : HintDict i) (h : g i ≠ hintsF E O n i) : ¬ ∀ i, HintDict i → HintsAre E O n i (g i) := fun k => h ((hintsAreE E O n i hd _).1 (k i hd))
def hX (v : Ob) (f : Option Nat) : HintIn := (false, oX, f, .inl [bX v intT intT])
/-- Wrong for `runtime_checkable`: None, here another object; the class also with an exception; for `overload`: the function; None; for `format`: None is FORWARDREF; a format that is given is VALUE; None is STRING. -/
theorem backWrong : (let S := RcRIs E0; let f := fun (i : RcRIn) => runtimeCheckableR E0 i.1 i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2.1 i.2.2.2.2.2; ¬ OnlyP S (fun i => ((f i).1, (f i).2.map fun _ => 0)) ∧ ¬ OnlyP S (fun i => ((f i).1, .ok i.1))) ∧
    (¬ ∀ i, OverloadIs i ((overload i.1 i.2).1, .func i.2.id)) ∧ (¬ ∀ i, OverloadIs i ((overload i.1 i.2).1, .none)) ∧ (¬ ∀ i, OverloadIs i (i.1, .dummy)) ∧
    (let N := fun (g : HintIn → R Ns) => ¬ ∀ i, HintDict i → HintsAre E0 O0 9 i (g i); let f := hintsF E0 O0 9; N (fun (a, b, c, d) => f (a, b, some (c.getD 3), d)) ∧ N (fun (a, b, _, d) => f (a, b, none, d)) ∧ N (fun (a, b, c, d) => f (a, b, some (c.getD 4), d))) := by
  have hd : ∀ v f, HintDict (hX v f) := fun v f g h => by cases h
  have ho : ¬ OverloadIs ([], fnI 1 5) ([], .dummy) := fun h => absurd ((h.2.2 (cs "m")).2 (.inl (by decide +kernel))) (by decide)
  exact ⟨⟨notOnlyP (rcRE E0) (1, true, true, .ok [], false, []) (by decide +kernel), notOnlyP (rcRE E0) (1, false, true, .ok [], false, []) (by decide +kernel)⟩,
    fun h => (by have := (h ([], fnI 1 5)).1; cases this), fun h => (by have := (h ([], fnI 1 5)).1; cases this), fun h => ho (h _),
    notHints E0 (hX (.fwd (cs "Y") none none true false) none) (hd _ _) (by decide +kernel), notHints E0 (hX (.fwd (cs "Y") none none true false) (some 3)) (hd _ _) (by decide +kernel), notHints E0 (hX (.ann intT [.none]) none) (hd _ _) (by decide +kernel)⟩
def BackRow : Prop := (∀ E : Env, OnlyP (RcRIs E) (fun i => runtimeCheckableR E i.1 i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2.1 i.2.2.2.2.2) ∧ (∀ O n i, HintDict i → ∀ r, HintsAre E O n i r ↔ r = hintsF E O n i)) ∧ (∀ i, OverloadIs i (overload i.1 i.2)) ∧ (type_of% backWrong)
theorem backRow_proven : BackRow := ⟨fun E => ⟨rcRE E, hintsAreE E⟩, overloadIs, backWrong⟩

/-! ### NewType with `|` -/

/-- `NewType.__or__(self, other)` is `Union[self, other]`, and `__ror__` is `Union[other, self]`. -/
def NewOrRow : Prop := (∀ E : Env, OnlyP (fun (i : NewT × Ob) => UnionIs E [.val i.1.id i.1.ty, i.2]) (fun i => i.1.or E i.2) ∧ OnlyP (fun (i : NewT × Ob) => UnionIs E [i.2, .val i.1.id i.1.ty]) (fun i => i.1.ror E i.2)) ∧
  (let S := fun (i : NewT × Ob) => UnionIs E0 [.val i.1.id i.1.ty, i.2]; ¬ OnlyP S (fun i => i.1.ror E0 i.2) ∧ ¬ OnlyP S (fun i => .ok i.1.ob) ∧ ¬ OnlyP S (fun i => unionGet E0 i.2) ∧ ¬ OnlyP S (fun i => .ok (.union [i.1.ob, i.2]))) ∧
  (let S := fun (i : NewT × Ob) => UnionIs E0 [i.2, .val i.1.id i.1.ty]; ¬ OnlyP S (fun i => i.1.or E0 i.2) ∧ ¬ OnlyP S (fun i => .ok i.1.ob) ∧ ¬ OnlyP S (fun i => unionGet E0 i.2) ∧ ¬ OnlyP S (fun i => .ok (.union [i.2, i.1.ob])))
theorem newOrRow_proven : NewOrRow := by
  have h1 : ∀ E : Env, OnlyP (fun (i : NewT × Ob) => UnionIs E [.val i.1.id i.1.ty, i.2]) (fun i => i.1.or E i.2) := fun E i r => unionE E [i.1.ob, i.2] r
  have h2 : ∀ E : Env, OnlyP (fun (i : NewT × Ob) => UnionIs E [i.2, .val i.1.id i.1.ty]) (fun i => i.1.ror E i.2) := fun E i r => unionE E [i.2, i.1.ob] r
  exact ⟨fun E => ⟨h1 E, h2 E⟩, ⟨notOnlyP (h1 E0) (⟨1, 0⟩, intT) (by decide +kernel), notOnlyP (h1 E0) (⟨1, 0⟩, intT) (by decide +kernel), notOnlyP (h1 E0) (⟨1, 0⟩, intT) (by decide +kernel), notOnlyP (h1 E0) (⟨1, 0⟩, .none) (by decide +kernel)⟩,
    notOnlyP (h2 E0) (⟨1, 0⟩, intT) (by decide +kernel), notOnlyP (h2 E0) (⟨1, 0⟩, intT) (by decide +kernel), notOnlyP (h2 E0) (⟨1, 0⟩, intT) (by decide +kernel), notOnlyP (h2 E0) (⟨1, 0⟩, .none) (by decide +kernel)⟩

/-! ### `__getattr__` of the module, with the globals -/

abbrev GetIn := Dict Lazy × PStr
/-- The object, or the exception, of `LazyIs`. An object is stored in the globals under the name, and an exception leaves them as they are. -/
def GetGIs (rep : PStr → PStr) (warn : Dep → R Unit) (i : GetIn) (r : R Lazy × Dict Lazy) : Prop := ∀ x, LazyIs rep warn i.2 x → r.1 = x ∧ (∀ o, x = .ok o → Put i.1 i.2 o r.2) ∧ ∀ e, x = .error e → r.2 = i.1
theorem getGE (rep : PStr → PStr) (warn : Dep → R Unit) : OnlyP (GetGIs rep warn) (fun i => getattrG rep warn i.1 i.2) := by
  rintro ⟨g, a⟩ ⟨x, h⟩; unfold GetGIs getattrG; rw [viaE (lazyE rep warn) a fun x => _ ∧ _]; dsimp only
  cases moduleGetattr rep warn a with
  | ok o => simp only [Except.ok.injEq, forall_eq', putE, reduceCtorEq, false_implies, implies_true, and_true, Prod.mk.injEq]; rfl
  | error e => simp
/-- After an access that gave an object each further access gives it from the globals, with no warning and no change. -/
def OnceMade : Prop := ∀ rep warn g a o g', access rep warn g a = (.ok o, g') → ∀ rep' warn', access rep' warn' g' a = (.ok o, g')
theorem onceMade : OnceMade := fun rep warn g a o g' h rep' warn' => by
  have : g'.lookup a = some o := by
    unfold access at h; cases hg : g.lookup a with
    | some x => rw [hg] at h; cases h; exact hg
    | none =>
      rw [hg] at h; dsimp only at h; unfold getattrG at h; cases hm : moduleGetattr rep warn a with
      | error e => rw [hm] at h; cases h
      | ok x => rw [hm] at h; cases h; rw [lookup_dset, if_pos rfl]
  unfold access; rw [this]
/-- Wrong: nothing is stored; the object is stored under another name; None for an exception; an item is stored although there is an exception. -/
theorem getGWrong : let S := GetGIs id (fun _ => .ok ()); let f := fun (i : GetIn) => getattrG id (fun _ => .ok ()) i.1 i.2
    ¬ OnlyP S (fun i => ((f i).1, i.1)) ∧ ¬ OnlyP S (fun i => ((f i).1, (f (i.1, cs "Match")).2)) ∧ ¬ OnlyP S (fun i => match f i with | (.error _, g) => (.ok .collect, g) | r => r) ∧ ¬ OnlyP S (fun i => match f i with | (.error e, g) => (.error e, dset g i.2 .collect) | r => r) :=
  ⟨notOnlyP (getGE _ _) ([], cs "Pattern") (by decide +kernel), notOnlyP (getGE _ _) ([], cs "Pattern") (by decide +kernel), notOnlyP (getGE _ _) ([], cs "x") (by decide +kernel), notOnlyP (getGE _ _) ([], cs "x") (by decide +kernel)⟩
def GetGRow : Prop := ((∀ rep warn, OnlyP (GetGIs rep warn) (fun i => getattrG rep warn i.1 i.2)) ∧ OnceMade) ∧ (type_of% getGWrong)
theorem getGRow_proven : GetGRow := ⟨⟨getGE, onceMade⟩, getGWrong⟩
end PyLean.CoreLibs.TypingMod
