import PyLean.CoreLibs.TypingMod.Rows17
import PyLean.CoreLibs.TypingMod.Hints

/-! What the registry names for Lib/typing.py, eighteenth part: `get_type_hints` and `no_type_check`. -/

namespace PyLean.CoreLibs.TypingMod

open PyLean.CoreLibs.Cli (PStr cs)
open PyLean.CoreLibs.InspectMod (OnlyP notOnlyP)

variable (E : Env) (O : Outer)

/-! ### `get_type_hints` -/

/-- `d` is the dict that the items `l` make, one after the other: each name once, in the order of the first appearance, with its last value. -/
def DictOf (l d : Ns) : Prop := d.map (·.1) = firstNames (l.map (·.1)) ∧ ∀ u k v w, l = u ++ (k, v) :: w → (∀ p ∈ w, p.1 ≠ k) → (k, v) ∈ d
where firstNames (l : List PStr) : List PStr := l.foldl (fun r k => if k ∈ r then r else r ++ [k]) []
theorem keys_dset (d : Ns) (k : PStr) (v : Ob) : (dset d k v).map (·.1) = if k ∈ d.map (·.1) then d.map (·.1) else d.map (·.1) ++ [k] := by
  unfold dset
  have h : d.any (·.1 = k) = true ↔ k ∈ d.map (·.1) := by simp
  by_cases hk : k ∈ d.map (·.1)
  · rw [if_pos (h.2 hk), if_pos hk, List.map_map]; apply List.map_congr_left; intro p _; by_cases e : p.1 = k <;> simp [e]
  · rw [if_neg fun x => hk (h.1 x), if_neg hk]; simp
theorem keys_upd : ∀ (l h : Ns), (upd h l).map (·.1) = (l.map (·.1)).foldl (fun r k => if k ∈ r then r else r ++ [k]) (h.map (·.1))
  | [], _ => rfl
  | (k, v) :: l, h => by show (upd (dset h k v) l).map (·.1) = _; rw [keys_upd l, keys_dset]; rfl
theorem nodup_dset (d : Ns) (k : PStr) (v : Ob) (h : (d.map (·.1)).Nodup) : ((dset d k v).map (·.1)).Nodup := by
  rw [keys_dset]; split
  · exact h
  · rename_i hk; rw [List.nodup_append]; exact ⟨h, by simp, fun a ha b hb => by rw [List.mem_singleton.1 hb]; rintro rfl; exact hk ha⟩
theorem nodup_upd : ∀ (l h : Ns), (h.map (·.1)).Nodup → ((upd h l).map (·.1)).Nodup
  | [], _, hh => hh
  | (k, v) :: l, h, hh => nodup_upd l _ (nodup_dset h k v hh)
theorem mem_of_lookup : ∀ (d : Ns) (k : PStr) (v : Ob), d.lookup k = some v → (k, v) ∈ d
  | [], _, _, h => by cases h
  | (a, b) :: d, k, v, h => by
    rw [List.lookup_cons] at h; by_cases e : k = a
    · subst e; simp at h; subst h; exact .head _
    · have : (k == a) = false := by simpa using e
      rw [this] at h; exact .tail _ (mem_of_lookup d k v h)
theorem lookup_of_mem : ∀ (d : Ns) (k : PStr) (v : Ob), (d.map (·.1)).Nodup → (k, v) ∈ d → d.lookup k = some v
  | [], _, _, _, h => by cases h
  | (a, b) :: d, k, v, hn, h => by
    rw [List.map_cons, List.nodup_cons] at hn
    rw [List.lookup_cons]; rcases List.mem_cons.1 h with e | h
    · cases e; simp
    · have : k ≠ a := fun e => hn.1 (by rw [← e]; exact List.mem_map.2 ⟨_, h, rfl⟩)
      have : (k == a) = false := by simpa using this
      rw [this]; exact lookup_of_mem d k v hn.2 h
theorem lookup_upd_not : ∀ (l h : Ns) (k : PStr), (∀ p ∈ l, p.1 ≠ k) → (upd h l).lookup k = h.lookup k
  | [], _, _, _ => rfl
  | (a, b) :: l, h, k, hk => by
    show (upd (dset h a b) l).lookup k = _
    rw [lookup_upd_not l _ k fun p hp => hk p (.tail _ hp), lookup_dset, if_neg (hk _ (.head _))]
theorem upd_app (h u w : Ns) : upd h (u ++ w) = upd (upd h u) w := by unfold upd; rw [List.foldl_append]
/-- A dict is what its names and the last values say. -/
theorem dictE (l d : Ns) : DictOf l d ↔ d = upd [] l := by
  have hk : (upd [] l).map (·.1) = DictOf.firstNames (l.map (·.1)) := keys_upd l []
  have hv : ∀ u k v w, l = u ++ (k, v) :: w → (∀ p ∈ w, p.1 ≠ k) → (k, v) ∈ upd [] l := by
    rintro u k v w rfl hw; apply mem_of_lookup
    rw [upd_app]; show (upd (dset (upd [] u) k v) w).lookup k = _
    rw [lookup_upd_not w _ k hw, lookup_dset, if_pos rfl]
  constructor
  · rintro ⟨h1, h2⟩
    have hn : ((upd [] l).map (·.1)).Nodup := nodup_upd l [] (by simp)
    have hn2 : (d.map (·.1)).Nodup := by rw [h1, ← hk]; exact hn
    have hs : ∀ p ∈ d, p ∈ upd [] l := by
      rintro ⟨k, v⟩ hp
      have h3 : k ∈ (upd [] l).map (·.1) := by rw [hk, ← h1]; exact List.mem_map.2 ⟨_, hp, rfl⟩
      have h4 : ¬ ∀ p ∈ l, p.1 ≠ k := fun h => by
        have := lookup_upd_not l [] k h
        obtain ⟨⟨k', v'⟩, h5, h6⟩ := List.mem_map.1 h3; dsimp only at h6; subst h6
        rw [lookup_of_mem _ _ _ hn h5] at this; cases this
      obtain ⟨u, v', w, e, h5⟩ := split_last' k l h4
      have h6 := lookup_of_mem _ _ _ hn2 (h2 u k v' w e h5)
      rw [lookup_of_mem _ _ _ hn2 hp] at h6; cases h6
      exact hv u k v w e h5
    apply List.ext_getElem?; intro i
    have h7 : (d.map (·.1))[i]? = ((upd [] l).map (·.1))[i]? := by rw [h1, hk]
    rw [List.getElem?_map, List.getElem?_map] at h7
    cases h8 : d[i]? with
    | none => rw [h8] at h7; cases h9 : (upd [] l)[i]? with
      | none => rfl
      | some q => rw [h9] at h7; cases h7
    | some p => rw [h8] at h7; cases h9 : (upd [] l)[i]? with
      | none => rw [h9] at h7; cases h7
      | some q =>
        rw [h9] at h7; obtain ⟨a, b⟩ := p; obtain ⟨a', b'⟩ := q; simp at h7; subst h7
        have h10 := lookup_of_mem _ _ _ hn (hs _ (List.mem_of_getElem? h8))
        rw [lookup_of_mem _ _ _ hn (List.mem_of_getElem? h9)] at h10; cases h10; rfl
  · rintro rfl; exact ⟨hk, hv⟩
/-- What `get_type_hints` makes of one annotation `v` in the two namespaces: a str is a ForwardRef with these flags; `_eval_type` with the format, the object as the owner and the globals of the module of a reference preferred gives the value; None becomes NoneType. -/
def ValueIs (n : Nat) (o : Opt) (isArg isCls : Bool) (g l : Ns) (v : Ob) (r : R Ob) : Prop :=
  ∀ m, ((∃ s, v = .str s) → FwdIs E (v, { isArg := isArg, isCls := isCls }, none) m) → ((∀ s, v ≠ .str s) → m = .ok v) → After m r fun t =>
    After (evalType E O n t { g := some g, l := some l, tps := some [], guard := [], fmt := some o.fmt, owner := o.owner, prefer := true } none) r fun x => (x = .none → r = .ok (.cls 0)) ∧ (x ≠ .none → r = .ok x)
def startVal (a c : Bool) (v : Ob) : R Ob := match v with
  | .str _ => makeFwd E v { isArg := a, isCls := c } none
  | v => pure v
theorem valueE (n : Nat) (o : Opt) (a c : Bool) (g l : Ns) : OnlyP (ValueIs E O n o a c g l) (hintValue E O n o a c g l) := by
  intro v r; unfold ValueIs
  have he : hintValue E O n o a c g l v = (do
      let t ← startVal E a c v
      let x ← evalType E O n t { g := some g, l := some l, tps := some [], guard := [], fmt := some o.fmt, owner := o.owner, prefer := true } none
      pure (if x = .none then .cls 0 else x)) := by cases v <;> rfl
  rw [he]
  have hm : ∀ m, (((∃ s, v = .str s) → FwdIs E (v, { isArg := a, isCls := c }, none) m) ∧ ((∀ s, v ≠ .str s) → m = .ok v)) ↔ m = startVal E a c v := by
    intro m; unfold startVal; cases v with
    | str s => exact ⟨fun h => (fwdE E _ _).1 (h.1 ⟨s, rfl⟩), fun h => ⟨fun _ => (fwdE E _ _).2 h, fun h' => absurd rfl (h' s)⟩⟩
    | _ => exact ⟨fun h => h.2 (fun _ e => by cases e), fun h => ⟨fun ⟨_, e⟩ => (by cases e), fun _ => h⟩⟩
  refine Iff.trans ?_ (after_iff _ _ _)
  refine Iff.trans ⟨fun h => h _ ((hm _).2 rfl).1 ((hm _).2 rfl).2, fun h m h1 h2 => by rw [(hm m).1 ⟨h1, h2⟩]; exact h⟩ (after_congr fun t => ?_)
  refine Iff.trans (after_congr fun x => ?_) (after_iff _ _ _)
  exact (iteE ..).trans (by by_cases e : x = .none <;> simp [e, pure, Except.pure])
/-- The items of one class: the annotations as they are for STRING; else each value in the namespaces of the class. -/
def baseItems (n : Nat) (o : Opt) (b : Base) : R Ns := do
  let ann ← b.ann
  if o.fmt = 4 then pure ann else ann.mapM fun p => do pure (p.1, ← hintValue E O n o false true (baseNs o b).1 (baseNs o b).2 p.2)
theorem annLoop_eq (f : Ob → R Ob) : ∀ l h, annLoop f l h = do let v ← l.mapM fun p => (do pure (p.1, ← f p.2) : R (PStr × Ob)); pure (upd h v)
  | [], h => rfl
  | (k, v) :: l, h => by
    rw [annLoop, List.mapM_cons]; simp only [bind_assoc, pure_bind]
    congr 1; funext x; rw [annLoop_eq f l]; rfl
theorem baseLoop_eq (n : Nat) (o : Opt) : ∀ bs h, baseLoop E O n o bs h = do let v ← bs.mapM (baseItems E O n o); pure (upd h v.flatten)
  | [], h => rfl
  | b :: bs, h => by
    rw [baseLoop, List.mapM_cons]
    have hb : baseItems E O n o b = (do let ann ← b.ann; if o.fmt = 4 then pure ann else ann.mapM fun p => do pure (p.1, ← hintValue E O n o false true (baseNs o b).1 (baseNs o b).2 p.2)) := rfl
    rw [hb]; simp only [bind_assoc]
    congr 1; funext ann
    by_cases h4 : o.fmt = 4
    · simp only [if_pos h4, pure_bind, bind_assoc]; rw [baseLoop_eq n o bs]
      show (List.mapM (baseItems E O n o) bs >>= fun w => pure (upd (upd h ann) w.flatten)) = (List.mapM (baseItems E O n o) bs >>= fun w => pure (upd h (ann :: w).flatten))
      congr 1; funext w; rw [List.flatten_cons, upd_app]
    · simp only [if_neg h4, annLoop_eq, bind_assoc, pure_bind]
      congr 1; funext v; rw [baseLoop_eq n o bs]
      show (List.mapM (baseItems E O n o) bs >>= fun w => pure (upd (upd h v) w.flatten)) = (List.mapM (baseItems E O n o) bs >>= fun w => pure (upd h (v :: w).flatten))
      congr 1; funext w; rw [List.flatten_cons, upd_app]
/-- The two namespaces in which the annotations of a class are evaluated. `globalns`, or the dict of the module of the class; `localns`, or `vars` of the class; but these two exchanged if neither is given. In them the type parameters of the class, as `_add_type_params_to_scope` puts them. -/
def NsIs (o : Opt) (b : Base) (s : Ns × Ns) : Prop := ∃ g l, (o.g = none → o.l = none → g = b.vars ∧ l = b.glob) ∧ (o.g ≠ none ∨ o.l ≠ none → (∀ x, o.g = some x → g = x) ∧ (o.g = none → g = b.glob) ∧ (∀ x, o.l = some x → l = x) ∧ (o.l = none → l = b.vars)) ∧
  ∀ k, ScopeIs (true, b.tps, g, l, k) (s.1.lookup k, s.2.lookup k)
theorem nsIs (o : Opt) (b : Base) : NsIs o b (baseNs o b) := by
  obtain ⟨g, l, ex, f, ow⟩ := o
  cases g <;> cases l
  · exact ⟨b.vars, b.glob, fun _ _ => ⟨rfl, rfl⟩, by simp, fun k => (scopeE _ _).2 rfl⟩
  · exact ⟨b.glob, _, by simp, fun _ => ⟨by simp, fun _ => rfl, fun _ h => by cases h; rfl, by simp⟩, fun k => (scopeE _ _).2 rfl⟩
  · exact ⟨_, b.vars, by simp, fun _ => ⟨fun _ h => by cases h; rfl, by simp, by simp, fun _ => rfl⟩, fun k => (scopeE _ _).2 rfl⟩
  · exact ⟨_, _, by simp, fun _ => ⟨fun _ h => by cases h; rfl, by simp, fun _ h => by cases h; rfl, by simp⟩, fun k => (scopeE _ _).2 rfl⟩
abbrev ClassIn := Bool × Opt × List Base
/-- `{}` with `__no_type_check__`. Else the annotations of the classes of the MRO from the last to the first, each as `baseItems` gives them, whose first exception passes, are put into one dict; and, unless `include_extras` or the format is STRING, `_strip_annotations` of each value. -/
def ClassHintsIs (n : Nat) (i : ClassIn) (r : R Ns) : Prop :=
  (i.1 = true → r = .ok []) ∧ (i.1 = false → After (i.2.2.reverse.mapM (baseItems E O n i.2.1)) r fun its => ∀ d, DictOf its.flatten d →
    (i.2.1.extras = true ∨ i.2.1.fmt = 4 → r = .ok d) ∧ (¬ (i.2.1.extras = true ∨ i.2.1.fmt = 4) → r = stripHints E d))
theorem classHintsE (n : Nat) : OnlyP (ClassHintsIs E O n) (fun i => classHints E O n i.1 i.2.1 i.2.2) := by
  rintro ⟨nc, o, mro⟩ r; unfold ClassHintsIs classHints; dsimp only
  cases nc
  · simp only [Bool.false_eq_true, false_implies, true_implies, true_and, if_false]
    rw [baseLoop_eq]; simp only [bind_assoc, pure_bind]
    refine Iff.trans (after_congr fun its => ?_) (after_iff _ _ _)
    refine Iff.trans ⟨fun h => h _ ((dictE _ _).2 rfl), fun h d hd => by rw [(dictE _ _).1 hd]; exact h⟩ (iteE ..)
  · simp [pure, Except.pure]
abbrev FunIn := Bool × Opt × Fun
/-- `globalns`: what is given; or the dict of the module; or the `__globals__` of the last object that `__wrapped__` leads to, and a ValueError if one comes twice. -/
def GlobIs (o : Opt) (f : Fun) (m : R Ns) : Prop := (∀ g, o.g = some g → m = .ok g) ∧ (o.g = none → (f.isModule = true → m = .ok f.glob) ∧
  (f.isModule = false → ((f.chain.map (·.1)).Nodup → (∀ c x, f.chain = c ++ [x] → m = .ok x.2) ∧ (f.chain = [] → m = .ok [])) ∧ (¬ (f.chain.map (·.1)).Nodup → After f.repr m fun t => m = .error ("ValueError", cs "wrapper loop when unwrapping " ++ t))))
theorem unwrap_eq (rp : R PStr) : ∀ (l : List (Nat × Ns)) (seen : List Nat) (g : Ns), unwrap rp seen l g = if (l.map (·.1)).Nodup ∧ ∀ i ∈ l.map (·.1), i ∉ seen then .ok ((l.getLast?.map (·.2)).getD g) else (do let t ← rp; .error ("ValueError", cs "wrapper loop when unwrapping " ++ t))
  | [], seen, g => by simp [unwrap, pure, Except.pure]
  | (i, x) :: l, seen, g => by
    rw [unwrap]
    by_cases h : i ∈ seen
    · rw [if_pos h, if_neg fun k => k.2 i (by simp) h]
    · rw [if_neg h, unwrap_eq rp l]
      have e : ((l.map (·.1)).Nodup ∧ ∀ j ∈ l.map (·.1), j ∉ i :: seen) ↔ (((i, x) :: l).map (·.1)).Nodup ∧ ∀ j ∈ ((i, x) :: l).map (·.1), j ∉ seen := by
        rw [List.map_cons, List.nodup_cons]; dsimp only; constructor
        · rintro ⟨a, b⟩; refine ⟨⟨fun hi => b i hi (.head _), a⟩, fun j hj => ?_⟩
          rcases List.mem_cons.1 hj with rfl | hj
          · exact h
          · exact fun k => b j hj (.tail _ k)
        · rintro ⟨⟨a, b⟩, c⟩; refine ⟨b, fun j hj k => ?_⟩
          rcases List.mem_cons.1 k with rfl | k
          · exact a hj
          · exact c j (.tail _ hj) k
      simp only [e]; congr 2
      cases l with
      | nil => rfl
      | cons y l => rw [List.getLast?_cons_cons]; cases h : (y :: l).getLast? with
        | none => simp at h
        | some z => rfl
theorem globE : OnlyP (fun (i : Opt × Fun) => GlobIs i.1 i.2) (fun i => globF i.1 i.2) := by
  rintro ⟨o, f⟩ m; unfold GlobIs globF; dsimp only
  cases o.g with
  | some g => simp [pure, Except.pure]
  | none =>
    cases hm : f.isModule
    · simp only [reduceCtorEq, false_implies, implies_true, true_implies, true_and, Bool.false_eq_true, if_false]
      rw [unwrap_eq]; simp only [List.not_mem_nil, not_false_eq_true, implies_true, and_true]
      refine Iff.trans (and_congr (imp_congr_right fun _ => ?_) (imp_congr_right fun _ => after_iff _ _ _)) (iteE ..)
      rcases List.eq_nil_or_concat f.chain with h | ⟨c, x, h⟩
      · rw [h]; simp
      · rw [h, List.concat_eq_append]; simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or, Option.map_some, Option.getD_some]
        refine ⟨fun k => k.1 c x rfl, fun k => ⟨fun c' x' e => ?_, fun e => by simp at e⟩⟩
        have h2 := (List.append_inj' e rfl).2; simp only [List.cons.injEq, and_true] at h2; rw [← h2]; exact k
    · simp [pure, Except.pure]
/-- For an object that is no class: `{}` with `__no_type_check__`; a TypeError for one without annotations that is no module, is not callable and has none of the two attributes; the annotations as they are for STRING; else the value of each annotation, under its name and in the order of the annotations, where the type parameters of the object are in the namespaces, a str is an argument if the object is no module, and `localns` is `globalns` if it is not given; and `_strip_annotations` of each value, unless `include_extras`. -/
def FunHintsIs (n : Nat) (i : FunIn) (r : R Ns) : Prop := (i.1 = true → r = .ok []) ∧ (i.1 = false → After i.2.2.ann r fun h =>
  (h = [] ∧ i.2.2.isModule = false ∧ i.2.2.known = false → After i.2.2.repr r fun t => r = .error ("TypeError", t ++ cs " is not a module, class, or callable.")) ∧
  (¬ (h = [] ∧ i.2.2.isModule = false ∧ i.2.2.known = false) → (i.2.1.fmt = 4 → r = .ok h) ∧ (i.2.1.fmt ≠ 4 → ∀ m, GlobIs i.2.1 i.2.2 m → After m r fun g =>
    After (h.mapM fun p => do pure (p.1, ← hintValue E O n i.2.1 (!i.2.2.isModule) false (addParams false i.2.2.tps (g, i.2.1.l.getD g)).1 (addParams false i.2.2.tps (g, i.2.1.l.getD g)).2 p.2)) r fun w =>
      (i.2.1.extras = true → r = .ok w) ∧ (i.2.1.extras = false → r = stripHints E w))))
theorem map_keys (f : Ob → R Ob) : ∀ (h w : Ns), (h.mapM fun p => (do pure (p.1, ← f p.2) : R (PStr × Ob))) = .ok w → w.map (·.1) = h.map (·.1)
  | [], w, e => by cases e; rfl
  | (k, v) :: h, w, e => by
    rw [List.mapM_cons] at e; cases hv : f v with
    | error x => simp only [hv] at e; cases e
    | ok x => cases hw : h.mapM fun p => (do pure (p.1, ← f p.2) : R (PStr × Ob)) with
      | error y => simp only [hv, hw] at e; cases e
      | ok y => simp only [hv, hw] at e; cases e; rw [List.map_cons, List.map_cons, map_keys f h y hw]
/-- To give each name of a dict its new value, in order, makes the dict of the new values. -/
theorem upd_same : ∀ (p h w : Ns), h.map (·.1) = w.map (·.1) → ((p ++ h).map (·.1)).Nodup → upd (p ++ h) w = p ++ w
  | p, [], [], _, _ => rfl
  | p, [], _ :: _, e, _ => by cases e
  | p, _ :: _, [], e, _ => by cases e
  | p, (k, v) :: h, (k', v') :: w, e, hn => by
    rw [List.map_cons, List.map_cons] at e; injection e with e1 e2; dsimp only at e1; subst e1
    have hk : ∀ q ∈ p ++ h, q.1 ≠ k := by
      rintro q hq rfl
      rw [List.map_append, List.map_cons, List.nodup_append] at hn
      rcases List.mem_append.1 hq with hq | hq
      · exact hn.2.2 q.1 (List.mem_map.2 ⟨q, hq, rfl⟩) q.1 (by simp) rfl
      · exact (List.nodup_cons.1 hn.2.1).1 (List.mem_map.2 ⟨q, hq, rfl⟩)
    have hd : dset (p ++ (k, v) :: h) k v' = p ++ (k, v') :: h := by
      unfold dset; rw [if_pos (by simp), List.map_append, List.map_cons]
      have hid : ∀ l : Ns, (∀ q ∈ l, q.1 ≠ k) → l.map (fun q => if q.1 = k then (k, v') else q) = l := fun l hl => by
        rw [List.map_congr_left (g := id) fun q hq => ?_]; · simp
        rw [if_neg (hl q hq)]; rfl
      rw [hid p fun q hq => hk q (List.mem_append.2 (.inl hq)), hid h fun q hq => hk q (List.mem_append.2 (.inr hq))]; simp
    show upd (dset (p ++ (k, v) :: h) k v') w = _
    rw [hd]
    have := upd_same (p ++ [(k, v')]) h w e2 (by simpa using hn)
    simpa using this
/-- The annotations are a dict: no name comes twice. -/
def IsDict (f : Fun) : Prop := ∀ h, f.ann = .ok h → (h.map (·.1)).Nodup
theorem funHintsE (n : Nat) (i : FunIn) (hd : IsDict i.2.2) (r : R Ns) : FunHintsIs E O n i r ↔ r = funHints E O n i.1 i.2.1 i.2.2 := by
  obtain ⟨nc, o, f⟩ := i; unfold FunHintsIs funHints; dsimp only at hd ⊢
  cases nc
  · simp only [Bool.false_eq_true, false_implies, true_implies, true_and, if_false]
    refine Iff.trans ?_ (after_iff _ _ _)
    refine and_congr_right fun _ => forall_congr' fun h => imp_congr_right fun ha => ?_
    simp only [Bool.not_eq_true]
    by_cases hc : h = [] ∧ f.isModule = false ∧ f.known = false
    · rw [if_pos hc]; refine Iff.trans ⟨fun k => k.1 hc, fun k => ⟨fun _ => k, fun k' => absurd hc k'⟩⟩ (after_iff _ _ _)
    rw [if_neg hc]; refine Iff.trans ⟨fun k => k.2 hc, fun k => ⟨fun k' => absurd k' hc, fun _ => k⟩⟩ ?_
    by_cases h4 : o.fmt = 4
    · rw [if_pos h4]; exact ⟨fun k => k.1 h4, fun k => ⟨fun _ => k, fun k' => absurd h4 k'⟩⟩
    rw [if_neg h4]; refine Iff.trans ⟨fun k => k.2 h4, fun k => ⟨fun k' => absurd k' h4, fun _ => k⟩⟩ ?_
    refine Iff.trans ⟨fun k => k _ ((globE (o, f) _).2 rfl), fun k m hm => by rw [(globE (o, f) m).1 hm]; exact k⟩ ?_
    refine Iff.trans (after_congr fun g => ?_) (after_iff (globF o f) r _)
    simp only [annLoop_eq, bind_assoc, pure_bind]
    refine Iff.trans ?_ (after_iff _ _ _)
    refine and_congr_right fun _ => forall_congr' fun w => imp_congr_right fun hw => ?_
    have hu : upd h w = w := by simpa using upd_same [] h w (map_keys _ h w hw).symm (by simpa using hd h ha)
    dsimp only; rw [hu]; cases o.extras <;> simp [pure, Except.pure]
  · simp [pure, Except.pure]
def notFun {n : Nat} {g : FunIn → R Ns} (i : FunIn) (hd : IsDict i.2.2) (h : g i ≠ funHints E O n i.1 i.2.1 i.2.2) : ¬ ∀ i, IsDict i.2.2 → FunHintsIs E O n i (g i) := fun k => h ((funHintsE E O n i hd _).1 (k i hd))
def oX : Opt := ⟨none, none, false, 1, none⟩
def bX (v : Ob) (g l : Ob) : Base := ⟨.ok [(cs "a", v)], [(cs "X", g)], [(cs "X", l)], []⟩
def fnX (v : Ob) (chain : List (Nat × Ns)) : Fun := ⟨.ok [(cs "a", v)], false, true, .ok (cs "f"), [], chain, []⟩
theorem fnX_dict (v : Ob) (c : List (Nat × Ns)) : IsDict (fnX v c) := fun h e => by cases e; simp
def bareF : Fun := ⟨.ok [], false, false, .ok (cs "f"), [], [], []⟩
theorem bare_dict : IsDict bareF := fun h e => by cases e; decide
def sX : Ob := .str (cs "X")
def objNs (v : Ob) : Ns := [(cs "X", v)]
/-- Wrong for a class: `__no_type_check__` not read; the MRO from the first to the last; `vars` before the globals; Annotated kept; Annotated always removed. Wrong for another object: `__no_type_check__` not read; the globals of the wrapper; a loop of `__wrapped__` ends; no TypeError; Annotated kept; a given `localns` not used. -/
def hintsWrong : Prop :=
  (let S := ClassHintsIs E0 O0 9; let f := fun (i : ClassIn) => classHints E0 O0 9 i.1 i.2.1 i.2.2;
    ¬ OnlyP S (fun i => f (false, i.2)) ∧ ¬ OnlyP S (fun i => f (i.1, i.2.1, i.2.2.reverse)) ∧ ¬ OnlyP S (fun i => f (i.1, i.2.1, i.2.2.map fun b => { b with glob := b.vars, vars := b.glob })) ∧
    ¬ OnlyP S (fun i => f (i.1, { i.2.1 with extras := true }, i.2.2)) ∧ ¬ OnlyP S (fun i => f (i.1, { i.2.1 with extras := false }, i.2.2))) ∧
  (let S := FunHintsIs E0 O0 9; let f := fun (i : FunIn) => funHints E0 O0 9 i.1 i.2.1 i.2.2; let N := fun (g : FunIn → R Ns) => ¬ ∀ i, IsDict i.2.2 → S i (g i);
    N (fun i => f (false, i.2)) ∧ N (fun i => f (i.1, i.2.1, { i.2.2 with chain := i.2.2.chain.take 1 })) ∧ N (fun i => f (i.1, i.2.1, { i.2.2 with chain := i.2.2.chain.dropLast })) ∧ N (fun i => f (i.1, i.2.1, { i.2.2 with known := true })) ∧
    N (fun i => f (i.1, { i.2.1 with extras := true }, i.2.2)) ∧ N (fun i => f (i.1, { i.2.1 with l := none }, i.2.2)))
theorem hintsWrong_proven : hintsWrong :=
  ⟨⟨notOnlyP (classHintsE E0 O0 9) (true, oX, [bX intT intT intT]) (by decide +kernel), notOnlyP (classHintsE E0 O0 9) (false, oX, [bX intT intT intT, bX strT intT intT]) (by decide +kernel), notOnlyP (classHintsE E0 O0 9) (false, oX, [bX sX intT strT]) (by decide +kernel),
    notOnlyP (classHintsE E0 O0 9) (false, oX, [bX (.ann intT [intT]) intT intT]) (by decide +kernel), notOnlyP (classHintsE E0 O0 9) (false, { oX with extras := true }, [bX (.ann intT [intT]) intT intT]) (by decide +kernel)⟩,
   notFun E0 O0 (true, oX, fnX intT []) (fnX_dict _ _) (by decide +kernel), notFun E0 O0 (false, oX, fnX sX [(0, objNs strT), (1, objNs intT)]) (fnX_dict _ _) (by decide +kernel), notFun E0 O0 (false, oX, fnX sX [(0, objNs strT), (0, objNs strT)]) (fnX_dict _ _) (by decide +kernel),
   notFun E0 O0 (false, oX, bareF) bare_dict (by decide +kernel), notFun E0 O0 (false, oX, fnX (.ann intT [intT]) []) (fnX_dict _ _) (by decide +kernel), notFun E0 O0 (false, { oX with l := some (objNs intT) }, fnX sX [(0, objNs strT)]) (fnX_dict _ _) (by decide +kernel)⟩
def HintsRow : Prop := (∀ (E : Env) (O : Outer) (n : Nat), OnlyP (ClassHintsIs E O n) (fun i => classHints E O n i.1 i.2.1 i.2.2) ∧ (∀ i, IsDict i.2.2 → ∀ r, FunHintsIs E O n i r ↔ r = funHints E O n i.1 i.2.1 i.2.2) ∧
    (∀ o b, NsIs o b (baseNs o b)) ∧ ∀ o a c g l, OnlyP (ValueIs E O n o a c g l) (hintValue E O n o a c g l)) ∧ hintsWrong
theorem hintsRow_proven : HintsRow := ⟨fun E O n => ⟨classHintsE E O n, fun i h r => funHintsE E O n i h r, nsIs, fun o a c g l => valueE E O n o a c g l⟩, hintsWrong_proven⟩

/-! ### `no_type_check` -/

/-- What one attribute of a class adds: the exception of its reading; nothing if it is not defined in the class; the assignment of True to `__no_type_check__` of a function itself, or of the function of a bound method, whose exception passes even if it is a TypeError; what the call `f` for a class does. -/
def PartIs (f : Nt → Marked) (q m : Option PStr) (a : Nt) (r : Marked) : Prop :=
  let Own := ∃ p, a.qual = some p ∧ p = q.getD [] ++ cs "." ++ a.name ∧ a.module = m
  (∀ e, a.read = some e → r = ([], some e)) ∧ (a.read = none → (¬ Own → r = ([], none)) ∧ (Own → (a.kind = .fn → r = ([(a.id, cs "__no_type_check__", .val 1 1)], none)) ∧ (∀ i, a.kind = .meth i → (a.set = none → r = ([(i, cs "__no_type_check__", .val 1 1)], none)) ∧ ∀ c e, a.set = some (c, e) → r = ([], some e)) ∧ (a.kind = .cls → r = f a) ∧ (a.kind = .other → r = ([], none))))
/-- One after the other, up to the first exception. -/
def SeqIs (l : List Marked) (r : Marked) : Prop := ((∀ x ∈ l, x.2 = none) → r = ((l.map (·.1)).flatten, none)) ∧ ∀ u x e w, l = u ++ (x, some e) :: w → (∀ y ∈ u, y.2 = none) → r = ((u.map (·.1)).flatten ++ x, some e)
/-- `no_type_check(arg)`, where `f` is `no_type_check` for the classes in it: for a class what its attributes add, in the order of `dir`, whose exception passes; then True is assigned to `__no_type_check__` of the object itself, where a TypeError of the assignment is caught and any other exception passes. -/
def NtcIs (f : Nt → Marked) (t : Nt) (r : Marked) : Prop := ∀ ps p : _, ps.length = t.attrs.length → (∀ (i : Nat) a x, t.attrs[i]? = some a → ps[i]? = some x → PartIs f t.qual t.module a x) → (t.kind = .cls → SeqIs ps p) → (t.kind ≠ .cls → p = ([], none)) →
  (p.2 ≠ none → r = p) ∧ (p.2 = none → (t.set = none → r = (p.1 ++ [(t.id, cs "__no_type_check__", .val 1 1)], none)) ∧ (∀ e, t.set = some (true, e) → r = (p.1, none)) ∧ (∀ e, t.set = some (false, e) → r = (p.1, some e)))
def partF (f : Nt → Marked) (q m : Option PStr) (a : Nt) : Marked := match a.read with
  | some e => ([], some e)
  | none => if ¬ own q m a then ([], none) else match a.kind with
    | .fn => ([(a.id, cs "__no_type_check__", .val 1 1)], none)
    | .meth i => match a.set with
      | none => ([(i, cs "__no_type_check__", .val 1 1)], none)
      | some (_, e) => ([], some e)
    | .cls => f a
    | .other => ([], none)
theorem partE (f : Nt → Marked) (q m : Option PStr) : OnlyP (PartIs f q m) (partF f q m) := by
  intro a r; unfold PartIs partF
  have h : (∃ p, a.qual = some p ∧ p = q.getD [] ++ cs "." ++ a.name ∧ a.module = m) ↔ own q m a = true := by unfold own; cases a.qual <;> simp
  dsimp only; rw [h]
  cases a.read <;> cases own q m a <;> cases a.kind <;> rcases a.set with _ | ⟨_, _⟩ <;> simp
def seqF : List Marked → Marked
  | [] => ([], none)
  | r :: l => match r.2 with
    | some e => (r.1, some e)
    | none => (r.1 ++ (seqF l).1, (seqF l).2)
theorem seqE : OnlyP SeqIs seqF := by
  intro l; induction l with
  | nil => intro r; unfold SeqIs seqF; simp
  | cons a l ih =>
    intro r; obtain ⟨x, e⟩ := a; cases e with
    | some e =>
      unfold SeqIs seqF; dsimp only; constructor
      · intro h; simpa using h.2 [] x e l rfl (by simp)
      · rintro rfl; refine ⟨fun h => absurd (h _ (.head _)) (by simp), fun u y e' w h1 h2 => ?_⟩
        cases u with
        | nil => cases h1; rfl
        | cons b u => cases h1; exact absurd (h2 _ (.head _)) (by simp)
    | none =>
      have hs := (ih (seqF l)).2 rfl
      show SeqIs ((x, none) :: l) r ↔ r = (x ++ (seqF l).1, (seqF l).2)
      constructor
      · intro h
        by_cases hl : ∀ y ∈ l, y.2 = none
        · rw [hs.1 hl]; simpa using h.1 (List.forall_mem_cons.2 ⟨rfl, hl⟩)
        · obtain ⟨u, y, e, w, h1, h2⟩ := firstErr l hl
          rw [hs.2 u y e w h1 h2]; subst h1; simpa using h.2 ((x, none) :: u) y e w rfl (List.forall_mem_cons.2 ⟨rfl, h2⟩)
      · rintro rfl; refine ⟨fun h => ?_, fun u y e w h1 h2 => ?_⟩
        · rw [hs.1 fun y hy => h y (.tail _ hy)]; simp
        · cases u with
          | nil => cases h1
          | cons b u => cases h1; rw [hs.2 u y e w rfl fun z hz => h2 z (.tail _ hz)]; simp
where firstErr : ∀ l : List Marked, (¬ ∀ y ∈ l, y.2 = none) → ∃ u y e w, l = u ++ (y, some e) :: w ∧ ∀ z ∈ u, z.2 = none
  | [], h => absurd (by simp) h
  | (x, some e) :: l, _ => ⟨[], x, e, l, rfl, by simp⟩
  | (x, none) :: l, h => by
    obtain ⟨u, y, e, w, h1, h2⟩ := firstErr l fun k => h (List.forall_mem_cons.2 ⟨rfl, k⟩)
    exact ⟨(x, none) :: u, y, e, w, by rw [h1]; rfl, List.forall_mem_cons.2 ⟨rfl, h2⟩⟩
def ntcF (f : Nt → Marked) (t : Nt) : Marked :=
  let p := if t.kind = .cls then seqF (t.attrs.map (partF f t.qual t.module)) else ([], none)
  match p.2 with
  | some e => (p.1, some e)
  | none => match t.set with
    | none => (p.1 ++ [(t.id, cs "__no_type_check__", .val 1 1)], none)
    | some (c, e) => (p.1, if c then none else some e)
theorem ntcE (f : Nt → Marked) : OnlyP (NtcIs f) (ntcF f) := by
  intro t r; unfold NtcIs ntcF
  have hf : ∀ ps : List Marked, (ps.length = t.attrs.length ∧ ∀ (i : Nat) a x, t.attrs[i]? = some a → ps[i]? = some x → PartIs f t.qual t.module a x) ↔ ps = t.attrs.map (partF f t.qual t.module) := by
    intro ps; constructor
    · rintro ⟨h1, h2⟩; apply List.ext_getElem?; intro i; rw [List.getElem?_map]
      cases h : t.attrs[i]? with
      | none => rw [List.getElem?_eq_none_iff] at h; exact List.getElem?_eq_none_iff.2 (by omega)
      | some a =>
        have hi := (List.getElem?_eq_some_iff.1 h).1
        have : ps[i]? = some (ps[i]'(by omega)) := List.getElem?_eq_getElem _
        rw [this]; exact congrArg some ((partE f _ _ a _).1 (h2 i a _ h this))
    · rintro rfl; refine ⟨by simp, fun i a x h1 h2 => ?_⟩
      rw [List.getElem?_map, h1] at h2; cases h2; exact (partE f _ _ a _).2 rfl
  have hp : ∀ p, ((t.kind = .cls → SeqIs (t.attrs.map (partF f t.qual t.module)) p) ∧ (t.kind ≠ .cls → p = ([], none))) ↔ p = if t.kind = .cls then seqF (t.attrs.map (partF f t.qual t.module)) else ([], none) := by
    intro p; by_cases h : t.kind = .cls
    · simp only [h, true_implies, ne_eq, not_true_eq_false, false_implies, and_true, if_true]; exact seqE _ _
    · simp [h]
  have : ∀ p : Marked, ((p.2 ≠ none → r = p) ∧ (p.2 = none → (t.set = none → r = (p.1 ++ [(t.id, cs "__no_type_check__", .val 1 1)], none)) ∧ (∀ e, t.set = some (true, e) → r = (p.1, none)) ∧ (∀ e, t.set = some (false, e) → r = (p.1, some e)))) ↔
      r = (match p.2 with | some e => (p.1, some e) | none => match t.set with | none => (p.1 ++ [(t.id, cs "__no_type_check__", .val 1 1)], none) | some (c, e) => (p.1, if c then none else some e)) := by
    rintro ⟨p, e⟩; cases e with
    | some e => simp
    | none => rcases t.set with _ | ⟨_ | _, e⟩ <;> simp
  rw [← this]
  exact ⟨fun h => h _ _ ((hf _).2 rfl).1 ((hf _).2 rfl).2 ((hp _).2 rfl).1 ((hp _).2 rfl).2, fun h ps p h1 h2 h3 h4 => by
    have := (hf ps).1 ⟨h1, h2⟩; subst this; rw [(hp p).1 ⟨h3, h4⟩]; exact h⟩
theorem marks_eq (q m : Option PStr) : ∀ l, marks q m l = seqF (l.map (partF noTypeCheck q m))
  | [] => by simp [marks, seqF]
  | a :: l => by
    rw [marks, List.map_cons, seqF, marks_eq q m l]
    show (match (partF noTypeCheck q m a).2 with | some e => _ | none => _) = _
    rfl
theorem ntc_eq (t : Nt) : noTypeCheck t = ntcF noTypeCheck t := by
  obtain ⟨i, k, q, n, m, s, rd, l⟩ := t; conv => lhs; unfold noTypeCheck
  rw [marks_eq]; rfl
mutual
/-- There is one function that does this for every object. -/
theorem ntc_uniq (f : Nt → Marked) (h : ∀ t, f t = ntcF f t) : ∀ t, f t = noTypeCheck t
  | .mk i k q n m s rd l => by
    rw [h, ntc_eq]; unfold ntcF; dsimp only [Nt.attrs, Nt.qual, Nt.module]; rw [ntc_uniqL f h q m l]
theorem ntc_uniqL (f : Nt → Marked) (h : ∀ t, f t = ntcF f t) (q m : Option PStr) : ∀ l : List Nt, l.map (partF f q m) = l.map (partF noTypeCheck q m)
  | [] => rfl
  | a :: l => by
    rw [List.map_cons, List.map_cons, ntc_uniqL f h q m l]; congr 1
    unfold partF; rw [ntc_uniq f h a]
end
theorem ntcOnly (f : Nt → Marked) : (∀ t, NtcIs f t (f t)) ↔ f = noTypeCheck :=
  ⟨fun h => funext (ntc_uniq f fun t => (ntcE f t _).1 (h t)), fun h => by subst h; exact fun t => (ntcE _ t _).2 (ntc_eq t)⟩
theorem notNtc {f : Nt → Marked} (t : Nt) (h : f t ≠ noTypeCheck t) : ¬ ∀ t, NtcIs f t (f t) := fun k => h (congrFun ((ntcOnly f).1 k) t)
def adopt (q m : Option PStr) (all : Bool) : Nt → Nt
  | .mk i k q' n m' s rd l => .mk i k (if all then some (q.getD [] ++ cs "." ++ n) else q') n (if all then m' else m) s rd l
def unread : Nt → Nt
  | .mk i k q n m s _ l => .mk i k q n m s none l
def unset : Nt → Nt
  | .mk i k q n m _ r l => .mk i k q n m none r l
def nC (qual : String) (set : Set) (l : List Nt) : Nt := .mk 0 .cls (some (cs qual)) (cs "C") (some (cs "m")) set none l
def nF (kind : NKind) (qual : String) (md : String) : Nt := .mk 1 kind (some (cs qual)) (cs "f") (some (cs md)) none none []
def nB : Nt := .mk 1 .other none [] none none (some ("ValueError", [])) []
def nM : Nt := .mk 1 (.meth 2) (some (cs "C.f")) (cs "f") (some (cs "m")) (some (true, "TypeError", [])) none []
/-- What `no_type_check(arg)` gives: the assignments are those of `noTypeCheck`; and `arg` itself, or the exception. -/
def NtcRes (t : Nt) (r : List (Nat × PStr × Ob) × R Nat) : Prop := r.1 = (noTypeCheck t).1 ∧ ((noTypeCheck t).2 = none → r.2 = .ok t.id) ∧ ∀ e, (noTypeCheck t).2 = some e → r.2 = .error e
theorem ntcResE : OnlyP NtcRes noTypeCheckR := by
  rintro t ⟨a, b⟩; unfold NtcRes noTypeCheckR; rcases noTypeCheck t with ⟨l, _ | e⟩ <;> simp
/-- Wrong: only the object itself; an inherited function too; a function of another module too; not the class itself; the TypeError passes; every exception is caught; an attribute that cannot be read is left out; an exception for the function of a method is caught; another name; another value. For the result: None, here another object; an exception that is lost. -/
def NtcRow : Prop := (∀ f : Nt → Marked, (∀ t, NtcIs f t (f t)) ↔ f = noTypeCheck) ∧ (let N := fun (f : Nt → Marked) => ¬ ∀ t, NtcIs f t (f t);
  N (fun t => ntcF noTypeCheck (.mk t.id t.kind t.qual t.name t.module t.set none [])) ∧ N (fun t => noTypeCheck (.mk t.id t.kind t.qual t.name t.module t.set none (t.attrs.map (adopt t.qual t.module true)))) ∧
  N (fun t => noTypeCheck (.mk t.id t.kind t.qual t.name t.module t.set none (t.attrs.map (adopt t.qual t.module false)))) ∧ N (fun t => ((noTypeCheck t).1.filter (·.1 ≠ t.id), (noTypeCheck t).2)) ∧
  N (fun t => noTypeCheck (.mk t.id t.kind t.qual t.name t.module (t.set.map fun p => (false, p.2)) none t.attrs)) ∧ N (fun t => ((noTypeCheck t).1, none)) ∧ N (fun t => noTypeCheck (.mk t.id t.kind t.qual t.name t.module t.set none (t.attrs.map unread))) ∧ N (fun t => noTypeCheck (.mk t.id t.kind t.qual t.name t.module t.set none (t.attrs.map unset))) ∧
  N (fun t => ((noTypeCheck t).1.map fun p => (p.1, cs "__no_type_checks__", p.2.2), (noTypeCheck t).2)) ∧ N (fun t => ((noTypeCheck t).1.map fun p => (p.1, p.2.1, .val 0 1), (noTypeCheck t).2))) ∧
  OnlyP NtcRes noTypeCheckR ∧ ¬ OnlyP NtcRes (fun t => ((noTypeCheckR t).1, (noTypeCheckR t).2.map fun _ => 7)) ∧ ¬ OnlyP NtcRes (fun t => ((noTypeCheckR t).1, .ok t.id))
theorem ntcRow_proven : NtcRow := ⟨ntcOnly,
  ⟨notNtc (nC "C" none [nF .fn "C.f" "m"]) (by decide +kernel), notNtc (nC "C" none [nF .fn "B.f" "m"]) (by decide +kernel), notNtc (nC "C" none [nF .fn "C.f" "k"]) (by decide +kernel),
  notNtc (nC "C" none []) (by decide +kernel), notNtc (nC "C" (some (true, "TypeError", [])) []) (by decide +kernel), notNtc (nC "C" (some (false, "ValueError", [])) []) (by decide +kernel),
  notNtc (nC "C" none [nB]) (by decide +kernel), notNtc (nC "C" none [nM]) (by decide +kernel), notNtc (nC "C" none []) (by decide +kernel), notNtc (nC "C" none []) (by decide +kernel)⟩,
  ntcResE, notOnlyP ntcResE (nC "C" none []) (by decide +kernel), notOnlyP ntcResE (nC "C" none [nB]) (by decide +kernel)⟩
end PyLean.CoreLibs.TypingMod
