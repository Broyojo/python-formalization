import PyLean.CoreLibs.TypingMod.Law5

/-! Laws for Lib/typing.py: `get_origin` and `get_args` take apart what a subscript made, and the subscript of the origin with these arguments makes the same alias again; for a generic class, for the special aliases, `Tuple` and `Callable`. -/

namespace PyLean.CoreLibs.TypingMod.Law

open PyLean.CoreLibs.Cli (PStr cs)

variable (E : Env)

/-! ### An argument that was checked once stays -/

theorem rest_ok (k : CKw) (a b : Ob) (h : checkRest E k a = .ok b) : a = b := by
  unfold checkRest at h
  split at h
  · cases hs : strOb E a <;> rw [hs] at h <;> cases h
  split at h
  · cases h; rfl
  split at h
  · cases h; rfl
  split at h
  · cases hs : strOb E a <;> rw [hs] at h <;> cases h
  cases a with
  | tup l => dsimp only at h; cases hs : rep E (.tup l) <;> rw [hs] at h <;> cases h
  | _ => cases h; rfl
theorem rest_msg (k k' : CKw) (a : Ob) (h1 : k.allow = k'.allow) (h2 : k.isArg = k'.isArg) (h : checkRest E k a = .ok a) : checkRest E k' a = .ok a := by
  have hi : invalidL k = invalidL k' := by unfold invalidL; rw [h1, h2]
  unfold checkRest at *; rw [← hi, ← h1]
  split
  · rename_i h3; rw [if_pos h3] at h; cases hs : strOb E a <;> rw [hs] at h <;> cases h
  rename_i h3; rw [if_neg h3] at h
  split
  · rfl
  rename_i h4; rw [if_neg h4] at h
  split
  · rfl
  rename_i h5; rw [if_neg h5] at h
  split
  · rename_i h6; rw [if_pos h6] at h; cases hs : strOb E a <;> rw [hs] at h <;> cases h
  rename_i h6; rw [if_neg h6] at h
  cases a with
  | tup l => dsimp only at h; cases hs : rep E (.tup l) <;> rw [hs] at h <;> cases h
  | _ => rfl
/-- No None and no str: these two are converted. -/
def Conv (a : Ob) : Prop := a ≠ .none ∧ ∀ s, a ≠ .str s
theorem conv_same (a : Ob) (m : Option PStr) (al : Bool) (o : Option Nat) (h : Conv a) : typeConvert E a m al o = .ok a := by
  unfold typeConvert; rw [if_neg h.1]; cases a <;> first | rfl | exact absurd rfl (h.2 _)
theorem conv_out (a b : Ob) (m : Option PStr) (al : Bool) (o : Option Nat) (h : typeConvert E a m al o = .ok b) : Conv b := by
  unfold typeConvert at h; split at h
  · cases h; exact ⟨nofun, fun _ => nofun⟩
  rename_i hn
  cases a with
  | str s =>
    dsimp only at h; unfold makeFwd at h; dsimp only at h
    cases hc : E.comp s with
    | error e => rw [hc] at h; dsimp only at h; split at h <;> cases h
    | ok u => rw [hc] at h; cases h; exact ⟨nofun, fun _ => nofun⟩
  | _ => cases h; exact ⟨hn, fun _ h => by cases h⟩
/-- `_type_check` with any text gives it back. -/
def Fixed (a : Ob) : Prop := ∀ msg, typeCheck E a { msg := msg } = .ok a
theorem check_fixed (a b : Ob) (msg : PStr) (h : typeCheck E a { msg := msg } = .ok b) : Fixed E b := by
  rw [typeCheck_eq] at h
  cases hc : typeConvert E a none false none with
  | error e => rw [hc] at h; cases h
  | ok c =>
    rw [hc, okB] at h; have := rest_ok E _ _ _ h; subst this
    intro m; rw [typeCheck_eq, conv_same E c _ _ _ (conv_out E _ _ _ _ _ hc), okB]; exact rest_msg E { msg := msg } _ c rfl rfl h
theorem mapM_out {α β : Type} (f : α → R β) (P : β → Prop) : ∀ (l : List α) (r : List β), (∀ a ∈ l, ∀ b, f a = .ok b → P b) → l.mapM f = .ok r → (∀ b ∈ r, P b) ∧ r.length = l.length
  | [], r, _, h => by cases h; exact ⟨fun _ h => (by cases h), rfl⟩
  | a :: l, r, hp, h => by
    rw [List.mapM_cons] at h; cases ha : f a with
    | error e => rw [ha] at h; cases h
    | ok b =>
      rw [ha, okB] at h; cases hl : l.mapM f with
      | error e => rw [hl] at h; cases h
      | ok bs =>
        rw [hl] at h; cases h
        have := mapM_out f P l bs (fun a h => hp a (.tail _ h)) hl
        exact ⟨fun c hc => (List.mem_cons.1 hc).elim (fun e => e ▸ hp a (.head _) b ha) (this.1 c), by simp [this.2]⟩
def noEll (l : List Ob) : List Ob := l.map fun a => if a = typingEll then .ell else a
theorem noEll_twice (l : List Ob) : noEll (noEll l) = noEll l := by
  unfold noEll; rw [List.map_map]; refine List.map_congr_left fun a _ => ?_
  show (if (if a = typingEll then Ob.ell else a) = typingEll then Ob.ell else (if a = typingEll then Ob.ell else a)) = _
  by_cases h : a = typingEll
  · rw [if_pos h, if_neg (by decide)]
  · rw [if_neg h, if_neg h]
theorem fixed_ell : Fixed E .ell := fun _ => rfl
theorem fixed_noEll {l : List Ob} (h : ∀ a ∈ l, Fixed E a) : ∀ a ∈ noEll l, Fixed E a := fun a ha => by
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha; split
  · exact fixed_ell E
  · exact h b hb
theorem gen_out {k : Kind} {o : Ob} {l : List Ob} {n : Option String} {i : Bool} {a : Ob} (h : mkGen E k o l n i = .ok a) : a = .gen k o (noEll l) n i ∧ ∀ l', noEll l' = noEll l → mkGen E k o l' n i = .ok a := by
  unfold mkGen at h; cases hc : collect E (isGP o) false l with
  | error e => rw [hc] at h; cases h
  | ok c =>
    rw [hc, okB] at h; injection h with h; subst h
    refine ⟨rfl, fun l' e => ?_⟩
    have h1 : collect E (isGP o) false l' = .ok c := by rw [← collect_ell E _ _ l', show (l'.map fun x => if x = typingEll then Ob.ell else x) = noEll l from e, noEll, collect_ell, hc]
    unfold mkGen; rw [h1, okB]; exact congrArg (fun x => Except.ok (Ob.gen k o x n i)) e

/-! ### Special aliases, Tuple, Callable -/

/-- An alias with the arguments `l`: the origin and the arguments are given back; the subscript `f` with the arguments makes it again; so does what `__reduce__` gives, which is the special alias by its name and an argument. -/
def TakenApart (f : Ob → R Ob) (o : Ob) (name : String) (a : Ob) : Prop :=
  getOrigin E a = o ∧ (o ≠ abcCallable → f (.tup (getArgs a)) = .ok a) ∧ ∃ x, reduce a = .ok (.sga name, x) ∧ f x = .ok a
theorem reduce_items (o : Ob) (l : List Ob) (n : String) (i : Bool) : ∃ x, reduce (.gen .plain o l (some n) i) = .ok (.sga n, x) ∧ items x = l := by
  match l with
  | [] => exact ⟨_, rfl, rfl⟩
  | [a] => cases a <;> exact ⟨_, rfl, rfl⟩
  | a :: b :: l => cases a <;> exact ⟨_, rfl, rfl⟩
theorem args_gen (k : Kind) (o : Ob) (l : List Ob) (n i) (h : o ≠ abcCallable) : getArgs (.gen k o l n i) = l := by
  unfold getArgs shouldUnflatten; dsimp only; rw [show decide (o = abcCallable) = false by simpa using h]; rfl
/-- `X[...]` for a special alias X such as List or Dict, whose defaults are types. -/
def SpecialParts : Prop := ∀ (s : Sga) (x a : Ob), (∀ d ∈ s.defaults, Fixed E d) → s.getitem E x = .ok a → TakenApart E (s.getitem E) s.origin s.name a
theorem specialParts : SpecialParts E := by
  intro s x a hd h
  have fin : ∀ l, (∀ b ∈ l, Fixed E b) → (l.length : Int) = s.nparams → s.copyWith E l = .ok a → TakenApart E (s.getitem E) s.origin s.name a := by
    intro l hl hn hc
    obtain ⟨rfl, h2⟩ := gen_out E hc
    have again : ∀ y, items y = noEll l → s.getitem E y = .ok (.gen .plain s.origin (noEll l) (some s.name) s.inst) := fun y hy => by
      have hlen : ((noEll l).length : Int) = s.nparams := by rw [← hn]; simp [noEll]
      unfold Sga.getitem; rw [hy, mapM_id _ _ fun b hb => fixed_noEll E hl b hb _, okB]; dsimp only
      rw [if_neg (c := s.defaults ≠ [] ∧ ((noEll l).length : Int) < s.nparams ∧ _) (by omega), if_neg (by simp [hlen])]
      exact h2 _ (noEll_twice l)
    obtain ⟨y, h3, h4⟩ := reduce_items s.origin (noEll l) s.name s.inst
    exact ⟨rfl, fun ho => again _ (by rw [args_gen _ _ _ _ _ ho]; rfl), y, h3, again y h4⟩
  unfold Sga.getitem at h
  cases hm : (items x).mapM fun a => typeCheck E a { msg := cs "Parameters to generic types must be types." } with
  | error e => rw [hm] at h; cases h
  | ok ps =>
    have hps := (mapM_out _ (Fixed E) _ _ (fun a _ b hb => check_fixed E a b _ hb) hm).1
    rw [hm, okB] at h; dsimp only at h
    split at h
    · rename_i hc; split at h
      · split at h <;> cases h
      · rename_i hn; refine fin _ (fun b hb => (List.mem_append.1 hb).elim (hps b) fun hb => hd b (List.mem_of_mem_drop hb)) (by simpa using hn) h
    · split at h
      · split at h <;> cases h
      · rename_i hn; exact fin _ hps (by simpa using hn) h
/-- `Tuple[...]`, also with `...`. -/
def TupleParts : Prop := ∀ (s : Sga) (x a : Ob), s.tupleGetitem E x = .ok a → TakenApart E (s.tupleGetitem E) s.origin s.name a
theorem tupleParts : TupleParts E := by
  intro s x a h
  have fin : ∀ l, (∀ b ∈ noEll l, Fixed E b) → s.copyWith E l = .ok a → TakenApart E (s.tupleGetitem E) s.origin s.name a := by
    intro l hl hc
    obtain ⟨rfl, h2⟩ := gen_out E hc
    have again : ∀ y, items y = noEll l → s.tupleGetitem E y = .ok (.gen .plain s.origin (noEll l) (some s.name) s.inst) := fun y hy => by
      unfold Sga.tupleGetitem; dsimp only; rw [hy]; split
      · rename_i he
        rw [mapM_id _ _ fun b hb => hl b ((List.dropLast_sublist _).subset hb) _, okB]
        refine h2 _ ?_
        have h5 : noEll l = (noEll l).dropLast ++ [.ell] := by
          obtain ⟨m, hm⟩ := List.getLast?_eq_some_iff.1 he.2; rw [hm, List.dropLast_concat]
        have h6 : noEll ((noEll l).dropLast ++ [typingEll]) = noEll ((noEll l).dropLast ++ [.ell]) := by unfold noEll; rw [List.map_append, List.map_append]; rfl
        rw [h6, ← h5, noEll_twice]
      · rw [mapM_id _ _ fun b hb => hl b hb _, okB]; exact h2 _ (noEll_twice l)
    obtain ⟨y, h3, h4⟩ := reduce_items s.origin (noEll l) s.name s.inst
    exact ⟨rfl, fun ho => again _ (by rw [args_gen _ _ _ _ _ ho]; rfl), y, h3, again y h4⟩
  unfold Sga.tupleGetitem at h; dsimp only at h; split at h
  · cases hm : (items x).dropLast.mapM fun a => typeCheck E a { msg := cs "Tuple[t, ...]: t must be a type." } with
    | error e => rw [hm] at h; cases h
    | ok l =>
      rw [hm, okB] at h; have hl := (mapM_out _ (Fixed E) _ _ (fun a _ b hb => check_fixed E a b _ hb) hm).1
      refine fin _ (fun b hb => ?_) h
      unfold noEll at hb; rw [List.map_append] at hb; rcases List.mem_append.1 hb with hb | hb
      · exact fixed_noEll E hl b hb
      · rw [List.mem_singleton.1 hb]; exact fixed_ell E
  · cases hm : (items x).mapM fun a => typeCheck E a { msg := cs "Tuple[t0, t1, ...]: each t must be a type." } with
    | error e => rw [hm] at h; cases h
    | ok l => rw [hm, okB] at h; exact fin _ (fixed_noEll E (mapM_out _ (Fixed E) _ _ (fun a _ b hb => check_fixed E a b _ hb) hm).1) h
/-- `Callable[args, result]`: `get_args` gives two objects, the first a list of the types of the parameters, or `...`, a ParamSpec or a Concatenate; and Callable with the two is the alias again, as with what `__reduce__` gives. No parameter has a tuple or a list as its type. -/
def CallableParts : Prop := ∀ (s : Sga) (x a : Ob), s.origin = abcCallable → s.name = "Callable" → s.callGetitem E x = .ok a → (∀ b ∈ genArgs a, ∀ l, b ≠ .tup l ∧ b ≠ .lst l) →
  getOrigin E a = abcCallable ∧ (getArgs a).length = 2 ∧ s.callGetitem E (.tup (getArgs a)) = .ok a ∧ ∃ y, reduce a = .ok (.sga "Callable", y) ∧ s.callGetitem E y = .ok a
theorem callGet (s : Sga) (a r : Ob) : s.callGetitem E (.tup [a, r]) = s.callInner E (tupled a) r := by cases a <;> rfl
def headP : List Ob → Bool
  | a :: _ => isParamExpr a
  | [] => false
theorem flat_iff (l : List Ob) : shouldUnflatten abcCallable l = !(decide (l.length = 2) && headP l) := by cases l <;> rfl
theorem head_iff (l : List Ob) : (l.head?.map isParamExpr).getD false = headP l := by cases l <;> rfl
theorem callableParts : CallableParts E := by
  intro s x a ho hname h hp
  -- the parameters that are given, and the checked result
  have built : ∃ l r, s.callCopy E (l ++ [r]) = .ok a ∧ Fixed E r ∧ ∀ b ∈ l, Conv b := by
    have hx : ∃ args result, x = .tup [args, result] := by
      unfold Sga.callGetitem at h; split at h
      · exact ⟨_, _, rfl⟩
      · cases h
    obtain ⟨args, result, rfl⟩ := hx
    rw [callGet] at h; unfold Sga.callInner at h
    cases hr : typeCheck E result { msg := cs "Callable[args, result]: result must be a type." } with
    | error e => rw [hr] at h; cases h
    | ok r =>
      rw [hr, okB] at h; by_cases he : tupled args = .ell
      · rw [if_pos he] at h
        exact ⟨[typingEll], r, h, check_fixed E _ _ _ hr, fun b hb => by rw [List.mem_singleton.1 hb]; exact ⟨nofun, fun _ => nofun⟩⟩
      · rw [if_neg he] at h
        cases hm : (items (tupled args)).mapM fun a => typeConvert E a none false none with
        | error e => rw [hm] at h; cases h
        | ok l => rw [hm, okB] at h; exact ⟨l, r, h, check_fixed E _ _ _ hr, (mapM_out _ Conv _ _ (fun a _ b hb => conv_out E a b _ _ _ hb) hm).1⟩
  obtain ⟨l, r, hc, hr, hl⟩ := built
  obtain ⟨e, h2⟩ := gen_out E hc
  have hargs : noEll (l ++ [r]) = noEll l ++ noEll [r] := by unfold noEll; rw [List.map_append]
  -- the last argument
  let r' : Ob := if r = typingEll then .ell else r
  have hr' : Fixed E r' := by show Fixed E (if r = typingEll then .ell else r); split; exact fixed_ell E; exact hr
  have hargs' : noEll (l ++ [r]) = noEll l ++ [r'] := hargs
  have hl' : ∀ b ∈ noEll l, Conv b := fun b hb => by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hb; split
    · exact ⟨nofun, fun _ => nofun⟩
    · exact hl c hc
  have inner : ∀ y, y ≠ .ell → items y = noEll l → s.callInner E y r' = .ok a := fun y hy hi => by
    unfold Sga.callInner; rw [hr' _, okB, if_neg hy, hi, mapM_id _ _ fun b hb => conv_same E b _ _ _ (hl' b hb), okB]
    exact h2 _ (by rw [← hargs', noEll_twice])
  have listed : s.callGetitem E (.tup [.lst (noEll l), r']) = .ok a := inner (.tup (noEll l)) (fun h => by cases h) rfl
  have single : ∀ b, noEll l = [b] → isParamExpr b = true → s.callGetitem E (.tup [b, r']) = .ok a := fun b hb hi => by
    have hnt := hp b (by rw [e]; show b ∈ noEll (l ++ [r]); rw [hargs', hb]; exact .head _)
    have hm : tupled b = b := by cases b <;> first | rfl | exact absurd rfl (hnt _).2
    rw [callGet, hm]; by_cases hell : b = .ell
    · subst hell; unfold Sga.callInner; rw [hr' _, okB, if_pos rfl]
      refine h2 _ ?_
      have : noEll ([typingEll, r']) = noEll ([Ob.ell] ++ [r']) := by unfold noEll; rfl
      rw [this, ← hb, ← hargs', noEll_twice]
    · refine inner b hell ?_
      cases b <;> first | exact hb.symm | exact absurd rfl (hnt _).1
  subst e; rw [hargs', ho]
  have hd : (noEll l ++ [r']).dropLast = noEll l := List.dropLast_concat
  have hla : (noEll l ++ [r']).getLast? = some r' := by simp
  have hcase : (∃ b, noEll l = [b] ∧ isParamExpr b = true) ∨ ¬ ((noEll l ++ [r']).length = 2 ∧ headP (noEll l ++ [r']) = true) := by
    cases hn : noEll l with
    | nil => right; simp
    | cons b m => cases m with
      | nil => cases hb : isParamExpr b with
        | true => exact .inl ⟨b, rfl, hb⟩
        | false => right; simp [headP, hb]
      | cons c m => right; simp
  rw [hargs', ho] at listed single
  rcases hcase with ⟨b, hb, hi⟩ | hn
  · rw [hb]
    have hga : getArgs (.gen .callable abcCallable ([b] ++ [r']) (some s.name) s.inst) = [b, r'] := by
      unfold getArgs shouldUnflatten; simp [hi]
    have hre : reduce (.gen .callable abcCallable ([b] ++ [r']) (some s.name) s.inst) = .ok (.sga "Callable", .tup [b, r']) := by
      unfold reduce; simp [hi]
    have := single b hb hi; rw [hb] at this
    exact ⟨rfl, by rw [hga]; rfl, by rw [hga]; exact this, _, hre, this⟩
  · have hga : getArgs (.gen .callable abcCallable (noEll l ++ [r']) (some s.name) s.inst) = [.lst (noEll l), r'] := by
      unfold getArgs; dsimp only; rw [flat_iff, if_pos, hd, hla]; rfl
      rw [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not]
      by_cases h2 : (noEll l ++ [r']).length = 2
      · exact .inr (Bool.eq_false_iff.2 fun h => hn ⟨h2, h⟩)
      · exact .inl h2
    have hre : reduce (.gen .callable abcCallable (noEll l ++ [r']) (some s.name) s.inst) = .ok (.sga "Callable", .tup [.lst (noEll l), r']) := by
      unfold reduce; dsimp only; rw [head_iff, if_neg hn, hd, hla]
    exact ⟨rfl, by rw [hga]; rfl, by rw [hga]; exact listed, _, hre, listed⟩

/-! ### Generic classes -/

/-- `C[...]` for a class C with the type parameters `ps`, each with a value that fits: the origin is C, the arguments are the values in this order (a list for a ParamSpec as a tuple, those for a TypeVarTuple in its place), and C with these arguments is the alias again. -/
def ClassParts : Prop := ∀ (σ : Sub) (n : Nat) (ps : List Ob) (x : Ob) (c : Bool), n ≠ 1 → n ≠ 2 → n ≠ 4 → E.cPar n = some ps → ps ≠ [] → ps.Nodup → (∀ p ∈ ps, Fits E σ p) → Uni ps → items x = argsFor σ c ps →
  ∃ a, subscript E (.cls n) x = .ok a ∧ getOrigin E a = .cls n ∧ getArgs a = argsFor σ false ps ∧ subscript E (.cls n) (.tup (getArgs a)) = .ok a
theorem raws_trees (σ : Sub) : ∀ ps : List Ob, argsFor σ false ps = embs (ps.flatMap (treesOf σ))
  | [] => rfl
  | p :: ps => by
    show rawOf σ false p ++ argsFor σ false ps = _
    rw [List.flatMap_cons, embs_append, raws_trees σ ps]; congr 1
    cases p with
    | ps n => show [plOb false (σ.ps n)] = [emb (σ.ps n)]; cases σ.ps n <;> rfl
    | _ => rfl
theorem trees_ok (σ : Sub) (ps : List Ob) (h : ∀ p ∈ ps, Fits E σ p) : oks 3 (ps.flatMap (treesOf σ)) = true := by
  refine (oks_iff _ _).2 fun t ht => ?_
  obtain ⟨p, hp, ht⟩ := List.mem_flatMap.1 ht; have hf := h p hp
  cases p with
  | tv n => rw [List.mem_singleton.1 ht]; exact ok_mono _ hf (by omega) (by omega)
  | ps n => rw [List.mem_singleton.1 ht]; exact isPl_ok _ hf
  | tvt n => exact ok_mono t ((oks_iff _ _).1 hf.1 t ht) (by omega) (by omega)
  | _ => cases hf
theorem class_get (σ : Sub) (n : Nat) (ps : List Ob) (x : Ob) (c : Bool) (h1 : n ≠ 1) (h2 : n ≠ 2) (hc : E.cPar n = some ps) (hne : ps ≠ []) (hn : ps.Nodup) (hf : ∀ p ∈ ps, Fits E σ p) (hu : Uni ps) (hx : items x = argsFor σ c ps) :
    subscript E (.cls n) x = .ok (.gen .plain (.cls n) (argsFor σ false ps) none true) := by
  have raws : ∀ a ∈ argsFor σ c ps, typeConvert E a none false none = .ok a := fun a ha => by
    obtain ⟨z, hz, h⟩ := List.mem_flatMap.1 ha; exact (anyLen_raw E σ c z (hf z hz) a h).2.2
  obtain ⟨c', b', hp⟩ := prep E σ (E.cRep n) c ps [] [] false hn hf hu rfl (fun a ha => by cases ha)
  simp only [List.nil_append] at hp
  have hs : checkSpec E (E.cRep n) ps (ps.map (finOf σ c')).length = .ok () := by
    unfold checkSpec; rw [if_neg hne, if_pos (by simp)]; rfl
  show getItem E (depth (.cls n) + 1) (.cls n) x = _
  unfold getItem; dsimp only; rw [if_pos (by simp [hc])]
  unfold classGetitem; rw [hx, mapM_id _ _ raws, okB, if_neg (by rw [isGP_ne ⟨h1, h2⟩]; decide), hc]; dsimp only
  rw [show prepareAll E (E.cRep n) ps ⟨false, argsFor σ c ps⟩ = _ from hp, okB]; dsimp only
  rw [hs, okB]
  have hz : (ps.zip (ps.map (finOf σ c'))).mapM (fun (pb : Ob × Ob) => if isTvt pb.1 then iter pb.2 else pure [pb.2]) = .ok ((ps.zip (ps.map (finOf σ c'))).map fun pb => rawOf σ false pb.1) := by
    refine mapM_pure _ _ _ fun pb hpb => ?_
    have h3 : pb.2 = finOf σ c' pb.1 ∧ pb.1 ∈ ps := by
      rw [List.zip_map_right] at hpb; obtain ⟨⟨u, v⟩, h4, rfl⟩ := List.mem_map.1 hpb
      have h5 : u = v ∧ u ∈ ps := by
        obtain ⟨i, h5⟩ := List.getElem?_of_mem h4; rw [List.getElem?_zip_eq_some] at h5
        exact ⟨Option.some.inj (h5.1.symm.trans h5.2), List.mem_of_getElem? h5.1⟩
      exact ⟨by rw [show u = v from h5.1]; rfl, h5.2⟩
    obtain ⟨p, b⟩ := pb; dsimp only at h3 ⊢; rw [h3.1]; have hp := hf p h3.2
    cases p with
    | tv m => rfl
    | ps m => show Except.ok [emb (σ.ps m)] = Except.ok [plOb false (σ.ps m)]; cases σ.ps m <;> rfl
    | tvt m => cases c' <;> rfl
    | _ => cases hp
  rw [hz, okB]
  have hm : ((ps.zip (ps.map (finOf σ c'))).map fun pb => rawOf σ false pb.1).flatten = argsFor σ false ps := by
    unfold argsFor; rw [List.flatMap_def]; congr 1
    rw [show (fun pb : Ob × Ob => rawOf σ false pb.1) = rawOf σ false ∘ Prod.fst from rfl, ← List.map_map, List.map_fst_zip (by simp)]
  rw [hm, raws_trees]
  have ht := trees_ok E σ ps hf
  unfold mkGen; rw [isGP_ne ⟨h1, h2⟩, collect_trees E _ _ ht, okB]
  refine congrArg (fun l => Except.ok (Ob.gen .plain (.cls n) l none true)) ?_
  refine (List.map_congr_left fun a ha => ?_).trans (List.map_id _)
  rw [embs_map] at ha; obtain ⟨t, h, rfl⟩ := List.mem_map.1 ha
  exact if_neg (not_ell t _ ((oks_iff _ _).1 ht t h))
theorem classParts : ClassParts E := by
  intro σ n ps x c h1 h2 h4 hc hne hn hf hu hx
  have ha : getArgs (.gen .plain (.cls n) (argsFor σ false ps) none true) = argsFor σ false ps := args_gen _ _ _ _ _ fun h => h4 (by cases h; rfl)
  exact ⟨_, class_get E σ n ps x c h1 h2 hc hne hn hf hu hx, rfl, ha, by rw [ha]; exact class_get E σ n ps _ false h1 h2 hc hne hn hf hu rfl⟩
def sgL : Sga := ⟨listT, 1, "List", false, []⟩
def sgC : Sga := ⟨abcCallable, 2, "Callable", true, []⟩
/-- Wrong: `get_args` gives the `__args__` of a Callable flat; `get_origin` gives nothing for an alias; the result of a subscript with more arguments than parameters is an alias of the first ones. -/
theorem partsWrong : (¬ ∀ x a, sgC.callGetitem E0 x = .ok a → (∀ b ∈ genArgs a, ∀ l, b ≠ .tup l ∧ b ≠ .lst l) → sgC.callGetitem E0 (.tup (genArgs a)) = .ok a) ∧ (¬ ∀ x a, sgL.getitem E0 x = .ok a → Ob.none = sgL.origin) ∧
    (¬ ∀ x a, sgC.callGetitem E0 x = .ok a → (getArgs a).length = (genArgs a).length) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := h (.tup [.lst [intT, strT], intT]) (.gen .callable abcCallable [intT, strT, intT] (some "Callable") true) (by decide +kernel) (by simp [genArgs, intT, strT]); revert this; decide +kernel
  · have := h intT (.gen .plain listT [intT] (some "List") false) (by decide +kernel); revert this; decide +kernel
  · have := h (.tup [.lst [intT, strT], intT]) (.gen .callable abcCallable [intT, strT, intT] (some "Callable") true) (by decide +kernel); revert this; decide +kernel
def PartsLaw : Prop := (∀ E : Env, SpecialParts E ∧ TupleParts E ∧ CallableParts E ∧ ClassParts E) ∧ (type_of% partsWrong)
theorem partsLaw_proven : PartsLaw := ⟨fun E => ⟨specialParts E, tupleParts E, callableParts E, classParts E⟩, partsWrong⟩
end PyLean.CoreLibs.TypingMod.Law
