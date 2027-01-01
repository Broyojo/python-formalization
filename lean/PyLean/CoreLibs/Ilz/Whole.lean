import PyLean.CoreLibs.Ilz.Proofs

/-! Ilz: the other functions, the laws of all, and that they leave one answer. -/

namespace PyLean.CoreLibs.Ilz
open PyLean.CoreLibs.Flp (T cs)

section
variable {O S : Type} [DecidableEq O] {W : World O S}

theorem exc_iff {s : St O S} : IsExc W s ↔ isExc_ W s = true := by
  unfold IsExc isExc_
  rcases s.exc with _ | e <;> simp
/-- Three ways to go on after a number -/
theorem sign_iff {n : Int} {A B C : Prop} : ((n < 0 → A) ∧ (n = 0 → B) ∧ (0 < n → C)) ↔ if n < 0 then A else if n = 0 then B else C := by
  rcases Int.lt_trichotomy n 0 with h | h | h
  · have h2 : ¬0 < n := by omega
    have h3 : n ≠ 0 := by omega
    simp [h, h2, h3]
  · simp [h]
  · have h2 : ¬n < 0 := by omega
    have h3 : n ≠ 0 := by omega
    simp [h, h2, h3]
theorem init_iff {o : O} {s : St O S} {bad yes no : St O S → Prop} :
    (Finds (W.get (.attr o (W.id (cs "__spec__"))) s) bad no fun spec s => let n := W.num (.isInitializing spec) s; (n.1 < 0 → bad n.2) ∧ (n.1 = 0 → no n.2) ∧ (0 < n.1 → yes n.2)) ↔
      if (init_ W o s).1 < 0 then bad (init_ W o s).2 else if (init_ W o s).1 = 0 then no (init_ W o s).2 else yes (init_ W o s).2 := by
  dsimp only
  simp only [sign_iff]
  unfold init_ Finds
  rcases W.get (.attr o (W.id (cs "__spec__"))) s with ⟨_ | _ | spec, u⟩ <;> simp
theorem busy_iff {m : Option O × St O S} {bad yes no : St O S → Prop} :
    Initializing W m bad yes no ↔ if (busy_ W m).1 < 0 then bad (busy_ W m).2 else if (busy_ W m).1 = 0 then no (busy_ W m).2 else yes (busy_ W m).2 := by
  unfold Initializing
  rcases m with ⟨_ | o, s⟩
  · unfold busy_
    by_cases h : s.exc = none <;> simp [h]
  · dsimp only at *
    simp only [reduceCtorEq, false_imp_iff, true_and, Option.some.injEq, forall_eq', init_iff, busy_]
    exact Iff.rfl
/-- The last part of release_, from the module of the parent on -/
def drop_ (W : World O S) (child subs : O) (i : Int × St O S) : Int × St O S :=
  if i.1 < 0 then (-1, i.2) else if i.1 ≠ 0 then W.num (.setItem subs child W.nothing) i.2 else W.num (.pop subs child) i.2
def rc_ (r : Int × St O S) : Int × St O S := (if r.1 < 0 then -1 else 0, r.2)
theorem release_iff {name parent child subs : O} {bind : Int} {s : St O S} {r} :
    Release W name parent child subs bind s r ↔ r = rc_ (release_ W name parent child subs bind s) := by
  unfold Release release_
  simp only [busy_iff, exc_iff, works_iff]
  rcases e11 : busy_ W (W.call (.lookup name) s) with ⟨n, u⟩
  by_cases h0 : n = 0
  · subst h0
    simp only [Int.lt_irrefl, if_false, if_true, ne_eq, not_true_eq_false]
    rcases e12 : W.call (.lookup parent) u with ⟨m, v⟩
    rcases hb : busy_ W (m, v) with ⟨i, w⟩
    dsimp only
    by_cases i1 : i < 0
    · have i2 : i ≠ 0 := by omega
      rcases m with _ | mod <;> simp [i1, i2, rc_, *]
    · by_cases i2 : i = 0
      · subst i2
        rcases m with _ | mod
        · rcases e13 : W.num (.pop subs child) w with ⟨p, x⟩
          by_cases hp : p < 0 <;> simp [rc_, hp, *]
        · by_cases b : bind = 0
          · rcases e14 : W.num (.pop subs child) w with ⟨p, x⟩
            by_cases hp : p < 0 <;> simp [b, rc_, hp, *]
          · rcases e15 : W.isExactModule mod w.out with _ | _
            · rcases e16 : W.num (.pop subs child) w with ⟨p, x⟩
              by_cases hp : p < 0 <;> simp [b, rc_, hp, *]
            · rcases e17 : W.num (.contains subs child) w with ⟨c, x⟩
              by_cases hc : 0 < c
              · have hc2 : ¬c ≤ 0 := by omega
                rcases hv : W.call (.lookup name) x with ⟨_ | o, y⟩
                · rcases e18 : W.num (.pop subs child) y with ⟨p, z⟩
                  by_cases hp : p < 0 <;> simp [b, hc, hc2, hv, rc_, hp, *]
                · by_cases ho : o = W.nothing
                  · rcases e19 : W.num (.pop subs child) y with ⟨p, z⟩
                    by_cases hp : p < 0 <;> simp [b, hc, hc2, hv, rc_, hp, ho, *]
                  · rcases hd : W.num (.setDefault (W.dict mod) child o) y with ⟨d, z⟩
                    by_cases hd1 : d < 0
                    · simp [b, hc, hc2, hv, ho, hd, hd1, rc_, *]
                    · rcases hq : W.num (.pop subs child) z with ⟨p, a⟩
                      by_cases hp : p < 0 <;> simp [b, hc, hc2, hv, ho, hd, hd1, rc_, hp, hq, *]
              · have hc2 : c ≤ 0 := by omega
                rcases e20 : W.num (.pop subs child) x with ⟨p, z⟩
                by_cases hp : p < 0 <;> simp [b, hc, hc2, rc_, hp, *]
      · rcases hq : W.num (.setItem subs child W.nothing) w with ⟨p, x⟩
        by_cases hp : p < 0 <;> rcases m with _ | mod <;> simp [i1, i2, rc_, hp, hq, *]
  · by_cases h1 : n < 0
    · rcases e21 : isExc_ W u with _ | _ <;> simp [h0, h1, rc_, *]
    · rcases e22 : isExc_ W u with _ | _ <;> simp [h0, h1, rc_, *]
theorem split_iff {t : List Nat} {A : Prop} {P : Nat → Prop} :
    ((46 ∉ t → A) ∧ ∀ front last, t = front ++ 46 :: last → 46 ∉ last → P front.length) ↔ (match lastDot t t.length with | none => A | some d => P d) := by
  cases h : lastDot t t.length with
  | none =>
    have n : 46 ∉ t := fun m => by
      obtain ⟨i, a, b⟩ := List.getElem_of_mem m
      exact lastDot_none h i a (by rw [List.getElem?_eq_getElem a, b])
    refine ⟨fun k => k.1 n, fun k => ⟨fun _ => k, fun f l e _ => absurd ?_ n⟩⟩
    rw [e]; exact List.mem_append_right _ List.mem_cons_self
  | some d =>
    obtain ⟨a, b, c⟩ := lastDot_some h
    have e : t = t.take d ++ 46 :: t.drop (d + 1) := by
      have g : t[d] = 46 := by rw [List.getElem?_eq_getElem a] at b; exact Option.some.inj b
      have z := (List.take_append_drop d t).symm
      rw [List.drop_eq_getElem_cons a, g] at z
      exact z
    have l : (t.take d).length = d := by rw [List.length_take]; omega
    have n : 46 ∉ t.drop (d + 1) := fun m => by
      obtain ⟨i, p, q⟩ := List.getElem_of_mem m
      rw [List.length_drop] at p
      rw [List.getElem_drop] at q
      exact c (d + 1 + i) (by omega) (by omega) (by rw [List.getElem?_eq_getElem (by omega), q])
    refine ⟨fun k => by have := k.2 _ _ e n; rw [l] at this; exact this, fun k => ⟨fun m => absurd (by rw [e]; exact List.mem_append_right _ List.mem_cons_self) m, fun f x h1 h2 => ?_⟩⟩
    have : f.length = d := by
      rcases Nat.lt_trichotomy f.length d with z | z | z
      · refine absurd b ?_
        intro q
        rw [h1, List.getElem?_append_right (by omega)] at q
        obtain ⟨j, hj⟩ : ∃ j, d - f.length = j + 1 := ⟨d - f.length - 1, by omega⟩
        rw [hj, List.getElem?_cons_succ] at q
        exact h2 (List.mem_of_getElem? q)
      · exact z
      · refine absurd ?_ (c f.length z (by rw [h1, List.length_append, List.length_cons]; omega))
        rw [h1, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
        rfl
    rw [this]; exact k
theorem clear_iff {name : O} {bind : Int} {s : St O S} {r} : ClearSays W name bind s r ↔ r = clear_ W name bind s := by
  obtain ⟨ex, lm, pe, fi, ou⟩ := s
  unfold ClearSays clear_
  dsimp only
  rcases pe with _ | p
  · simp
  · by_cases z : W.size p ou = 0
    · simp [z, *]
    · rcases e23 : W.findFails name (W.text name).length ou with _ | x
      · simp only [reduceCtorEq, false_imp_iff, true_and, Option.some.injEq, forall_eq', z, ne_eq, not_false_eq_true, forall_const, implies_true, if_false]
        refine Iff.trans (split_iff (A := r = (0, ⟨ex, lm, some p, fi, ou⟩)) (P := fun d => (∀ x, W.sub name (d + 1) (W.text name).length ou = .error x → r = (-1, ⟨some x, lm, some p, fi, ou⟩)) ∧
          ∀ child, W.sub name (d + 1) (W.text name).length ou = .ok child → Cut (W.sub name 0 d ou) ⟨ex, lm, some p, fi, ou⟩ (fun s => r = (-1, s)) fun parent =>
            Finds (W.get (.item p parent) ⟨ex, lm, some p, fi, ou⟩) (fun s => r = (-1, s)) (fun s => r = (0, s)) fun subs s =>
              ((W.num (.contains subs child) s).1 < 0 → r = (-1, (W.num (.contains subs child) s).2)) ∧ ((W.num (.contains subs child) s).1 = 0 → r = (0, (W.num (.contains subs child) s).2)) ∧
                (0 < (W.num (.contains subs child) s).1 → Release W name parent child subs bind (W.num (.contains subs child) s).2 r))) ?_
        rcases e24 : lastDot (W.text name) (W.text name).length with _ | d
        · simp
        · dsimp only
          rcases e25 : W.sub name (d + 1) (W.text name).length ou with x | child
          · rcases e26 : W.sub name 0 d ou with y | parent <;> simp
          · rcases e27 : W.sub name 0 d ou with y | parent
            · simp [Cut, *]
            · simp only [Cut, reduceCtorEq, false_imp_iff, implies_true, true_and, Except.ok.injEq, forall_eq']
              rcases e28 : W.get (.item p parent) ⟨ex, lm, some p, fi, ou⟩ with ⟨_ | _ | subs, u⟩
              · simp [Finds, *]
              · simp [Finds, *]
              · simp only [Finds, reduceCtorEq, false_imp_iff, true_and, Got.found.injEq, forall_eq', release_iff]
                rcases e29 : W.num (.contains subs child) u with ⟨c, v⟩
                rcases Int.lt_trichotomy c 0 with h | h | h
                · have h2 : ¬0 < c := by omega
                  have h3 : c ≠ 0 := by omega
                  simp [h, h2, h3, *]
                · simp [h, *]
                · have h2 : ¬c < 0 := by omega
                  have h3 : c ≠ 0 := by omega
                  simp [h, h2, h3, rc_, *]
      · simp [z, *]

theorem loads_iff {md source full : O} {suppress : Int} {s : St O S} {m : Option O × St O S → Prop} : Loads W md source full suppress s m ↔ m (load_ W md source full suppress s) := by
  have plain : ∀ u : St O S, ((((W.call (.getModule full) u).1 = none ∧ (W.call (.getModule full) u).2.exc = none) ∨ (W.call (.getModule full) u).1 = some W.nothing →
        m (W.call (.findWith full (W.id (cs "_find_and_load_lazy_submodule")) W.nothing) (W.call (.getModule full) u).2)) ∧
      (((W.call (.getModule full) u).1 = none → (W.call (.getModule full) u).2.exc ≠ none) → (W.call (.getModule full) u).1 ≠ some W.nothing → m (W.call (.getModule full) u))) ↔
      m (if ((W.call (.getModule full) u).1 = none ∧ (W.call (.getModule full) u).2.exc = none) ∨ (W.call (.getModule full) u).1 = some W.nothing
        then W.call (.findWith full (W.id (cs "_find_and_load_lazy_submodule")) W.nothing) (W.call (.getModule full) u).2 else W.call (.getModule full) u) := by
    intro u
    rcases e30 : W.call (.getModule full) u with ⟨_ | o, v⟩
    · by_cases e : v.exc = none <;> simp [e]
    · by_cases e : o = W.nothing <;> simp [e]
  unfold Loads load_
  dsimp only
  simp only [plain]
  by_cases h1 : source = W.nothing
  · simp [h1]
  · by_cases h2 : suppress = 0
    · rcases h3 : W.isActive source s.out with _ | _
      · rcases h4 : W.num (.contains md (W.id (cs "__getattr__"))) s with ⟨n, u⟩
        by_cases h5 : n = 0 <;> simp [h1, h2, h3, h4, h5]
      · simp [h1, h2, h3]
    · simp [h1, h2]
theorem bind_iff {md attr subs mod : O} {u : St O S} {r : Option O × Int × St O S} :
    (Works (W.num (.setItem md attr mod) u) (fun s => r = (none, 1, s)) fun s => Works (W.num (.pop subs attr) s) (fun s => r = (none, 1, s)) fun s => r = (some mod, 1, s)) ↔
      r = ((bind_ W md attr subs mod u).1, 1, (bind_ W md attr subs mod u).2) := by
  unfold bind_
  simp only [works_iff]
  rcases W.num (.setItem md attr mod) u with ⟨a, v⟩
  by_cases h : a < 0
  · simp [h]
  · rcases hp : W.num (.pop subs attr) v with ⟨p, w⟩
    by_cases k : p < 0 <;> simp [h, k, hp]
theorem child_iff {md attr subs source full : O} {suppress : Int} {s : St O S} {r : Option O × Int × St O S} :
    (Loads W md source full suppress s fun m => (m.1 = none → Failed W matches_ md attr subs source full m.2 r) ∧ (m.1 = some W.nothing → r = (none, 1, m.2)) ∧ ∀ mod, m.1 = some mod → mod ≠ W.nothing → Bound W md attr subs mod m.2 r) ↔
      r = (let c := child_ W md attr subs source full suppress s; (c.1, 1, c.2)) := by
  rw [loads_iff]
  unfold child_
  rcases e37 : load_ W md source full suppress s with ⟨_ | mod, u⟩
  · simp only [forall_const, reduceCtorEq, false_imp_iff, implies_true, and_true]
    unfold Failed
    dsimp only
    rcases e38 : W.call (.lookup full) { u with exc := none } with ⟨_ | o, v⟩
    · simp
    · by_cases h : o = W.nothing <;> simp [h]
  · simp only [reduceCtorEq, false_imp_iff, true_and, Option.some.injEq, forall_eq']
    by_cases h : mod = W.nothing
    · subst h
      simp
    · have key := @init_iff O S _ W mod u
        (fun s => (IsExc W s → (Works (W.num (.setItem md attr mod) { s with exc := none }) (fun s => r = (none, 1, s)) fun s => Works (W.num (.pop subs attr) s) (fun s => r = (none, 1, s)) fun s => r = (some mod, 1, s))) ∧ (¬IsExc W s → r = (none, 1, s)))
        (fun s => r = (some mod, 1, s))
        (fun s => Works (W.num (.setItem md attr mod) s) (fun s => r = (none, 1, s)) fun s => Works (W.num (.pop subs attr) s) (fun s => r = (none, 1, s)) fun s => r = (some mod, 1, s))
      have key : Bound W md attr subs mod u r ↔ _ := key
      rw [key]
      simp only [bind_iff, exc_iff, Option.some.injEq, h, false_imp_iff, true_and, ne_eq, not_false_eq_true, forall_const, if_false, false_or]
      rcases init_ W mod u with ⟨n, v⟩
      by_cases h1 : n < 0
      · have h3 : n ≠ 0 := by omega
        rcases hx : isExc_ W v with _ | _ <;> simp [h1, h3]
      · by_cases h2 : n = 0 <;> simp [h1, h2]
theorem try_iff {module attr : O} {suppress : Int} {s : St O S} {r} : TrySays W matches_ module attr suppress s r ↔ r = tryLoad_ W module attr suppress s := by
  unfold TrySays tryLoad_
  dsimp only
  simp only [child_iff]
  rcases e39 : W.get (.item (W.dict module) (W.id (cs "__name__"))) s with ⟨_ | _ | modName, u⟩
  · simp [Finds]
  · simp [Finds]
  · rcases hs : W.isStr modName with _ | _
    · simp [Finds, hs]
    · rcases hp : u.pending with _ | p
      · simp [Finds, hs, hp]
      · rcases h1 : W.get (.item p modName) u with ⟨_ | _ | subs, v⟩
        · simp [Finds, hs, hp, h1]
        · simp [Finds, hs, hp, h1]
        · rcases h2 : W.get (.item subs attr) v with ⟨_ | _ | source, w⟩
          · simp [Finds, hs, hp, h1, h2]
          · simp [Finds, hs, hp, h1, h2]
          · rcases h3 : W.call (.join modName attr) w with ⟨_ | full, x⟩
            · simp [Finds, hs, hp, h1, h2, h3, Then]
            · simp [Finds, hs, hp, h1, h2, h3, Then]

theorem each_iff {existing : Option O} {absName res : O} {r} : ∀ {l : List O} {s : St O S}, Each (registerFrom_ W existing absName) res l s r ↔
    r = (if (each_ W existing absName l s).1 = true then some res else none, (each_ W existing absName l s).2)
  | [], s => by simp [Each, each_]
  | x :: l, s => by
    unfold Each each_
    rw [works_iff]
    rcases e40 : registerFrom_ W existing absName x s with ⟨c, u⟩
    by_cases h : c < 0
    · simp [h]
    · simp only [h, if_false]
      exact each_iff
theorem new_iff {frame builtins absName fromlist : O} {s : St O S} {r} : (Then (W.call (.newLazy frame builtins absName fromlist) s) (fun s => r = (none, s)) fun res s =>
      ((add_ W true absName s).1 < 0 → r = (none, (add_ W true absName s).2.2)) ∧
      (0 ≤ (add_ W true absName s).1 → ∀ existing, ((add_ W true absName s).2.1 = none → existing = none) → (∀ e, (add_ W true absName s).2.1 = some e → existing = e) →
        (∀ l, W.items fromlist = some l → l ≠ [] → Each (registerFrom_ W existing absName) res l (add_ W true absName s).2.2 r) ∧
        (W.items fromlist = none ∨ W.items fromlist = some [] → Works (register_ W absName res (add_ W true absName s).2.2) (fun s => r = (none, s)) fun s => r = (some res, s)))) ↔
      r = new_ W frame builtins absName fromlist s := by
  unfold Then new_
  rcases W.call (.newLazy frame builtins absName fromlist) s with ⟨_ | res, u⟩
  · simp
  · simp only [reduceCtorEq, false_imp_iff, true_and, Option.some.injEq, forall_eq']
    rcases add_ W true absName u with ⟨n, e, v⟩
    by_cases h : n < 0
    · have h2 : ¬0 ≤ n := by omega
      simp [h, h2]
    · have h2 : 0 ≤ n := by omega
      have he : ∀ P : Option O → Prop, (∀ existing, (e = none → existing = none) → (∀ x, e = some x → existing = x) → P existing) ↔ P (e.getD none) := by
        intro P; rcases e with _ | e <;> simp
      simp only [h, h2, false_imp_iff, true_and, forall_const, if_false, he, works_iff, each_iff]
      rcases W.items fromlist with _ | _ | ⟨x, l⟩
      · rcases register_ W absName res v with ⟨m, w⟩
        by_cases k : m < 0 <;> simp [k]
      · rcases register_ W absName res v with ⟨m, w⟩
        by_cases k : m < 0 <;> simp [k]
      · simp
theorem declare_iff {frame builtins absName fromlist : O} {s : St O S} {r} :
    Declare W (add_ W, register_ W, registerFrom_ W) frame builtins absName fromlist s r ↔ r = declare_ W frame builtins absName fromlist s := by
  unfold Declare declare_
  dsimp only
  rw [new_iff]
  rcases hl : W.items fromlist with _ | l
  · simp
  · simp only [reduceCtorEq, false_imp_iff, true_and, Option.some.injEq, forall_eq', Option.bind_some]
    cases hf : l.find? fun x => !W.isStr x with
    | none =>
      have a : ∀ x ∈ l, W.isStr x = true := fun x m => by have := List.find?_eq_none.1 hf x m; simpa using this
      refine ⟨fun k => k.1 a, fun k => ⟨fun _ => k, fun b x c e _ n => ?_⟩⟩
      have := a x (by rw [e]; exact List.mem_append_right _ List.mem_cons_self)
      rw [n] at this; cases this
    | some x =>
      obtain ⟨p, b, c, e, q⟩ := List.find?_eq_some_iff_append.1 hf
      have p : W.isStr x = false := by simpa using p
      have q : ∀ y ∈ b, W.isStr y = true := fun y m => by simpa using q y m
      refine ⟨fun k => k.2 b x c e q p, fun k => ⟨fun a => ?_, fun b' y c' e' q' p' => ?_⟩⟩
      · have := a x (by rw [e]; exact List.mem_append_right _ List.mem_cons_self)
        rw [p] at this; cases this
      · have : l.find? (fun x => !W.isStr x) = some y := List.find?_eq_some_iff_append.2 ⟨by simp [p'], b', c', e', fun z m => by simp [q' z m]⟩
        rw [hf] at this; cases this; exact k
theorem ask_iff {filter m frame name builtins globals absName l : O} {locals : Option O} {level : Int} {w : St O S} {r} :
    (Then (W.call (.vector filter [m, absName, l]) w) (fun s => r = (none, s)) fun decision s => let t := W.num (.isTrue decision) s
      (t.1 < 0 → r = (none, t.2)) ∧ (t.1 = 0 → r = W.call (.importLevel name globals locals l level) t.2) ∧ (0 < t.1 → Declare W (add_ W, register_ W, registerFrom_ W) frame builtins absName l t.2 r)) ↔
      r = ask_ W filter m frame name builtins globals absName locals l level w := by
  unfold Then ask_
  dsimp only
  simp only [sign_iff, declare_iff]
  rcases W.call (.vector filter [m, absName, l]) w with ⟨_ | d, x⟩
  · simp
  · rcases ht : W.num (.isTrue d) x with ⟨t, y⟩
    by_cases h : t < 0
    · simp [ht, h]
    · by_cases h2 : t = 0 <;> simp [ht, h, h2]
theorem filtered_iff {frame name builtins globals absName l : O} {locals : Option O} {level : Int} {v : St O S} {r} :
    ((v.filter = none → Declare W (add_ W, register_ W, registerFrom_ W) frame builtins absName l v r) ∧ ∀ filter, v.filter = some filter →
      Finds (W.get (.item globals (W.id (cs "__name__"))) v) (fun s => r = (none, s)) (fun s => r = ask_ W filter W.nothing frame name builtins globals absName locals l level s)
        fun m s => r = ask_ W filter m frame name builtins globals absName locals l level s) ↔ r = filtered_ W frame name builtins globals absName locals l level v := by
  unfold filtered_ Finds
  rcases v.filter with _ | filter
  · simp [declare_iff]
  · simp only [reduceCtorEq, false_imp_iff, true_and, Option.some.injEq, forall_eq']
    rcases W.get (.item globals (W.id (cs "__name__"))) v with ⟨_ | _ | m, w⟩ <;> simp
theorem lazy_iff {name builtins globals : O} {locals fromlist : Option O} {level : Int} {s : St O S} {r} :
    LazySays W (add_ W, register_ W, registerFrom_ W) name builtins globals locals fromlist level s r ↔ r = lazyImport_ W name builtins globals locals fromlist level s := by
  unfold LazySays
  simp only [ask_iff]
  simp only [filtered_iff]
  unfold lazyImport_
  rcases W.isStr name with _ | _
  · simp
  · by_cases h : level < 0
    · have h2 : ¬0 ≤ level := by omega
      simp [h, h2]
    · have h2 : 0 ≤ level := by omega
      simp only [reduceCtorEq, false_imp_iff, true_and, forall_const, h, h2, if_false]
      rcases W.call (.absName name globals level) s with ⟨_ | absName, u⟩
      · simp [Then]
      · simp only [Then, reduceCtorEq, false_imp_iff, true_and, Option.some.injEq, forall_eq']
        rcases W.frame u.out with _ | frame
        · simp
        · by_cases hg : W.globalsOf frame u.out = W.localsOf frame u.out
          · rcases fromlist with _ | f
            · simp [hg]
            · rcases hf : W.isStr f with _ | _
              · simp [hf, hg]
              · rcases hp : W.call (.pack f) u with ⟨_ | l, v⟩ <;> simp [hf, hp, hg]
          · simp [hg]
theorem set_iff {module modobj name : O} {s : St O S} {r : Option O × St O S} :
    (Works (W.num (.discardLazy name) s) (fun s => r = (none, s)) fun s => Works (clear_ W name 0 s) (fun s => r = (none, s)) fun s => r = (some W.nothing, s)) ↔ r = setAttributes_ W module modobj name s := by
  unfold setAttributes_
  simp only [works_iff]
  rcases e51 : W.num (.discardLazy name) s with ⟨n, u⟩
  by_cases h : n < 0
  · simp [h]
  · rcases e52 : clear_ W name 0 u with ⟨m, v⟩
    by_cases k : m < 0 <;> simp [h, k]
end

theorem law : Law fns where
  add _ _ _ _ := add_iff.2 rfl
  ensure _ _ _ _ := ensure_iff.2 rfl
  register _ _ _ _ := register_iff.2 rfl
  registerFrom _ _ _ _ _ := from_iff.2 rfl
  clear _ _ _ _ := clear_iff.2 rfl
  matches' _ _ := ⟨fun h => if_pos h, fun h => if_neg h⟩
  tryLoad _ _ _ _ _ := try_iff.2 rfl
  lazyImport _ _ _ _ _ _ _ _ := lazy_iff.2 rfl
  setAttributes _ m o _ _ := (set_iff (module := m) (modobj := o)).2 rfl

section
variable {F : Fns} (q : Law F) {O S : Type} [DecidableEq O] (W : World O S)
include q
theorem add_det (wants : Bool) (name : O) (s : St O S) : F.add W wants name s = add_ W wants name s := add_iff.1 (q.add W wants name s)
theorem ensure_det (pending parent : O) (s : St O S) : F.ensure W pending parent s = ensure_ W pending parent s := ensure_iff.1 (q.ensure W pending parent s)
theorem ensure_eq : F.ensure W = ensure_ W := funext fun _ => funext fun _ => funext fun _ => ensure_det q W _ _ _
theorem add_eq : F.add W = add_ W := funext fun _ => funext fun _ => funext fun _ => add_det q W _ _ _
theorem register_det (name source : O) (s : St O S) : F.register W name source s = register_ W name source s := by
  have h := q.register W name source s
  rw [ensure_eq q W] at h
  exact register_iff.1 h
theorem register_eq : F.register W = register_ W := funext fun _ => funext fun _ => funext fun _ => register_det q W _ _ _
theorem registerFrom_det (existing : Option O) (absName frm : O) (s : St O S) : F.registerFrom W existing absName frm s = registerFrom_ W existing absName frm s := by
  have h := q.registerFrom W existing absName frm s
  rw [add_eq q W, register_eq q W] at h
  exact from_iff.1 h
theorem registerFrom_eq : F.registerFrom W = registerFrom_ W := funext fun _ => funext fun _ => funext fun _ => funext fun _ => registerFrom_det q W _ _ _ _
theorem clear_det (name : O) (bind : Int) (s : St O S) : F.clear W name bind s = clear_ W name bind s := clear_iff.1 (q.clear W name bind s)
theorem matches_det (value expected : O) : F.matches' value expected = matches_ value expected := by
  unfold matches_
  by_cases h : value = expected
  · rw [if_pos h]; exact (q.matches' value expected).1 h
  · rw [if_neg h]; exact (q.matches' value expected).2 h
theorem tryLoad_det (module attr : O) (suppress : Int) (s : St O S) : F.tryLoad W module attr suppress s = tryLoad_ W module attr suppress s := by
  have h := q.tryLoad W module attr suppress s
  rw [show (F.matches' : O → O → Int) = matches_ from funext fun _ => funext fun _ => matches_det q _ _] at h
  exact try_iff.1 h
theorem lazyImport_det (name builtins globals : O) (locals fromlist : Option O) (level : Int) (s : St O S) :
    F.lazyImport W name builtins globals locals fromlist level s = lazyImport_ W name builtins globals locals fromlist level s := by
  have h := q.lazyImport W name builtins globals locals fromlist level s
  rw [add_eq q W, register_eq q W, registerFrom_eq q W] at h
  exact lazy_iff.1 h
theorem setAttributes_det (module modobj name : O) (s : St O S) : F.setAttributes W module modobj name s = setAttributes_ W module modobj name s := by
  have h := q.setAttributes W module modobj name s
  rw [show F.clear W = clear_ W from funext fun _ => funext fun _ => funext fun _ => clear_det q W _ _ _] at h
  exact set_iff.1 h
end
end PyLean.CoreLibs.Ilz
