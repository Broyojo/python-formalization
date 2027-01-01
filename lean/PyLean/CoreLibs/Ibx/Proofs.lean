import PyLean.CoreLibs.Ibx.Laws

/-! The functions of Ibx do what the laws say, and a function that obeys the laws gives the same answers. -/

namespace PyLean.CoreLibs.Ibx
open PyLean.CoreLibs.Flp (T cs)

theorem lastPart_none : ∀ {t : List Nat}, lastPart t = none ↔ 46 ∉ t
  | [] => by simp [lastPart]
  | c :: l => by
    have ih := @lastPart_none l
    unfold lastPart
    cases h : lastPart l with
    | some x => rw [h] at ih; simp at ih; simp [ih]
    | none =>
      rw [h] at ih; simp at ih
      by_cases e : c = 46
      · simp [e]
      · have e' : ¬46 = c := fun q => e q.symm
        simp [e, e', ih]
theorem lastPart_split : ∀ (front last : List Nat), 46 ∉ last → lastPart (front ++ 46 :: last) = some last
  | [], last, h => by rw [List.nil_append]; unfold lastPart; rw [lastPart_none.2 h]; rfl
  | c :: front, last, h => by rw [List.cons_append]; unfold lastPart; rw [lastPart_split front last h]
theorem lastPart_some {t x : List Nat} : lastPart t = some x → ∃ front, t = front ++ 46 :: x ∧ 46 ∉ x := by
  induction t with
  | nil => intro h; cases h
  | cons c l ih =>
    intro h
    unfold lastPart at h
    cases k : lastPart l with
    | some y =>
      rw [k] at h; cases h
      obtain ⟨f, e, n⟩ := ih k
      exact ⟨c :: f, by rw [e]; rfl, n⟩
    | none =>
      rw [k] at h
      dsimp only at h
      by_cases e : c = 46
      · rw [if_pos e] at h; cases h
        exact ⟨[], by rw [e]; rfl, lastPart_none.1 k⟩
      · rw [if_neg e] at h; cases h

section
variable {O S : Type} {W : World O S}
theorem works_iff {c : Int × St O S} {bad next : St O S → Prop} : Works c bad next ↔ if c.1 < 0 then bad c.2 else next c.2 := by
  unfold Works
  by_cases h : c.1 < 0
  · have : ¬0 ≤ c.1 := by omega
    simp [h, this]
  · have : 0 ≤ c.1 := by omega
    simp [h, this]
theorem resolve_iff {name : Nat} {s : St O S} {r} : ResolveSays W name s r ↔ r = resolve_ W name s := by
  unfold ResolveSays resolve_
  rcases s.context with _ | p
  · simp
  · simp only [reduceCtorEq, false_imp_iff, true_and, Option.some.injEq, forall_eq']
    cases h : lastPart (W.text p s.out) with
    | none =>
      have n := lastPart_none.1 h
      refine ⟨fun k => k.1 n, fun k => ⟨fun _ => k, fun f l e _ => absurd ?_ n⟩⟩
      rw [e]; exact List.mem_append_right _ List.mem_cons_self
    | some x =>
      obtain ⟨f, e, n⟩ := lastPart_some h
      have y : 46 ∈ W.text p s.out := by rw [e]; exact List.mem_append_right _ List.mem_cons_self
      dsimp only
      refine ⟨fun k => ?_, fun k => ⟨fun q => absurd y q, fun f' l' e' n' => ?_⟩⟩
      · have := k.2 f x e n
        by_cases c : W.text name s.out = x
        · rw [if_pos c]; exact this.1 c
        · rw [if_neg c]; exact this.2 c
      · have z := lastPart_split f' l' n'
        rw [← e', h] at z; cases z
        refine ⟨fun c => ?_, fun c => ?_⟩
        · rw [k, if_pos c]
        · rw [k, if_neg c]
theorem exec_iff {mod : O} {s : St O S} {r} : ExecSays W mod s r ↔ r = exec_ W mod s := by
  unfold ExecSays exec_
  rcases W.isModule mod s.out with _ | _ <;> rcases W.hasState mod s.out with _ | _ <;> simp
theorem fresh_iff {info : Info O} {s : St O S} {r} {f : St O S → Option O × St O S} : (Fresh W info s r fun s => r = f s) ↔
    r = match W.find info s with
      | ((some mod, _), s) => (some mod, s)
      | ((none, cached), s) => if s.exc.isSome = true then (none, s) else f (if cached = true then W.eff (.cacheDelete info.path info.name) s else s) := by
  unfold Fresh
  rcases W.find info s with ⟨⟨_ | m, c⟩, u⟩
  · rcases he : u.exc with _ | x
    · rcases c with _ | _ <;> simp [he]
    · simp [he]
  · simp
theorem run_iff {info : Info O} {name spec : O} {s : St O S} {r : Option O × St O S} :
    ((W.lookup info s.out = none → r = (none, W.eff (.notFound name) s)) ∧ (W.lookup info s.out = some none → r = W.call (.addModule info.name) s) ∧
      ∀ f, W.lookup info s.out = some (some f) → r = W.call (.runExtension f info spec (W.modules s.out)) s) ↔
    r = match W.lookup info s.out with
      | none => (none, W.eff (.notFound name) s)
      | some none => W.call (.addModule info.name) s
      | some (some p0) => W.call (.runExtension p0 info spec (W.modules s.out)) s := by
  rcases W.lookup info s.out with _ | _ | f <;> simp
theorem create_iff {name spec : O} {initfunc : Option Nat} {s : St O S} {r} : CreateSays W name spec initfunc s r ↔ r = create_ W name spec initfunc s := by
  unfold CreateSays Then create_
  rcases W.infoBuiltin name s with ⟨_ | info, u⟩
  · simp
  · simp only [reduceCtorEq, false_imp_iff, true_and, Option.some.injEq, forall_eq', run_iff, fresh_iff]
    rcases initfunc with _ | f
    · simp only [reduceCtorEq, false_imp_iff, true_and, forall_const, implies_true]
      exact Iff.rfl
    · simp only [reduceCtorEq, false_imp_iff, and_true, Option.some.injEq, forall_eq']
      rcases W.addr (.utf8 info.name) u with ⟨_ | p, v⟩
      · simp
      · simp only [reduceCtorEq, false_imp_iff, true_and, Option.some.injEq, forall_eq']
        exact Iff.rfl
theorem hooked_iff {info : Info O} {spec : O} {fp : Option Nat} {s : St O S} {r} : Hooked W info spec fp s r ↔
    r = (let r : Option O × St O S := match W.hooks info fp s with
        | ((_, some ex0), s) => W.call (.runModexport ex0 info spec) s
        | ((none, none), s) => (none, s)
        | ((some p0, none), s) => W.call (.runExtension p0 info spec (W.modules s.out)) s
      (r.1, match fp with | some fp => W.eff (.close fp) r.2 | none => r.2)) := by
  unfold Hooked
  rcases W.hooks info fp s with ⟨⟨_ | p, _ | x⟩, u⟩ <;> rcases fp with _ | f <;> simp
theorem dynamic_iff {spec : O} {file : Option O} {s : St O S} {r} : DynamicSays W spec file s r ↔ r = createDynamic_ W spec file s := by
  unfold DynamicSays createDynamic_
  unfold Then
  rcases W.infoSpec spec s with ⟨_ | info, u⟩
  · simp
  · simp only [reduceCtorEq, false_imp_iff, true_and, Option.some.injEq, forall_eq', works_iff, hooked_iff]
    unfold Fresh
    rcases W.find info u with ⟨⟨_ | m, c⟩, v⟩
    · rcases he : v.exc with _ | x
      · simp only [reduceCtorEq, false_imp_iff, implies_true, true_and, forall_const, ne_eq, not_true_eq_false, he, Option.isSome_none, Bool.false_eq_true, if_false]
        rcases c with _ | _
        · simp only [Bool.false_eq_true, false_imp_iff, true_and, forall_const, if_false]
          rcases W.num (.audit [info.name, info.filename, W.nothing, W.nothing, W.nothing]) v with ⟨a, w⟩
          by_cases h : a < 0
          · simp [h]
          · rcases file with _ | fo
            · simp [h] <;> exact Iff.rfl
            · rcases W.addr (.fopen info.filename (cs "r")) w with ⟨_ | f, z⟩ <;> simp [h] <;> exact Iff.rfl
        · simp only [reduceCtorEq, false_imp_iff, and_true, forall_const, if_true]
          rcases W.num (.audit [info.name, info.filename, W.nothing, W.nothing, W.nothing]) (W.eff (.cacheDelete info.path info.name) v) with ⟨a, w⟩
          by_cases h : a < 0
          · simp [h]
          · rcases file with _ | fo
            · simp [h] <;> exact Iff.rfl
            · rcases W.addr (.fopen info.filename (cs "r")) w with ⟨_ | f, z⟩ <;> simp [h] <;> exact Iff.rfl
      · simp [he]
    · simp
end

theorem law : Law fns where
  isolated W s := by
    show isolated_ W s = true ↔ _
    unfold isolated_
    rcases W.isMain s with _ | _ <;> rcases W.mainObmalloc s with _ | _ <;> simp
  resolve _ _ _ := resolve_iff.2 rfl
  swap _ _ := rfl
  exec _ _ _ := exec_iff.2 rfl
  multi W s := by
    show multi_ W s = true ↔ _
    unfold multi_
    rcases Int.lt_trichotomy (W.override s) 0 with h | h | h
    · have h2 : ¬0 < W.override s := by omega
      have h3 : W.override s ≠ 0 := by omega
      simp [h, h2, h3]
    · simp [h]
    · have h2 : ¬W.override s < 0 := by omega
      simp [h, h2]
  allowed W name s := by
    show (multi_ W s.out = false → allowed_ W name s = _) ∧ (multi_ W s.out = true → allowed_ W name s = _)
    unfold allowed_
    rcases multi_ W s.out with _ | _ <;> simp
  create _ _ _ _ _ := create_iff.2 rfl
  fromInitfunc W spec s := by
    refine ⟨rfl, fun f => ?_⟩
    dsimp only [fns, fromInitfunc_]
    unfold Then
    rcases W.call (.getName spec true) s with ⟨_ | name, u⟩
    · simp
    · rcases hn : W.isStr name with _ | _ <;> simp [hn]
  createBuiltin W spec s := by
    dsimp only [fns, createBuiltin_]
    unfold Then
    rcases W.call (.getName spec false) s with ⟨_ | name, u⟩
    · simp
    · rcases hn : W.isStr name with _ | _
      · simp [hn]
      · rcases he : W.isEmpty name with _ | _ <;> simp [hn, he]
  createDynamic _ _ _ _ := dynamic_iff.2 rfl
  execDynamic _ _ _ _ := rfl
  execBuiltin _ _ _ _ := rfl
  moduleExec W module s := by
    dsimp only [fns]
    simp only [works_iff]
    unfold moduleExec_
    dsimp only
    rw [show ((3666 : Int) + 13 * 2 ^ 16 + 10 * 2 ^ 24) = 168627794 from by decide]
    split
    · rfl
    · split <;> rfl
  init _ _ := rfl

section
variable {F : Fns} (q : Law F) {O S : Type} (W : World O S)
include q
theorem isolated_det (s : S) : F.isolated W s = isolated_ W s := Bool.eq_iff_iff.2 ((q.isolated W s).trans (law.isolated W s).symm)
theorem resolve_det (name : Nat) (s : St O S) : F.resolve W name s = resolve_ W name s := resolve_iff.1 (q.resolve W name s)
theorem swap_det (new : Option Nat) (s : St O S) : F.swap new s = swap_ new s := q.swap new s
theorem exec_det (mod : O) (s : St O S) : F.exec W mod s = exec_ W mod s := exec_iff.1 (q.exec W mod s)
theorem multi_det (s : S) : F.multi W s = multi_ W s := Bool.eq_iff_iff.2 ((q.multi W s).trans (law.multi W s).symm)
theorem allowed_det (name : Nat) (s : St O S) : F.allowed W name s = allowed_ W name s := by
  have h := q.allowed W name s
  rw [multi_det q W] at h
  unfold allowed_
  rcases hm : multi_ W s.out with _ | _
  · rw [if_neg (by decide)]; exact h.1 hm
  · rw [if_pos rfl]; exact h.2 hm
theorem create_det (name spec : O) (initfunc : Option Nat) (s : St O S) : F.create W name spec initfunc s = create_ W name spec initfunc s := create_iff.1 (q.create W name spec initfunc s)
theorem fromInitfunc_det (spec : O) (initfunc : Option Nat) (s : St O S) : F.fromInitfunc W spec initfunc s = fromInitfunc_ W spec initfunc s := by
  have h := q.fromInitfunc W spec s
  rcases initfunc with _ | f
  · exact h.1
  · have h := h.2 f
    unfold fromInitfunc_
    unfold Then at h
    dsimp only at h ⊢
    rcases hc : W.call (.getName spec true) s with ⟨_ | name, u⟩
    · rw [hc] at h; exact h.1 rfl
    · rw [hc] at h
      have h := h.2 name rfl
      rcases hn : W.isStr name with _ | _
      · dsimp only; rw [if_pos hn]; exact h.1 hn
      · dsimp only; rw [if_neg (by rw [hn]; decide), h.2 hn, create_det q W]
theorem createBuiltin_det (spec : O) (s : St O S) : F.createBuiltin W spec s = createBuiltin_ W spec s := by
  have h := q.createBuiltin W spec s
  unfold createBuiltin_
  unfold Then at h
  dsimp only at h ⊢
  rcases hc : W.call (.getName spec false) s with ⟨_ | name, u⟩
  · rw [hc] at h; exact h.1 rfl
  · rw [hc] at h
    have h := h.2 name rfl
    rcases hn : W.isStr name with _ | _
    · dsimp only; rw [if_pos hn]; exact h.1 hn
    · dsimp only; rw [if_neg (by rw [hn]; decide)]
      rcases he : W.isEmpty name with _ | _
      · rw [if_neg (by decide), (h.2 hn).2 he, create_det q W]
      · rw [if_pos rfl]; exact (h.2 hn).1 he
theorem createDynamic_det (spec : O) (file : Option O) (s : St O S) : F.createDynamic W spec file s = createDynamic_ W spec file s := dynamic_iff.1 (q.createDynamic W spec file s)
theorem execDynamic_det (module mod : O) (s : St O S) : F.execDynamic W module mod s = execDynamic_ W module mod s := (q.execDynamic W module mod s).trans (exec_det q W mod s)
theorem execBuiltin_det (module mod : O) (s : St O S) : F.execBuiltin W module mod s = execBuiltin_ W module mod s := (q.execBuiltin W module mod s).trans (exec_det q W mod s)
theorem moduleExec_det (module : O) (s : St O S) : F.moduleExec W module s = moduleExec_ W module s := by
  have h := q.moduleExec W module s
  have k := law.moduleExec W module s
  dsimp only [fns] at h k
  simp only [works_iff] at h k
  generalize W.num (.add module (cs "check_hash_based_pycs") (W.call (.fromWide (W.hashMode s.out)) s).1) (W.call (.fromWide (W.hashMode s.out)) s).2 = a at h k
  by_cases c : a.1 < 0
  · rw [if_pos c] at h k; rw [h, k]
  · rw [if_neg c] at h k
    generalize W.num (.addInt module (cs "pyc_magic_number_token") 168627794) a.2 = b at h k
    by_cases d : b.1 < 0
    · rw [if_pos d] at h k; rw [h, k]
    · rw [if_neg d] at h k; rw [h, k]
theorem init_det (s : St O S) : F.init W s = init_ W s := q.init W s
end
end PyLean.CoreLibs.Ibx
