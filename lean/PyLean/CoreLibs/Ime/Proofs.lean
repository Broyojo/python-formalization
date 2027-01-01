import PyLean.CoreLibs.Ime.Laws

/-! The laws hold for the functions as they are written, and leave one answer for each. -/

namespace PyLean.CoreLibs.Ime
open PyLean.CoreLibs.Flp (T cs)
open PyLean.CoreLibs.Imf (Status)

section
variable {O I S R : Type} (W : World O I S)
theorem then_of {bad : R} {c : Option O × St O S} {r : R × St O S} {next : O → St O S → Prop}
    (h1 : ∀ s, c = (none, s) → r = (bad, s)) (h2 : ∀ o s, c = (some o, s) → next o s) : Then bad c r next := by
  rcases c with ⟨_ | o, s⟩
  · exact ⟨fun _ => h1 s rfl, fun _ h => by cases h⟩
  · exact ⟨fun h => (by cases h), fun x h => by cases h; exact h2 o s rfl⟩
theorem then_one {bad : R} {c : Option O × St O S} {r q : R × St O S} {n m : O → St O S → Prop}
    (h : Then bad c r n) (k : Then bad c q m) (e : ∀ o s, c = (some o, s) → n o s → m o s → r = q) : r = q := by
  rcases c with ⟨_ | o, s⟩
  · rw [h.1 rfl, k.1 rfl]
  · exact e o s rfl (h.2 o rfl) (k.2 o rfl)
theorem goes_of {c : Option O × St O S} {r : Res O S} {next : O → St O S → Prop}
    (h1 : ∀ s, c = (none, s) → r = .val none s) (h2 : ∀ o s, c = (some o, s) → next o s) : Goes c r next := by
  rcases c with ⟨_ | o, s⟩
  · exact ⟨fun _ => h1 s rfl, fun _ h => by cases h⟩
  · exact ⟨fun h => (by cases h), fun x h => by cases h; exact h2 o s rfl⟩
theorem goes_one {c : Option O × St O S} {r q : Res O S} {n m : O → St O S → Prop}
    (h : Goes c r n) (k : Goes c q m) (e : ∀ o s, c = (some o, s) → n o s → m o s → r = q) : r = q := by
  rcases c with ⟨_ | o, s⟩
  · rw [h.1 rfl, k.1 rfl]
  · exact e o s rfl (h.2 o rfl) (k.2 o rfl)
theorem source_is (c : O) (s : St O S) : Source W c s (source_ W c s) := by
  unfold source_ Source
  rcases h : W.call (.getAttr W.importlib (b8 "_bootstrap_external")) s with ⟨_ | x, t⟩
  · exact ⟨fun _ => rfl, fun _ h => by cases h⟩
  · refine ⟨fun h => (by cases h), fun y h => ?_⟩
    cases h
    rcases k : W.call (.methodOne x (cs "_get_sourcefile") c) t with ⟨_ | g, u⟩ <;> simp only [k]
    · exact ⟨fun _ => rfl, fun h => absurd rfl h⟩
    · exact ⟨fun h => (by cases h), fun _ => rfl⟩
theorem source_one {c : O} {s : St O S} {r q : Option O × St O S} (h : Source W c s r) (k : Source W c s q) : r = q := by
  cases e : (W.call (.getAttr W.importlib (b8 "_bootstrap_external")) s).1 with
  | none => rw [h.1 e, k.1 e]
  | some x =>
    have h := h.2 x e
    have k := k.2 x e
    by_cases g : (W.call (.methodOne x (cs "_get_sourcefile") c) (W.call (.getAttr W.importlib (b8 "_bootstrap_external")) s).2).1 = none
    · rw [h.1 g, k.1 g]
    · rw [h.2 g, k.2 g]
theorem named_is (d o : O) (s : St O S) : Named W d o s (let n := W.num (.setItemString d (b8 "__origname__") o) s; if n.1 ≠ 0 then (-1, n.2) else (1, n.2)) :=
  ⟨fun h => if_pos h, fun h => if_neg fun n => n h⟩
theorem named_one {d o : O} {s : St O S} {r q : Int × St O S} (h : Named W d o s r) (k : Named W d o s q) : r = q := by
  by_cases e : (W.num (.setItemString d (b8 "__origname__") o) s).1 = 0
  · exact (h.2 e).trans (k.2 e).symm
  · exact (h.1 e).trans (k.1 e).symm
end

section
variable {O : Type} {C : Codes O} {old new : O}
theorem reached_text {names : O → O} {c x : O} (h : Reached C old names c x) : C.text (names x) = C.text old := by
  induction h with
  | here h => exact h
  | inner _ _ _ _ ih => exact ih
theorem reached_trans {names : O → O} {c x y : O} (h : Reached C old names c x) (k : Reached C old names x y) : Reached C old names c y := by
  induction h with
  | here _ => exact k
  | inner a b c _ ih => exact .inner a b c (ih k)
theorem reached_depth {names : O → O} {c x : O} (h : Reached C old names c x) : C.depth x ≤ C.depth c := by
  induction h with
  | here _ => exact Nat.le_refl _
  | inner _ b c _ ih => exact Nat.le_trans ih (Nat.le_of_lt (C.deeper _ _ b c))
/-- Names that are the same for less deep code objects reach the same. -/
theorem reached_same {names other : O → O} {n : Nat} (e : ∀ y, C.depth y < n → other y = names y) {c x : O} (h : Reached C old names c x) (d : C.depth c < n) : Reached C old other c x := by
  induction h with
  | here h => exact .here (by rw [e _ d]; exact h)
  | inner a b c _ ih => exact .inner (by rw [e _ d]; exact a) b c (ih (Nat.lt_trans (C.deeper _ _ b c) d))
/-- What g, which is names with the name new for what is in V, reaches -/
theorem reached_back {names g : O → O} {k : O} (h1 : ∀ y, Reached C old names k y → g y = new) (h2 : ∀ y, ¬Reached C old names k y → g y = names y) {c x : O} (h : Reached C old g c x) : Reached C old names c x := by
  have e : ∀ y, C.text (g y) = C.text old → C.text (names y) = C.text old := fun y t => by
    by_cases v : Reached C old names k y
    · exact reached_text v
    · rw [← h2 y v]; exact t
  induction h with
  | here t => exact .here (e _ t)
  | inner t b c _ ih => exact .inner (e _ t) b c ih
theorem reached_on {names g : O → O} {k : O} (h2 : ∀ y, ¬Reached C old names k y → g y = names y) {c x : O} (h : Reached C old names c x) : Reached C old g c x ∨ Reached C old names k x := by
  induction h with
  | @here c t =>
    by_cases v : Reached C old names k c
    · exact .inr v
    · exact .inl (.here (by rw [h2 _ v]; exact t))
  | @inner c d x t b i r ih =>
    by_cases v : Reached C old names k c
    · exact .inr (reached_trans v (.inner t b i r))
    · exact ih.imp (fun q => .inner (by rw [h2 _ v]; exact t) b i q) id
def Tells (_ : Codes O) (_ new : O) (names : O → O) (P : O → Prop) (after : O → O) : Prop := ∀ x, (P x → after x = new) ∧ (¬P x → after x = names x)
variable [DecidableEq O]
theorem items_is {n : Nat} (ih : ∀ c names, C.depth c < n → Tells C old new names.of (Reached C old names.of c) (updateFrom_ C old new n c names).of) :
    ∀ (l : List O) (names : Names O), (∀ k ∈ l, C.isCode k = true → C.depth k < n) →
      Tells C old new names.of (fun x => ∃ k ∈ l, C.isCode k = true ∧ Reached C old names.of k x) (l.foldl (fun names tmp => if C.isCode tmp = true then updateFrom_ C old new n tmp names else names) names).of
  | [], names, _ => fun x => ⟨fun ⟨_, h, _⟩ => absurd h List.not_mem_nil, fun _ => rfl⟩
  | k :: l, names, d => by
    have rest := fun names => items_is ih l names fun k m => d k (List.mem_cons_of_mem _ m)
    rw [List.foldl_cons]
    by_cases i : C.isCode k = true
    · rw [if_pos i]
      have g := ih k names (d k List.mem_cons_self i)
      intro x
      have t := rest (updateFrom_ C old new n k names) x
      by_cases q : ∃ k' ∈ l, C.isCode k' = true ∧ Reached C old (updateFrom_ C old new n k names).of k' x
      · refine ⟨fun _ => t.1 q, fun no => absurd ?_ no⟩
        obtain ⟨k', m, i', r⟩ := q
        exact ⟨k', List.mem_cons_of_mem _ m, i', reached_back (fun y => (g y).1) (fun y => (g y).2) r⟩
      · by_cases v : Reached C old names.of k x
        · exact ⟨fun _ => (t.2 q).trans ((g x).1 v), fun no => absurd ⟨k, List.mem_cons_self, i, v⟩ no⟩
        · refine ⟨fun ⟨k', m, i', r⟩ => ?_, fun _ => (t.2 q).trans ((g x).2 v)⟩
          rcases List.mem_cons.1 m with e | m
          · subst e; exact absurd r v
          · exact ((reached_on (fun y => (g y).2) r).elim (fun r => absurd ⟨k', m, i', r⟩ q) fun r => absurd r v)
    · rw [if_neg i]
      intro x
      refine ⟨fun ⟨k', m, i', r⟩ => ?_, fun no => (rest names x).2 fun ⟨k', m, h⟩ => no ⟨k', List.mem_cons_of_mem _ m, h⟩⟩
      rcases List.mem_cons.1 m with e | m
      · subst e; exact absurd i' i
      · exact (rest names x).1 ⟨k', m, i', r⟩
theorem updateFrom_is : ∀ (n : Nat) (c : O) (names : Names O), C.depth c < n → Tells C old new names.of (Reached C old names.of c) (updateFrom_ C old new n c names).of
  | n + 1, c, names, d => by
    unfold updateFrom_
    by_cases t : C.text (names.of c) = C.text old
    · rw [if_neg (fun h => h t)]
      have same : ∀ y, C.depth y < C.depth c → (if y = c then new else names.of y) = names.of y := fun y h => if_neg fun e => by subst e; exact Nat.lt_irrefl _ h
      have g := items_is (C := C) (old := old) (new := new) (updateFrom_is n) (C.consts c) ⟨fun x => if x = c then new else names.of x⟩ fun k m i => Nat.lt_of_lt_of_le (C.deeper _ _ m i) (Nat.le_of_lt_succ d)
      intro x
      by_cases q : ∃ k ∈ C.consts c, C.isCode k = true ∧ Reached C old (fun x => if x = c then new else names.of x) k x
      · refine ⟨fun _ => (g x).1 q, fun no => absurd ?_ no⟩
        obtain ⟨k, m, i, r⟩ := q
        exact .inner t m i (reached_same (fun y h => (same y h).symm) r (C.deeper _ _ m i))
      · by_cases e : x = c
        · subst e
          exact ⟨fun _ => ((g x).2 q).trans (if_pos rfl), fun no => absurd (.here t) no⟩
        · refine ⟨fun r => ?_, fun _ => ((g x).2 q).trans (if_neg e)⟩
          cases r with
          | here => exact absurd rfl e
          | inner _ m i r => exact absurd ⟨_, m, i, reached_same same r (C.deeper _ _ m i)⟩ q
    · rw [if_pos t]
      refine fun x => ⟨fun r => ?_, fun _ => rfl⟩
      cases r with
      | here h => exact absurd h t
      | inner h => exact absurd h t
end

theorem law : Law fns where
  magicNumber := by decide +kernel
  magicTag := by decide +kernel
  moduleDict W name s := by
    dsimp only [fns, moduleDict_]
    refine then_of (fun u hu => by simp only [hu]) (fun m t hm => ?_)
    simp only [hm]
    rcases hc : W.num (.contains (W.dict m) (cs "__builtins__")) t with ⟨r, u⟩
    simp only [hc]
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · have h : r < 0 := h
      simp only [show r ≠ 0 by omega, h, if_true, if_false]
    · have h : 0 < r := h
      simp only [show r ≠ 0 by omega, show ¬r < 0 by omega, if_false]
    · have h : r = 0 := h
      subst h
      simp only [if_true]
      exact ⟨fun h => if_pos h, fun h => if_neg (Int.not_lt.2 h)⟩
  exec W name dict code s := by
    dsimp only [fns, exec_]
    rcases hc : W.call (.eval code dict dict) s with ⟨_ | v, t⟩ <;> simp only [hc]
    · exact ⟨fun _ => trivial, fun h => absurd rfl h⟩
    · refine ⟨fun h => (by cases h), fun _ => ?_⟩
      rcases hd : W.call (.lookup name) t with ⟨_ | m, u⟩ <;> simp only [hd]
      · refine ⟨fun _ h => if_pos (Option.isNone_iff_eq_none.2 h), fun h => if_neg fun n => ?_⟩
        rcases h with h | h
        · exact h rfl
        · exact h (Option.isNone_iff_eq_none.1 n)
      · exact ⟨fun h => (by cases h), fun _ => trivial⟩
  execObject W name co pathname cpathname s := by
    dsimp only [fns, execObject_]
    refine then_of (fun u hu => by simp only [hu]) (fun d t hd => ?_)
    intro path args p1 p2 a1 a2
    have rest : ∀ args, Then none (W.call (.getAttr W.importlib (b8 "_bootstrap_external")) t) (match W.call (.getAttr W.importlib (b8 "_bootstrap_external")) t with
        | (none, s) => (none, s)
        | (some external, s) => match W.call (.methodObjs external (cs "_fix_up_module") args) s with
          | (none, s) => (none, s)
          | (some _, s) => exec_ W name d co s) fun external s =>
        Then none (W.call (.methodObjs external (cs "_fix_up_module") args) s) (match W.call (.getAttr W.importlib (b8 "_bootstrap_external")) t with
        | (none, s) => (none, s)
        | (some external, s) => match W.call (.methodObjs external (cs "_fix_up_module") args) s with
          | (none, s) => (none, s)
          | (some _, s) => exec_ W name d co s) fun _ s => (match W.call (.getAttr W.importlib (b8 "_bootstrap_external")) t with
        | (none, s) => (none, s)
        | (some external, s) => match W.call (.methodObjs external (cs "_fix_up_module") args) s with
          | (none, s) => (none, s)
          | (some _, s) => exec_ W name d co s) = exec_ W name d co s := fun args => by
      refine then_of (fun u hu => by simp only [hu]) (fun x u hx => ?_)
      simp only [hx]
      exact then_of (fun u hu => by simp only [hu]) (fun o u ho => by simp only [ho])
    simp only [hd]
    cases pathname with
    | none => cases p1 rfl; cases cpathname with
      | none => cases a1 rfl; exact rest _
      | some c => cases a2 c rfl; exact rest _
    | some p => cases p2 p rfl; cases cpathname with
      | none => cases a1 rfl; exact rest _
      | some c => cases a2 c rfl; exact rest _
  execPaths W name co pathname cpathname s := by
    dsimp only [fns, execPaths_]
    refine goes_of (fun u hu => by simp only [hu]) (fun n t hn => ?_)
    simp only [hn]
    cases cpathname with
    | none =>
      refine ⟨fun _ => ⟨fun h => by subst h; rfl, fun p h => ?_⟩, fun _ h => by cases h⟩
      subst h
      exact goes_of (fun u hu => by simp only [path_, hu]) (fun o u hu => by simp only [path_, hu])
    | some c =>
      refine ⟨fun h => (by cases h), fun c' h => ?_⟩
      cases h
      refine goes_of (fun u hu => by simp only [path_, hu]) (fun o u hu => ?_)
      simp only [path_, hu]
      refine ⟨fun p h => ?_, fun h => ?_⟩
      · subst h
        exact goes_of (fun u hu => by simp only [hu]) (fun o u hu => by simp only [hu])
      · subst h
        refine ⟨fun i => by simp only [i, if_true], fun i p v h => ?_⟩
        have e := source_one W h (source_is W o u)
        simp only [i, Bool.true_eq_false, if_false, ← e]
  execModule _ _ _ _ := rfl
  execEx _ _ _ _ _ := rfl
  frozen W name s := by
    dsimp only [fns, frozen_]
    rcases hf : W.find name s with ⟨status, info, t⟩
    simp only [hf]
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · rcases h with h | h | h <;> subst h <;> rfl
    · rcases h with h | h <;> subst h <;> rfl
    · subst h
      simp only [reduceCtorEq, false_or, if_false, ne_eq, not_true_eq_false]
      refine then_of (fun u hu => by simp only [hu]) (fun co t hco => ?_)
      simp only [hco]
      have rest : ∀ (q : Bool × St _ _) (v : St _ _), q = (true, v) → Then (-1) (moduleDict_ W name v) (if q.1 = false then ((-1 : Int), q.2) else match moduleDict_ W name q.2 with
          | (none, s) => (-1, s)
          | (some d, s) => match exec_ W name d co s with
            | (none, s) => (-1, s)
            | (some _, s) => origname_ W d info.origname s) fun d s => Then (-1) (exec_ W name d co s) (if q.1 = false then ((-1 : Int), q.2) else match moduleDict_ W name q.2 with
          | (none, s) => (-1, s)
          | (some d, s) => match exec_ W name d co s with
            | (none, s) => (-1, s)
            | (some _, s) => origname_ W d info.origname s) fun _ s =>
          (info.origname = none → Named W d W.nothing s (if q.1 = false then ((-1 : Int), q.2) else match moduleDict_ W name q.2 with
          | (none, s) => (-1, s)
          | (some d, s) => match exec_ W name d co s with
            | (none, s) => (-1, s)
            | (some _, s) => origname_ W d info.origname s)) ∧
          ∀ t, info.origname = some t → Then (-1) (W.call (.str t) s) (if q.1 = false then ((-1 : Int), q.2) else match moduleDict_ W name q.2 with
          | (none, s) => (-1, s)
          | (some d, s) => match exec_ W name d co s with
            | (none, s) => (-1, s)
            | (some _, s) => origname_ W d info.origname s) fun o s => Named W d o s (if q.1 = false then ((-1 : Int), q.2) else match moduleDict_ W name q.2 with
          | (none, s) => (-1, s)
          | (some d, s) => match exec_ W name d co s with
            | (none, s) => (-1, s)
            | (some _, s) => origname_ W d info.origname s) := by
        intro q v h
        subst h
        simp only [Bool.true_eq_false, if_false]
        refine then_of (fun u hu => by simp only [hu]) (fun d u hd => ?_)
        simp only [hd]
        refine then_of (fun u hu => by simp only [hu]) (fun o u ho => ?_)
        simp only [ho, origname_]
        refine ⟨fun h => ?_, fun t h => ?_⟩
        · rw [h]; exact named_is W d W.nothing u
        · rw [h]
          refine then_of (fun u hu => by simp only [hu]) (fun o u hu => ?_)
          simp only [hu]
          exact named_is W d o u
      refine ⟨fun h => ?_, fun h => ?_⟩
      · rw [h]; exact rest _ t rfl
      · rw [h]
        simp only [if_true, package_]
        refine then_of (fun u hu => by simp only [hu, if_true]) (fun m u hm => ?_)
        simp only [hm]
        refine then_of (fun u hu => by simp only [hu, if_true]) (fun l u hl => ?_)
        simp only [hl]
        refine ⟨fun h => ?_, fun h => ?_⟩
        · simp only [if_pos h, if_true]
        · simp only [h, ne_eq, not_true_eq_false, if_false]
          exact rest (true, _) _ rfl
  frozenName W name s := by
    dsimp only [fns, frozenName_]
    exact then_of (fun u hu => by simp only [hu]) (fun o u hu => by simp only [hu])
  loader _ _ _ := rfl
  externalLoader W name s := by
    dsimp only [fns, externalLoader_]
    exact then_of (fun u hu => by simp only [hu]) (fun o u hu => by simp only [hu])
  bless W globals s := by
    dsimp only [fns, bless_]
    exact then_of (fun u hu => by simp only [hu]) (fun o u hu => by simp only [hu])
  moduleRepr _ _ _ := rfl
  update C co old new names := updateFrom_is _ co ⟨names⟩ (Nat.lt_succ_self _)
  updateCompiled C co new names := by
    dsimp only [fns, updateCompiled_]
    exact ⟨fun h => if_pos h, fun h => if_neg h⟩

/-! What has the laws gives the answers of the functions as they are written. -/
section
variable {F : Fns} (q : Law F)
include q
section
variable {O I S : Type} (W : World O I S)
theorem moduleDict_det (name : O) (s : St O S) : F.moduleDict W name s = moduleDict_ W name s := by
  refine then_one (q.moduleDict W name s) (law.moduleDict W name s) fun m t _ h k => ?_
  rcases Int.lt_trichotomy (W.num (.contains (W.dict m) (cs "__builtins__")) t).1 0 with c | c | c
  · exact (h.1 c).trans (k.1 c).symm
  · replace h := h.2.2 c
    replace k := k.2.2 c
    rcases Int.lt_or_le (W.num (.setItem (W.dict m) (cs "__builtins__") (W.builtins (W.num (.contains (W.dict m) (cs "__builtins__")) t).2)) (W.num (.contains (W.dict m) (cs "__builtins__")) t).2).1 0 with e | e
    · exact (h.1 e).trans (k.1 e).symm
    · exact (h.2 e).trans (k.2 e).symm
  · exact (h.2.1 c).trans (k.2.1 c).symm
theorem exec_det (name dict code : O) (s : St O S) : F.exec W name dict code s = exec_ W name dict code s := by
  have h := q.exec W name dict code s
  have k := law.exec W name dict code s
  by_cases e : (W.call (.eval code dict dict) s).1 = none
  · exact (h.1 e).trans (k.1 e).symm
  · replace h := h.2 e
    replace k := k.2 e
    by_cases m : (W.call (.lookup name) (W.call (.eval code dict dict) s).2).1 = none ∧ (W.call (.lookup name) (W.call (.eval code dict dict) s).2).2.exc = none
    · exact (h.1 m.1 m.2).trans (k.1 m.1 m.2).symm
    · have m := Decidable.or_iff_not_imp_left.2 fun a b => m ⟨Classical.not_not.1 a, b⟩
      exact (h.2 m).trans (k.2 m).symm
theorem execObject_det (name co : O) (pathname cpathname : Option O) (s : St O S) : F.execObject W name co pathname cpathname s = execObject_ W name co pathname cpathname s := by
  have h := q.execObject W name co pathname cpathname s
  have k := law.execObject W name co pathname cpathname s
  rw [moduleDict_det q W name s] at h
  refine then_one h k fun d t _ h k => ?_
  have p1 : pathname = none → pathname.getD (W.filename co t) = W.filename co t := fun h => by rw [h]; rfl
  have p2 : ∀ p, pathname = some p → pathname.getD (W.filename co t) = p := fun p h => by rw [h]; rfl
  have a1 : cpathname = none → [d, name, pathname.getD (W.filename co t)] ++ cpathname.toList = [d, name, pathname.getD (W.filename co t)] := fun h => by rw [h]; rfl
  have a2 : ∀ c, cpathname = some c → [d, name, pathname.getD (W.filename co t)] ++ cpathname.toList = [d, name, pathname.getD (W.filename co t), c] := fun c h => by rw [h]; rfl
  refine then_one (h _ _ p1 p2 a1 a2) (k _ _ p1 p2 a1 a2) fun x u _ h k => then_one h k fun _ v _ h k => ?_
  exact h.trans ((exec_det q W name d co v).trans k.symm)
theorem execPaths_det (name : Bytes) (co : O) (pathname cpathname : Option Bytes) (s : St O S) : F.execPaths W name co pathname cpathname s = execPaths_ W name co pathname cpathname s := by
  have run : ∀ {r p : Res O S} {n co : O} {a b : Option O} {t : St O S}, r = .val (F.execObject W n co a b t).1 (F.execObject W n co a b t).2 → p = .val (execObject_ W n co a b t).1 (execObject_ W n co a b t).2 → r = p := fun h k => by
    rw [h, k, execObject_det q W]
  refine goes_one (q.execPaths W name co pathname cpathname s) (law.execPaths W name co pathname cpathname s) fun n t _ h k => ?_
  cases cpathname with
  | none =>
    cases pathname with
    | none => exact run ((h.1 rfl).1 rfl) ((k.1 rfl).1 rfl)
    | some p => exact goes_one ((h.1 rfl).2 p rfl) ((k.1 rfl).2 p rfl) fun _ _ _ h k => run h k
  | some c =>
    refine goes_one (h.2 c rfl) (k.2 c rfl) fun c t _ h k => ?_
    cases pathname with
    | some p => exact goes_one (h.1 p rfl) (k.1 p rfl) fun _ _ _ h k => run h k
    | none =>
      cases i : W.interp with
      | false => exact ((h.2 rfl).1 i).trans ((k.2 rfl).1 i).symm
      | true => exact run ((h.2 rfl).2 i _ _ (source_is W c t)) ((k.2 rfl).2 i _ _ (source_is W c t))
theorem execModule_det (name : Bytes) (co : O) (s : St O S) : F.execModule W name co s = execModule_ W name co s := (q.execModule W name co s).trans (execPaths_det q W name co none none s)
theorem execEx_det (name : Bytes) (co : O) (pathname : Option Bytes) (s : St O S) : F.execEx W name co pathname s = execEx_ W name co pathname s := (q.execEx W name co pathname s).trans (execPaths_det q W name co pathname none s)
theorem package_one {b : Bool} {name : O} {s : St O S} {r p : Int × St O S} {n m : St O S → Prop} (h : Package W b name s r n) (k : Package W b name s p m) (e : ∀ s, n s → m s → r = p) : r = p := by
  cases b with
  | false => exact e s (h.1 rfl) (k.1 rfl)
  | true =>
    refine then_one (h.2 rfl) (k.2 rfl) fun x t _ h k => then_one h k fun l t _ h k => ?_
    by_cases c : (W.num (.setItemString (W.dict x) (b8 "__path__") l) t).1 = 0
    · exact e _ (h.2 c) (k.2 c)
    · exact (h.1 c).trans (k.1 c).symm
theorem frozen_det (name : O) (s : St O S) : F.frozen W name s = frozen_ W name s := by
  have h := q.frozen W name s
  have k := law.frozen W name s
  cases c : (W.find name s).1 with
  | notFound => exact (h.1 (.inl c)).trans (k.1 (.inl c)).symm
  | disabled => exact (h.1 (.inr (.inl c))).trans (k.1 (.inr (.inl c))).symm
  | badName => exact (h.1 (.inr (.inr c))).trans (k.1 (.inr (.inr c))).symm
  | excluded => exact (h.2.1 (.inl c)).trans (k.2.1 (.inl c)).symm
  | invalid => exact (h.2.1 (.inr c)).trans (k.2.1 (.inr c)).symm
  | okay =>
    refine then_one (h.2.2 c) (k.2.2 c) fun co t _ h k => package_one q W h k fun t h k => ?_
    rw [moduleDict_det q W name t] at h
    refine then_one h k fun d t _ h k => ?_
    rw [exec_det q W name d co t] at h
    refine then_one h k fun _ t _ h k => ?_
    cases o : (W.find name s).2.1.origname with
    | none => exact named_one W (h.1 o) (k.1 o)
    | some x => exact then_one (h.2 x o) (k.2 x o) fun _ _ _ h k => named_one W h k
theorem frozenName_det (name : Bytes) (s : St O S) : F.frozenName W name s = frozenName_ W name s :=
  then_one (q.frozenName W name s) (law.frozenName W name s) fun n t _ h k => h.trans ((frozen_det q W n t).trans k.symm)
theorem loader_det (name : Bytes) (s : St O S) : F.loader W name s = loader_ W name s := q.loader W name s
theorem externalLoader_det (name : Bytes) (s : St O S) : F.externalLoader W name s = externalLoader_ W name s :=
  then_one (q.externalLoader W name s) (law.externalLoader W name s) fun _ _ _ h k => h.trans k.symm
theorem bless_det (globals : O) (s : St O S) : F.bless W globals s = bless_ W globals s :=
  then_one (q.bless W globals s) (law.bless W globals s) fun _ _ _ h k => h.trans k.symm
theorem moduleRepr_det (m : O) (s : St O S) : F.moduleRepr W m s = moduleRepr_ W m s := q.moduleRepr W m s
end
theorem update_det {O : Type} [DecidableEq O] (C : Codes O) (co old new : O) (names : O → O) : F.update C co old new names = update_ C co old new names := by
  funext x
  by_cases c : Reached C old names co x
  · exact ((q.update C co old new names x).1 c).trans ((law.update C co old new names x).1 c).symm
  · exact ((q.update C co old new names x).2 c).trans ((law.update C co old new names x).2 c).symm
theorem updateCompiled_det {O : Type} [DecidableEq O] (C : Codes O) (co new : O) (names : O → O) : F.updateCompiled C co new names = updateCompiled_ C co new names := by
  by_cases c : C.text (names co) = C.text new
  · exact ((q.updateCompiled C co new names).1 c).trans ((law.updateCompiled C co new names).1 c).symm
  · exact ((q.updateCompiled C co new names).2 c).trans ((update_det q C co (names co) new names).trans ((law.updateCompiled C co new names).2 c).symm)
end
end PyLean.CoreLibs.Ime
