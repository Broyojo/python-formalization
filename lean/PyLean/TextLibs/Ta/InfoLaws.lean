import PyLean.TextLibs.Ta.InfoSpec

/-!
Laws of the filters: what they leave as it is, and that a filter applied to its result changes nothing.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace PyLean.TextLibs.Ta

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Tb (T)
open PyLean.TextLibs.Sh (Only Go Ret Err run_iff tries_bind tries_pure tries_raise tries_ite)

/-! ### What is left as it is -/

/-- The new attributes against the old: tar_filter -/
def TarKeeps {F : Type} (t r : TI F) : Prop := r = { t with name := r.name, mode := r.mode } ∧ match t.mode with | none => r.mode = none | some m => ∃ n, ModeIs false false m n ∧ r.mode = some n
/-- data_filter -/
def DataKeeps {F : Type} (t r : TI F) : Prop := r = { t with name := r.name, mode := r.mode, linkname := r.linkname, uid := none, gid := none, uname := none, gname := none } ∧ (r.linkname ≠ t.linkname → islnk t = true ∨ issym t = true) ∧
  (isreg t = true ∨ isdir t = true ∨ issym t = true ∨ islnk t = true ∨ t.mode = none) ∧ match t.mode with
    | none => r.mode = none
    | some m => if isreg t = true ∨ islnk t = true then ∃ n, ModeIs true true m n ∧ r.mode = some n else r.mode = none
/-- For all functions of `os.path` that may give anything, and a `copy.copy` that gives the same attributes: if a filter gives a member, only the attributes that the documentation names have changed, and as it says; and it is the same object only if none has changed. -/
def KeepsLaw (tar data : ∀ {U F : Type}, PathW U F → TI F → T → M U (Bool × TI F)) : Prop := ∀ (U F : Type) (W : PathW U F), (∀ t s, ∃ s', W.copy false t s = (.ok t, s')) → ∀ (t r : TI F) (dest : T) (s s' : U) (same : Bool),
  (tar W t dest s = (.ok (same, r), s') → TarKeeps t r ∧ (same = true → r = t)) ∧ (data W t dest s = (.ok (same, r), s') → DataKeeps t r ∧ (same = true → r = t))

section
variable {U F : Type} (W : PathW U F)
/-- The permissions as a function: `none` is refused, `some none` no change -/
def permFn (t : TI F) (data : Bool) : Option (Option (Option Int)) := match t.mode with
  | none => some none
  | some m => if data = true ∧ ¬(isreg t = true ∨ islnk t = true) then (if isdir t = true ∨ issym t = true then some (some none) else none) else some (if modeOf data m = m then none else some (some (modeOf data m)))
theorem perm_fn {t : TI F} {data : Bool} {s : U} {k : Option (Option Int) → Prop} {h : PyExc → U → Prop} : PermIs h t data s k ↔ match permFn t data with | some x => k x | none => h (fexc (specialErr t t.name)) s := by
  unfold PermIs permFn
  cases t.mode with
  | none => rfl
  | some m =>
    dsimp only
    by_cases c : data = true ∧ ¬(isreg t = true ∨ islnk t = true)
    · simp only [c, not_false_eq_true, and_true, if_true]
      by_cases d : isdir t = true ∨ issym t = true <;> simp only [d, if_true, if_false]
    · simp only [c, if_false]
      have hf : data = true → (isreg t || islnk t) = true := fun e => by have := fun x => c ⟨e, x⟩; simpa using Classical.not_not.1 this
      exact ⟨fun ⟨r, h1, h2⟩ => by rw [(modeOf_is _ _ hf m).unique h1]; exact h2, fun h => ⟨_, modeOf_is _ _ hf m, h⟩⟩
/-- What the attributes must be, whatever the steps are -/
def Shape (t : TI F) (data : Bool) (a : Repl) : Prop := a.mtime = none ∧ permFn t data = some a.mode ∧
  if data = true then a.uid = (if t.uid = none then none else some none) ∧ a.gid = (if t.gid = none then none else some none) ∧ a.uname = (if t.uname = none then none else some none) ∧ a.gname = (if t.gname = none then none else some none) ∧ (a.linkname ≠ none → islnk t = true ∨ issym t = true)
  else a.uid = none ∧ a.gid = none ∧ a.uname = none ∧ a.gname = none ∧ a.linkname = none
theorem ite_all {c : Prop} [Decidable c] {p q : Prop} (hp : c → p) (hq : ¬c → q) : if c then p else q := by split <;> simp_all
theorem all {α : Type} {r : Sh.Res U PyExc α} {k : α → U → Prop} (H : ∀ a s, k a s) : Tries r k fun _ _ => True := ⟨fun a s _ => H a s, fun _ _ _ => trivial⟩
theorem shape {t : TI F} {data : Bool} {dest : T} {s s' : U} {a : Repl} (H : filteredAttrs W t dest data s = (.ok a, s')) : Shape t data a := by
  suffices h : AttrsIs W t dest data s (fun a _ => Shape t data a) fun _ _ => True by
    rw [attrs_iff, H, tries_ok] at h; exact h
  unfold AttrsIs
  have rest : ∀ (nm : Option T) (dest n : T) (s : U), PermIs (fun _ (_ : U) => True) t data s fun mode =>
          let r : Repl := { name := nm, mode }
          if data = true then
            let r := { r with uid := if t.uid = none then none else some none, gid := if t.gid = none then none else some none, uname := if t.uname = none then none else some none, gname := if t.gname = none then none else some none }
            if islnk t = true ∨ issym t = true then LinkIs W (fun _ _ => True) t dest n s fun l s => Shape t data { r with linkname := l } else Shape t data r
          else Shape t data r := by
    intro nm dest n s; rw [perm_fn]
    cases e : permFn t data with
    | none => trivial
    | some x =>
      dsimp only
      split
      · rename_i d; split
        · rename_i l
          unfold LinkIs InsideIs
          refine all fun _ _ => ?_; split; · trivial
          refine all fun _ _ => ?_; dsimp only; split
          · refine all fun _ _ => all fun _ _ => all fun _ _ => all fun _ _ => ?_
            split
            · exact ⟨rfl, e, by rw [if_pos d]; exact ⟨rfl, rfl, rfl, rfl, fun _ => l⟩⟩
            · trivial
          · refine all fun _ _ => all fun _ _ => all fun _ _ => ?_
            split
            · exact ⟨rfl, e, by rw [if_pos d]; exact ⟨rfl, rfl, rfl, rfl, fun _ => l⟩⟩
            · trivial
        · exact ⟨rfl, e, by rw [if_pos d]; exact ⟨rfl, rfl, rfl, rfl, fun h => absurd rfl h⟩⟩
      · rename_i d; exact ⟨rfl, e, by rw [if_neg d]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
  refine all fun dest s => ?_; dsimp only
  refine all fun _ s => ?_; refine ite_all (fun _ => trivial) fun _ => ?_
  have on : ∀ (nm : Option T) (n : T) (s : U), Go (fun _ _ => True) (W.join dest [n]) s fun p s => Go (fun _ _ => True) (W.realpath p) s fun target s => Go (fun _ _ => True) (W.commonpath target dest) s fun c s => if c = dest then
        (if islnk t = true ∨ issym t = true then Go (fun _ _ => True) (W.normpath n) s fun x s => if x = [46] then True else PermIs (fun _ (_ : U) => True) t data s fun mode =>
          let r : Repl := { name := nm, mode }
          if data = true then
            let r := { r with uid := if t.uid = none then none else some none, gid := if t.gid = none then none else some none, uname := if t.uname = none then none else some none, gname := if t.gname = none then none else some none }
            if islnk t = true ∨ issym t = true then LinkIs W (fun _ _ => True) t dest n s fun l s => Shape t data { r with linkname := l } else Shape t data r
          else Shape t data r else PermIs (fun _ (_ : U) => True) t data s fun mode =>
          let r : Repl := { name := nm, mode }
          if data = true then
            let r := { r with uid := if t.uid = none then none else some none, gid := if t.gid = none then none else some none, uname := if t.uname = none then none else some none, gname := if t.gname = none then none else some none }
            if islnk t = true ∨ issym t = true then LinkIs W (fun _ _ => True) t dest n s fun l s => Shape t data { r with linkname := l } else Shape t data r
          else Shape t data r) else True := by
    intro nm n s; refine all fun _ _ => all fun _ _ => all fun _ _ => ?_
    exact ite_all (fun _ => ite_all (fun _ => all fun _ _ => ite_all (fun _ => trivial) fun _ => rest _ _ _ _) fun _ => rest _ _ _ _) fun _ => trivial
  exact ite_all (fun _ => all fun n s => on _ n s) fun _ => on _ _ s
theorem filter_ok {t r : TI F} {data same : Bool} {dest : T} {s s' : U} (hc : ∀ t s, ∃ s', W.copy false t s = (.ok t, s')) (H : filterWith W data t dest s = (.ok (same, r), s')) :
    ∃ a s1, filteredAttrs W t dest data s = (.ok a, s1) ∧ (a = {} ∧ same = true ∧ r = t ∨ a ≠ {} ∧ same = false ∧ r = Given t a) := by
  have h := (filter_only W data (t, dest) s (.ok (same, r), s')).2 H.symm
  unfold FilterIs at h; rw [attrs_iff] at h; dsimp only at h
  rcases e : filteredAttrs W t dest data s with ⟨x | a, s1⟩
  · rw [e, tries_error] at h; simp [Err] at h
  · rw [e, tries_ok] at h
    refine ⟨a, s1, rfl, ?_⟩
    by_cases c : a = {}
    · rw [if_pos c] at h; simp [Ret] at h; exact .inl ⟨c, h.1.1, h.1.2⟩
    · rw [if_neg c] at h; obtain ⟨s2, h2⟩ := hc t s1; unfold Go at h; rw [h2, tries_ok] at h; simp [Ret] at h; exact .inr ⟨c, h.1.1, h.1.2⟩
theorem given_nil (t : TI F) : Given t {} = t := rfl
theorem keeps_law : KeepsLaw tarFilter dataFilter := by
  intro U F W hc t r dest s s' same
  constructor
  · intro H; obtain ⟨a, s1, h1, h2⟩ := filter_ok W hc H
    have hr : r = Given t a := h2.elim (fun h => by rw [h.1, given_nil]; exact h.2.2) fun h => h.2.2
    refine ⟨?_, fun e => h2.elim (fun h => h.2.2) fun h => by have := h.2.1; rw [e] at this; cases this⟩
    obtain ⟨m0, hp, u⟩ := shape W h1; simp only [Bool.false_eq_true, if_false] at u; obtain ⟨u1, u2, u3, u4, u5⟩ := u
    subst hr; refine ⟨by simp [Given, m0, u1, u2, u3, u4, u5], ?_⟩
    unfold permFn at hp; cases em : t.mode with
    | none => rw [em] at hp; simp at hp; simp [Given, ← hp, em]
    | some m =>
      rw [em] at hp; simp only [Bool.false_eq_true, false_and, if_false, Option.some.injEq] at hp
      refine ⟨modeOf false m, modeOf_is _ _ (by simp) m, ?_⟩
      unfold Given; rw [← hp, em]; dsimp only; split
      · rename_i e; simp [e]
      · rfl
  · intro H; obtain ⟨a, s1, h1, h2⟩ := filter_ok W hc H
    have hr : r = Given t a := h2.elim (fun h => by rw [h.1, given_nil]; exact h.2.2) fun h => h.2.2
    refine ⟨?_, fun e => h2.elim (fun h => h.2.2) fun h => by have := h.2.1; rw [e] at this; cases this⟩
    obtain ⟨m0, hp, u⟩ := shape W h1; simp only [if_true] at u; obtain ⟨u1, u2, u3, u4, u5⟩ := u
    subst hr
    have own : ∀ {α : Type} (x : Option α) [Decidable (x = none)], (if x = none then none else some (none : Option α)).getD x = none := by intro α x _; cases x <;> simp
    refine ⟨by unfold Given; simp only [m0, u1, u2, u3, u4, own, Option.getD_none], fun h => u5 fun e => h (by simp [Given, e]), ?_, ?_⟩
    · unfold permFn at hp; cases em : t.mode with
      | none => simp
      | some m =>
        rw [em] at hp; dsimp only at hp
        by_cases c : isreg t = true ∨ islnk t = true
        · rcases c with c | c <;> simp [c]
        · by_cases d : isdir t = true ∨ issym t = true
          · rcases d with d | d <;> simp [d]
          · simp [c, d] at hp
    · unfold permFn at hp; cases em : t.mode with
      | none => rw [em] at hp; simp at hp; simp [Given, ← hp, em]
      | some m =>
        rw [em] at hp; dsimp only at hp ⊢
        by_cases c : isreg t = true ∨ islnk t = true
        · simp only [c, not_true, and_false, if_false, Option.some.injEq] at hp
          rw [if_pos c]; refine ⟨modeOf true m, modeOf_is _ _ (fun _ => rfl) m, ?_⟩
          unfold Given; rw [← hp, em]; dsimp only; split
          · rename_i e; simp [e]
          · rfl
        · by_cases d : isdir t = true ∨ issym t = true
          · simp only [c, d, not_false_eq_true, and_self, if_true, Option.some.injEq] at hp
            rw [if_neg c]; simp [Given, ← hp]
          · simp [c, d] at hp
end

/-! ### Twice -/

/-- Functions of a file system that does not change: each gives the same for the same argument. `real` and `common` may raise. A path is absolute if it begins with `/`. -/
structure Paths where
  real : T → Py T
  norm : T → T
  dir : T → T
  join : T → List T → T
  common : T → T → Py T
def pureW (P : Paths) (F : Type) : PathW Unit F where
  sep := 47
  realpath p := Wv.lift (P.real p)
  isabs p := pure (decide (p.head? = some 47))
  normpath p := pure (P.norm p)
  join p q := pure (P.join p q)
  dirname p := pure (P.dir p)
  commonpath p q := Wv.lift (P.common p q)
  copy _ t := pure t
/-- `normpath` of its result is the result, and it leaves a path absolute or not absolute. -/
def Paths.Norm (P : Paths) : Prop := (∀ p, P.norm (P.norm p) = P.norm p) ∧ ∀ p, (P.norm p).head? = some 47 ↔ p.head? = some 47
/-- A member that a filter gives is given as it is, the same object, by the same filter. -/
def TwiceLaw (f : ∀ {U F : Type}, PathW U F → TI F → T → M U (Bool × TI F)) : Prop := ∀ (F : Type) (P : Paths), P.Norm → ∀ (t r : TI F) (dest : T) (same : Bool), f (pureW P F) t dest () = (.ok (same, r), ()) → f (pureW P F) r dest () = (.ok (true, r), ())
theorem modeOf_idem (d : Bool) (m : Int) : modeOf d (modeOf d m) = modeOf d m := by
  have key : ∀ n < 512, modeN n < 512 ∧ modeN (modeN n) = modeN n ∧ n &&& 0o755 < 512 ∧ (n &&& 0o755) &&& 0o755 = n &&& 0o755 := by decide +kernel
  have hm : (m.emod 512).toNat < 512 := by have : m.emod 512 = m % 512 := rfl; rw [this]; omega
  obtain ⟨k1, k2, k3, k4⟩ := key _ hm
  have red : ∀ n < 512, (((n : Nat) : Int).emod 512).toNat = n := fun n h => by have : (n : Int).emod 512 = (n : Int) % 512 := rfl; rw [this]; omega
  cases d with
  | false => unfold modeOf; simp only [Bool.false_eq_true, if_false]; rw [andI_mod m, andI_mod, red _ k3, k4]
  | true =>
    have e : ∀ m : Int, modeOf true m = modeN (m.emod 512).toNat := by
      intro m; have hm : (m.emod 512).toNat < 512 := by have : m.emod 512 = m % 512 := rfl; rw [this]; omega
      obtain ⟨_, h2, _⟩ := modeN_bits _ hm
      unfold modeOf modeN; rw [if_pos rfl, andI_mod, andI_nat _ _ (by omega), andI_nat _ _ (by omega)]
      simp only [Int.natCast_eq_zero]; split <;> rfl
    rw [e m, e, red _ k1, k2]
theorem run_ok {α : Type} {m : M Unit α} {a : α} : m () = (.ok a, ()) ↔ Tries (m ()) (fun b _ => b = a) fun _ _ => False := by
  rcases m () with ⟨e | b, u⟩
  · rw [tries_error]; simp
  · rw [tries_ok]; simp
theorem val_ok {α : Type} {x : Py α} {k : α → Unit → Prop} : Val (fun _ _ => False) x () k ↔ ∃ a, x = .ok a ∧ k a () := by cases x <;> simp [Val]
/-- When the attributes are found in a file system that does not change, and what they are -/
def Pass {F : Type} (P : Paths) (t : TI F) (dest : T) (data : Bool) (a : Repl) : Prop :=
  let n1 := t.name.dropWhile (· = 47)
  let n := if ([46, 46] : T) ∈ n1.splitOn 47 then P.norm n1 else n1
  let link := islnk t = true ∨ issym t = true
  ∃ D, P.real dest = .ok D ∧ n1.head? ≠ some 47 ∧ (∃ x, P.real (P.join D [n]) = .ok x ∧ P.common x D = .ok D) ∧ (link → P.norm n ≠ [46]) ∧ ∃ x, permFn t data = some x ∧
    (if data = true ∧ link then t.linkname.head? ≠ some 47 ∧ ∃ y, P.real (if issym t = true then P.join D [P.dir (n.reverse.dropWhile (· = 47)).reverse, P.norm t.linkname] else P.join D [P.norm t.linkname]) = .ok y ∧ P.common y D = .ok D else True) ∧
    a = { name := if n1 = t.name ∧ n = n1 then none else some n, mode := x, linkname := if data = true ∧ link ∧ P.norm t.linkname ≠ t.linkname then some (P.norm t.linkname) else none, uid := if data = true ∧ t.uid ≠ none then some none else none, gid := if data = true ∧ t.gid ≠ none then some none else none, uname := if data = true ∧ t.uname ≠ none then some none else none, gname := if data = true ∧ t.gname ≠ none then some none else none }
theorem filterPass_iff {F : Type} (P : Paths) (t : TI F) (dest : T) (data : Bool) (a : Repl) : filteredAttrs (pureW P F) t dest data () = (.ok a, ()) ↔ Pass P t dest data a := by
  have com : ∀ {α : Type} {x : Py T} {D : T} {q : Prop}, (∃ c, x = .ok c ∧ (if c = D then q else False)) ↔ x = .ok D ∧ q := by
    intro α x D q; constructor
    · rintro ⟨c, h1, h2⟩; by_cases e : c = D
      · rw [if_pos e] at h2; exact ⟨e ▸ h1, h2⟩
      · rw [if_neg e] at h2; exact h2.elim
    · rintro ⟨h1, h2⟩; exact ⟨D, h1, by rw [if_pos rfl]; exact h2⟩
  have cutE : cut (pureW P F) t.name = t.name.dropWhile (· = 47) := by unfold cut pureW; congr 1; funext c; simp
  have upE : ∀ n, Up (pureW P F) n ↔ ([46, 46] : T) ∈ n.splitOn 47 := by
    intro n; unfold Up pureW
    have : (n.map fun c => if c = 47 then 47 else c) = n := by conv => rhs; rw [← List.map_id n]
                                                               congr 1; funext c; split <;> simp_all
    dsimp only; rw [this]
  rw [run_ok, ← attrs_iff]; unfold AttrsIs Pass
  simp only [cutE, upE]
  simp only [pureW, Go, tries_lift, tries_pure, val_ok, decide_eq_true_eq, LinkIs, InsideIs, perm_fn]
  refine exists_congr fun D => and_congr_right fun _ => ?_
  generalize t.name.dropWhile (· = 47) = n1
  have fold : ∀ {c : Prop} [Decidable c] {q : Prop}, (if c then False else q) ↔ ¬c ∧ q := by intro c _ q; by_cases c <;> simp [*]
  rw [fold]; refine and_congr_right fun _ => ?_
  have sep : ∀ m : T, (m.dropWhile fun c => decide (c = 47 ∨ c = 47)) = m.dropWhile (· = 47) := fun m => by congr 1; funext c; simp
  have on : ∀ n : T, ∀ body : Prop, ((∃ x, P.real (P.join D [n]) = .ok x ∧ ∃ c, P.common x D = .ok c ∧ if c = D then body else False) ↔ (∃ x, P.real (P.join D [n]) = .ok x ∧ P.common x D = .ok D) ∧ body) := by
    intro n body; simp only [com (α := Unit)]
    exact ⟨fun ⟨x, h1, h2, h3⟩ => ⟨⟨x, h1, h2⟩, h3⟩, fun ⟨⟨x, h1, h2⟩, h3⟩ => ⟨x, h1, h2, h3⟩⟩
  simp only [on, sep]
  by_cases u : ([46, 46] : T) ∈ n1.splitOn 47 <;> simp only [u, if_true, if_false] <;> refine and_congr_right fun _ => ?_
  all_goals
    by_cases l : islnk t = true ∨ issym t = true
    · simp only [l, if_true, fold, and_true, true_and, forall_const]
      refine and_congr_right fun _ => ?_
      cases permFn t data with
      | none => simp
      | some x =>
        cases data with
        | false => simp [eq_comm]
        | true =>
          simp only [if_true, true_and, Option.some.injEq, exists_eq_left', fold]
          by_cases y : issym t = true
          · simp only [y, if_true, com (α := Unit)]
            constructor
            · rintro ⟨h1, z, h2, h3, h4⟩; refine ⟨⟨h1, z, by simpa using h2, h3⟩, ?_⟩; rw [← h4]; simp
            · rintro ⟨⟨h1, z, h2, h3⟩, h4⟩; refine ⟨h1, z, by simpa using h2, h3, ?_⟩; rw [h4]; simp
          · simp only [y, if_false, com (α := Unit)]
            constructor
            · rintro ⟨h1, z, h4⟩; refine ⟨⟨h1, z⟩, ?_⟩; rw [← h4]; simp
            · rintro ⟨⟨h1, z⟩, h4⟩; refine ⟨h1, z, ?_⟩; rw [h4]; simp
    · simp only [l, if_false, and_false, false_implies, true_and]
      cases permFn t data with
      | none => simp
      | some x => cases data <;> simp [eq_comm]
theorem drop_head {p : T} (h : p.head? ≠ some 47) : p.dropWhile (· = 47) = p := by
  cases p with
  | nil => rfl
  | cons c r => rw [List.dropWhile_cons, if_neg (by simpa using h)]
theorem perm_twice {F : Type} {t r : TI F} {data : Bool} {x : Option (Option Int)} (h : permFn t data = some x) (hr : r.mode = x.getD t.mode) (ht : r.type = t.type) : permFn r data = some none := by
  have k : isreg r = isreg t ∧ islnk r = islnk t ∧ isdir r = isdir t ∧ issym r = issym t := by simp [isreg, islnk, isdir, issym, ht]
  unfold permFn at h ⊢; rw [k.1, k.2.1, k.2.2.1, k.2.2.2]
  cases e : t.mode with
  | none => rw [e] at h; simp at h; subst h; rw [hr, e]; rfl
  | some m =>
    rw [e] at h; dsimp only at h
    by_cases c : data = true ∧ ¬(isreg t = true ∨ islnk t = true)
    · rw [if_pos c] at h; by_cases d : isdir t = true ∨ issym t = true
      · rw [if_pos d] at h; cases h; rw [hr]; rfl
      · rw [if_neg d] at h; cases h
    · rw [if_neg c] at h; cases h
      have : r.mode = some (modeOf data m) := by rw [hr, e]; by_cases q : modeOf data m = m <;> simp [q]
      rw [this]; dsimp only; rw [if_neg c, modeOf_idem, if_pos rfl]
theorem twice (data : Bool) : TwiceLaw fun W => filterWith W data := by
  intro F P hn t r dest same H
  have hc : ∀ (t : TI F) (s : Unit), ∃ s', (pureW P F).copy false t s = (.ok t, s') := fun t _ => ⟨(), rfl⟩
  obtain ⟨a, _, h1, h2⟩ := filter_ok _ hc H
  have hr : r = Given t a := h2.elim (fun h => by rw [h.1, given_nil]; exact h.2.2) fun h => h.2.2
  suffices h : filteredAttrs (pureW P F) r dest data () = (.ok {}, ()) by
    show (filterWith (pureW P F) data r dest) () = _
    unfold filterWith; rw [bind_run, h]; rfl
  rw [filterPass_iff] at h1 ⊢
  unfold Pass at h1 ⊢; dsimp only at h1 ⊢
  obtain ⟨D, d1, d2, d3, d4, x, d5, d6, d7⟩ := h1
  generalize e1 : t.name.dropWhile (· = 47) = n1 at d2 d3 d4 d6 d7
  generalize e2 : (if ([46, 46] : T) ∈ n1.splitOn 47 then P.norm n1 else n1) = n at d3 d4 d6 d7
  have ht : r.type = t.type := by rw [hr]; rfl
  have kl : islnk r = islnk t := by simp [islnk, ht]
  have ks : issym r = issym t := by simp [issym, ht]
  have rn : r.name = n := by
    rw [hr, d7]; unfold Given; dsimp only; split
    · rename_i c; rw [Option.getD_none, c.2, c.1]
    · rfl
  have hh : n.head? ≠ some 47 := by
    rw [← e2]; split
    · exact fun h => d2 ((hn.2 _).1 h)
    · exact d2
  have hN : (if ([46, 46] : T) ∈ n.splitOn 47 then P.norm n else n) = n := by
    split
    · rename_i c; rw [← e2] at c ⊢; split
      · exact hn.1 _
      · rename_i d; rw [if_neg d] at c; exact absurd c d
    · rfl
  have rl : data = true ∧ (islnk t = true ∨ issym t = true) → r.linkname = P.norm t.linkname := by
    intro c; rw [hr, d7]; unfold Given; dsimp only
    by_cases q : P.norm t.linkname = t.linkname <;> simp [c.1, c.2, q]
  have own : data = true → r.uid = none ∧ r.gid = none ∧ r.uname = none ∧ r.gname = none := by
    intro c; rw [hr, d7]; unfold Given; dsimp only
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [c, true_and] <;> split <;> simp_all
  rw [rn, drop_head hh, hN, kl, ks]
  refine ⟨D, d1, hh, d3, d4, none, perm_twice d5 (by rw [hr, d7]; rfl) ht, ?_, ?_⟩
  · split
    · rename_i c; rw [if_pos c] at d6; rw [rl c, hn.1]; exact ⟨fun h => d6.1 ((hn.2 _).1 h), d6.2⟩
    · trivial
  · by_cases c : data = true
    · obtain ⟨o1, o2, o3, o4⟩ := own c
      by_cases l : islnk t = true ∨ issym t = true
      · rw [rl ⟨c, l⟩, hn.1]; simp [o1, o2, o3, o4]
      · simp [l, o1, o2, o3, o4]
    · simp [c]
end PyLean.TextLibs.Ta
