import PyLean.TextLibs.Lg.Base

/-!
The names of loggers as a tree of their own, and the functions on names and tables that `Manager.getLogger`, `_fixupParents`, `_fixupChildren` and `getEffectiveLevel` compute (Lg/Run.lean proves that the mirrored bodies do). A logger is known by its
name, and the root is `none`; the dict of the manager is a function from names to what it has there.
-/

namespace PyLean.TextLibs.Lg

open PyLean
open PyLean.TextLibs.Sh (T)
open PyLean.CoreLibs.Cli (cs)

/-- `u` is above `t`: `t` is `u`, a dot, and more; the empty name is above nothing. -/
def Above (u t : T) : Prop := u ≠ [] ∧ ∃ r, t = u ++ 46 :: r
/-- What the dict of the manager has for a name: nothing, a placeholder with its loggers, or a logger -/
inductive Ent where
  | no
  | ph (l : List T)
  | log
  deriving DecidableEq, Repr
/-- A logger by its name, `none` for the root -/
abbrev Ref := Option T
structure C where
  D : T → Ent := fun _ => .no
  keys : List T := []
  par : T → Option Ref := fun _ => none
  lev : Ref → Int := fun r => if r = none then 30 else 0
  prop : Ref → Bool := fun _ => true
  dis : Ref → Bool := fun _ => false
  hs : Ref → List Nat := fun _ => []
  hlev : Nat → Int := fun _ => 0
  cache : Ref → Int → Option Bool := fun _ _ => none
  off : Int := 0
  /-- The handlers that got the record, and its level -/
  got : List Nat := []
  rlev : Int := 0
  /-- The loggers of a placeholder that is no longer in the dict -/
  gone : T → List T := fun _ => []
  /-- `lastResort` -/
  last : Option Nat := some 0
def upd {A B : Type} [DecidableEq A] (f : A → B) (a : A) (b : B) : A → B := fun x => if x = a then b else f x
theorem upd_same {A B : Type} [DecidableEq A] {f : A → B} {a : A} {b : B} : upd f a b a = b := ite_eq_left rfl
theorem upd_ne {A B : Type} [DecidableEq A] {f : A → B} {a x : A} {b : B} (h : x ≠ a) : upd f a b x = f x := ite_eq_right h
def isLog (D : T → Ent) (t : T) : Bool := D t == .log
theorem isLog_iff {D : T → Ent} {t : T} : isLog D t = true ↔ D t = .log := by unfold isLog; simp

/-! ### The functions -/

/-- `t.rfind('.', 0, n)` -/
def rf (t : T) : Nat → Int
  | 0 => -1
  | n + 1 => if t[n]? = some 46 then n else rf t n
/-- What `_fixupParents` does with the dict for the logger `t`, from the dot `i` on; the parent that it finds -/
def walk (t : T) : Nat → Int → (T → Ent) × List T → ((T → Ent) × List T) × Option T
  | 0, _, d => (d, none)
  | n + 1, i, d => if 0 < i then
      let u := t.take i.toNat
      match d.1 u with
      | .log => (d, some u)
      | .no => walk t n (rf t (i - 1).toNat) (upd d.1 u (.ph [t]), d.2 ++ [u])
      | .ph l => walk t n (rf t (i - 1).toNat) (upd d.1 u (.ph (if t ∈ l then l else l ++ [t])), d.2)
    else (d, none)
def parents (c : C) (t : T) : C :=
  let r := walk t (t.length + 1) (rf t t.length) (c.D, c.keys)
  { c with D := r.1.1, keys := r.1.2, par := upd c.par t (some r.2) }
/-- The name of a logger; that of the root logger is `root`. -/
def nameOf : Ref → T | some t => t | none => cs "root"
/-- `_fixupChildren` for one logger of the placeholder -/
def kid (t : T) (par : T → Option Ref) (k : T) : T → Option Ref :=
  match par k with
  | some p => if (nameOf p).take t.length = t then par else upd (upd par t (some p)) k (some (some t))
  | none => par
/-- A new logger with the name -/
def fresh (c : C) (t : T) : C := { c with
  D := upd c.D t .log, keys := if t ∈ c.keys then c.keys else c.keys ++ [t], par := upd c.par t none, lev := upd c.lev (some t) 0, prop := upd c.prop (some t) true, dis := upd c.dis (some t) false,
  hs := upd c.hs (some t) [], cache := upd c.cache (some t) fun _ => none, gone := match c.D t with | .ph l => upd c.gone t l | _ => c.gone }
/-- `Manager.getLogger(t)` -/
def getP (c : C) (t : T) : C := match c.D t with
  | .log => c
  | .no => parents (fresh c t) t
  | .ph l => let d := fresh c t; parents { d with par := l.foldl (kid t) d.par } t
/-- The attribute `parent`: `none` is None, which that of the root is. -/
def upOf (c : C) : Ref → Option Ref | none => none | some t => c.par t
/-- `getEffectiveLevel`: up to the first level that is not 0; `none` if `n` steps are not enough -/
def effW (c : C) : Nat → Option Ref → Option Int
  | 0, _ => none
  | _ + 1, none => some 0
  | n + 1, some r => if c.lev r ≠ 0 then some (c.lev r) else effW c n (upOf c r)

/-! ### Names above a name -/

/-- The names before the dots of `t` that are before `n`, the nearest first; a dot at the start is none. -/
def upsTo (t : T) : Nat → List T
  | 0 => []
  | n + 1 => if 0 < n ∧ t[n]? = some 46 then t.take n :: upsTo t n else upsTo t n
def ups (t : T) : List T := upsTo t t.length
theorem mem_upsTo {t u : T} : ∀ {n : Nat}, u ∈ upsTo t n ↔ ∃ i, i < n ∧ 0 < i ∧ t[i]? = some 46 ∧ u = t.take i
  | 0 => by simp [upsTo]
  | n + 1 => by
    unfold upsTo
    by_cases h : 0 < n ∧ t[n]? = some 46
    · rw [ite_eq_left h, List.mem_cons, mem_upsTo]
      constructor
      · rintro (rfl | ⟨i, a, b⟩)
        · exact ⟨n, by omega, h.1, h.2, rfl⟩
        · exact ⟨i, by omega, b⟩
      · rintro ⟨i, a, b, c, d⟩
        by_cases e : i = n
        · subst e; exact .inl d
        · exact .inr ⟨i, by omega, b, c, d⟩
    · rw [ite_eq_right h, mem_upsTo]
      constructor
      · rintro ⟨i, a, b⟩; exact ⟨i, by omega, b⟩
      · rintro ⟨i, a, b, c, d⟩
        by_cases e : i = n
        · subst e; exact absurd ⟨b, c⟩ h
        · exact ⟨i, by omega, b, c, d⟩
theorem mem_ups {t u : T} : u ∈ ups t ↔ Above u t := by
  unfold ups Above; rw [mem_upsTo]
  constructor
  · rintro ⟨i, a, b, c, rfl⟩
    have hi := (List.getElem?_eq_some_iff.1 c).1
    refine ⟨?_, t.drop (i + 1), ?_⟩
    · intro h; have := congrArg List.length h; rw [List.length_take, List.length_nil] at this; omega
    · obtain ⟨_, e⟩ := List.getElem?_eq_some_iff.1 c
      rw [← e]; simp
  · rintro ⟨h, r, rfl⟩
    refine ⟨u.length, by simp, List.length_pos_iff.2 h, by simp, by simp⟩
theorem ups_lt {t u : T} (h : u ∈ ups t) : u.length < t.length := by obtain ⟨_, r, rfl⟩ := mem_ups.1 h; simp
theorem ups_pre {t u : T} (h : u ∈ ups t) : u = t.take u.length := by obtain ⟨_, r, rfl⟩ := mem_ups.1 h; simp
/-- Of two names above the same name the longer one is below the other. -/
theorem ups_ups {t u v : T} (hu : u ∈ ups t) (hv : v ∈ ups t) (h : u.length < v.length) : u ∈ ups v := by
  obtain ⟨a, r, rfl⟩ := mem_ups.1 hu
  have e := ups_pre hv
  refine mem_ups.2 ⟨a, (r.take (v.length - u.length - 1)), ?_⟩
  refine e.trans ?_; rw [List.take_append]; congr 1
  · exact List.take_of_length_le (by omega)
  · obtain ⟨m, hm⟩ : ∃ m, v.length - u.length = m + 1 := ⟨v.length - u.length - 1, by omega⟩
    rw [hm]; simp
theorem ups_trans {t u v : T} (hu : u ∈ ups v) (hv : v ∈ ups t) : u ∈ ups t := by
  obtain ⟨a, r, rfl⟩ := mem_ups.1 hu; obtain ⟨_, q, rfl⟩ := mem_ups.1 hv; exact mem_ups.2 ⟨a, r ++ 46 :: q, by simp⟩
theorem ups_eq {t u v : T} (hu : u ∈ ups t) (hv : v ∈ ups t) (h : u.length = v.length) : u = v := by rw [ups_pre hu, ups_pre hv, h]
theorem upsTo_sorted (t : T) : ∀ n, n ≤ t.length → (upsTo t n).Pairwise fun a b => b.length < a.length
  | 0, _ => .nil
  | n + 1, h => by
    unfold upsTo; split
    · refine List.pairwise_cons.2 ⟨fun u hu => ?_, upsTo_sorted t n (by omega)⟩
      obtain ⟨i, a, _, _, rfl⟩ := mem_upsTo.1 hu; simp; omega
    · exact upsTo_sorted t n (by omega)

/-- The nearest logger above `t`; `none`, which is the root, if there is none -/
def near (D : T → Ent) (t : T) : Ref := (ups t).find? (isLog D)
theorem near_some {D : T → Ent} {t v : T} : near D t = some v ↔ v ∈ ups t ∧ D v = .log ∧ ∀ w ∈ ups t, D w = .log → w.length ≤ v.length := by
  unfold near ups; have hs := upsTo_sorted t _ (Nat.le_refl _); revert hs; generalize upsTo t t.length = l
  induction l with
  | nil => intro; simp
  | cons a l ih =>
    intro hs; have ⟨h1, h2⟩ := List.pairwise_cons.1 hs
    rw [List.find?_cons]
    by_cases h : isLog D a = true
    · rw [h]; have ha := isLog_iff.1 h
      constructor
      · intro e; cases e; exact ⟨List.mem_cons_self, ha, fun w hw _ => by rcases List.mem_cons.1 hw with rfl | hw; exact Nat.le_refl _; exact Nat.le_of_lt (h1 w hw)⟩
      · rintro ⟨hv, _, hm⟩; rcases List.mem_cons.1 hv with rfl | hv
        · rfl
        · have := hm a List.mem_cons_self ha; have := h1 v hv; omega
    · rw [Bool.not_eq_true] at h; rw [h]; dsimp only; refine (ih h2).trans ?_
      have ha : D a ≠ .log := fun e => by rw [isLog_iff.2 e] at h; cases h
      constructor
      · rintro ⟨a1, a2, a3⟩; exact ⟨List.mem_cons_of_mem _ a1, a2, fun w hw e => by rcases List.mem_cons.1 hw with rfl | hw; exact absurd e ha; exact a3 w hw e⟩
      · rintro ⟨a1, a2, a3⟩; rcases List.mem_cons.1 a1 with rfl | a1
        · exact absurd a2 ha
        · exact ⟨a1, a2, fun w hw => a3 w (List.mem_cons_of_mem _ hw)⟩
theorem near_none {D : T → Ent} {t : T} : near D t = none ↔ ∀ w ∈ ups t, D w ≠ .log := by unfold near; rw [List.find?_eq_none]; simp [isLog_iff]
theorem near_congr {D D' : T → Ent} {t : T} (h : ∀ w ∈ ups t, D' w = .log ↔ D w = .log) : near D' t = near D t := by
  unfold near; have h' : ∀ w ∈ ups t, isLog D' w = isLog D w := fun w hw => by rw [Bool.eq_iff_iff, isLog_iff, isLog_iff]; exact h w hw
  revert h'; generalize ups t = l; intro h'
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.find?_cons, List.find?_cons, h' a List.mem_cons_self, ih fun w hw => h' w (List.mem_cons_of_mem _ hw)]

/-! ### The walk over the dots finds the nearest logger -/

/-- No two dots side by side -/
def Plain (t : T) : Prop := ∀ i, t[i]? = some 46 → t[i + 1]? ≠ some 46
theorem rf_spec (t : T) : ∀ n, (rf t n = -1 ∧ (∀ i, i < n → t[i]? ≠ some 46)) ∨ ∃ i : Nat, rf t n = i ∧ i < n ∧ t[i]? = some 46 ∧ ∀ j, i < j → j < n → t[j]? ≠ some 46
  | 0 => .inl ⟨rfl, by omega⟩
  | n + 1 => by
    unfold rf; by_cases h : t[n]? = some 46
    · rw [ite_eq_left h]; exact .inr ⟨n, rfl, by omega, h, by omega⟩
    · rw [ite_eq_right h]; rcases rf_spec t n with ⟨a, b⟩ | ⟨i, a, b, c, d⟩
      · exact .inl ⟨a, fun i hi => by by_cases e : i = n; subst e; exact h; exact b i (by omega)⟩
      · exact .inr ⟨i, a, by omega, c, fun j h1 h2 => by by_cases e : j = n; subst e; exact h; exact d j h1 (by omega)⟩
/-- What the walk leaves in the dict: each name above `t` and below the logger that is found has a placeholder with `t`; nothing else changes. -/
structure Walked (t : T) (n : Nat) (d : (T → Ent) × List T) (r : ((T → Ent) × List T) × Option T) : Prop where
  found : ∀ v, r.2 = some v ↔ v ∈ upsTo t n ∧ d.1 v = .log ∧ ∀ w ∈ upsTo t n, d.1 w = .log → w.length ≤ v.length
  log : ∀ u, r.1.1 u = .log ↔ d.1 u = .log
  held : ∀ u ∈ upsTo t n, (∀ v, r.2 = some v → v.length < u.length) → ∃ l, r.1.1 u = .ph l ∧ t ∈ l
  more : ∀ u l, r.1.1 u = .ph l → ∀ k ∈ l, (∃ m, d.1 u = .ph m ∧ k ∈ m) ∨ k = t ∧ u ∈ upsTo t n
  less : ∀ u l, d.1 u = .ph l → ∃ m, r.1.1 u = .ph m ∧ ∀ k ∈ l, k ∈ m
  keys : (∀ u, d.1 u ≠ .no → u ∈ d.2) → ∀ u, r.1.1 u ≠ .no → u ∈ r.1.2
theorem walk_spec {t : T} (hp : Plain t) : ∀ (m n : Nat) (d : (T → Ent) × List T), n ≤ t.length → n ≤ m → Walked t n d (walk t (m + 1) (rf t n) d) := by
  intro m; induction m with
  | zero =>
    intro n d hn hm; obtain rfl : n = 0 := by omega
    unfold walk rf; rw [ite_eq_right (by omega)]
    exact ⟨by simp [upsTo], fun _ => Iff.rfl, by simp [upsTo], fun u l h k hk => .inl ⟨l, h, hk⟩, fun u l h => ⟨l, h, fun _ => id⟩, id⟩
  | succ m ih =>
    intro n d hn hm
    have nodot : (∀ i, 0 < i → i < n → t[i]? ≠ some 46) → Walked t n d (d, none) := fun h => by
      have e : ∀ u, u ∉ upsTo t n := fun u hu => by obtain ⟨i, a, b, c, _⟩ := mem_upsTo.1 hu; exact h i b a c
      exact ⟨fun v => by simp [e], fun _ => Iff.rfl, fun u hu => absurd hu (e u), fun u l h k hk => .inl ⟨l, h, hk⟩, fun u l h => ⟨l, h, fun _ => id⟩, id⟩
    rcases rf_spec t n with ⟨e, h⟩ | ⟨i, e, hi, hd, hj⟩
    · rw [e]; unfold walk; rw [ite_eq_right (by omega)]; exact nodot fun i _ hi => h i hi
    rw [e]; unfold walk
    by_cases h0 : 0 < i
    · rw [ite_eq_left (by omega)]
      have et : ((i : Int)).toNat = i := by omega
      have ei : ((i : Int) - 1).toNat = i - 1 := by omega
      dsimp only; rw [et, ei]
      -- the names above `t` before `n` are this one and those before `i - 1`
      have hu : ∀ u, u ∈ upsTo t n ↔ u = t.take i ∨ u ∈ upsTo t (i - 1) := fun u => by
        rw [mem_upsTo, mem_upsTo]; constructor
        · rintro ⟨j, a, b, c, rfl⟩
          rcases Nat.lt_trichotomy j i with h | h | h
          · by_cases h' : j = i - 1
            · exact absurd hd (by have := hp j c; rwa [show j + 1 = i by omega] at this)
            · exact .inr ⟨j, by omega, b, c, rfl⟩
          · subst h; exact .inl rfl
          · exact absurd c (hj j h a)
        · rintro (rfl | ⟨j, a, b⟩)
          · exact ⟨i, hi, h0, hd, rfl⟩
          · exact ⟨j, by omega, b⟩
      have hl : (t.take i).length = i := by simp; omega
      have hs : ∀ u ∈ upsTo t (i - 1), u.length < i := fun u h => by obtain ⟨j, a, _, _, rfl⟩ := mem_upsTo.1 h; simp; omega
      have step : ∀ (x : Ent) (q : List T), d.1 (t.take i) ≠ .log → x = .ph q → t ∈ q → (∀ k ∈ q, (∃ m, d.1 (t.take i) = .ph m ∧ k ∈ m) ∨ k = t) → (∀ m, d.1 (t.take i) = .ph m → ∀ k ∈ m, k ∈ q) →
          ∀ K : List T, ((∀ u, d.1 u ≠ .no → u ∈ d.2) → t.take i ∈ K ∧ ∀ u ∈ d.2, u ∈ K) → Walked t n d (walk t (m + 1) (rf t (i - 1)) (upd d.1 (t.take i) x, K)) := by
        intro x q hx ex hq h1 h2 K hK; subst ex
        have w := ih (i - 1) (upd d.1 (t.take i) (.ph q), K) (by omega) (by omega)
        have ne : ∀ u ∈ upsTo t (i - 1), u ≠ t.take i := fun u h e => by have := hs u h; rw [e, hl] at this; omega
        have lg : ∀ u, upd d.1 (t.take i) (.ph q) u = .log ↔ d.1 u = .log := fun u => by
          by_cases e : u = t.take i
          · rw [e, upd_same]; exact ⟨fun h => (nomatch h), fun h => absurd h hx⟩
          · rw [upd_ne e]
        refine ⟨fun v => ?_, fun u => (w.log u).trans (lg u), fun u hu' hv => ?_, fun u l h k hk => ?_, fun u l h => ?_, fun h => w.keys fun u hu' => ?_⟩
        · rw [w.found]; constructor
          · rintro ⟨a, b, c⟩; exact ⟨(hu v).2 (.inr a), (lg v).1 b, fun w hw e => by
              rcases (hu w).1 hw with rfl | hw
              · exact absurd e hx
              · exact c w hw ((lg w).2 e)⟩
          · rintro ⟨a, b, c⟩; rcases (hu v).1 a with rfl | a
            · exact absurd b hx
            · exact ⟨a, (lg v).2 b, fun w hw e => c w ((hu w).2 (.inr hw)) ((lg w).1 e)⟩
        · rcases (hu u).1 hu' with rfl | h
          · obtain ⟨m, a, b⟩ := w.less _ q upd_same; exact ⟨m, a, b t hq⟩
          · exact w.held u h hv
        · rcases w.more u l h k hk with ⟨m, a, b⟩ | ⟨a, b⟩
          · by_cases e : u = t.take i
            · subst e; dsimp only at a; rw [upd_same] at a; cases a
              rcases h1 k b with h | h
              · exact .inl h
              · exact .inr ⟨h, (hu _).2 (.inl rfl)⟩
            · dsimp only at a; rw [upd_ne e] at a; exact .inl ⟨m, a, b⟩
          · exact .inr ⟨a, (hu u).2 (.inr b)⟩
        · by_cases e : u = t.take i
          · subst e; obtain ⟨m, a, b⟩ := w.less _ q upd_same; exact ⟨m, a, fun k hk => b k (h2 l h k hk)⟩
          · exact w.less u l (by dsimp only; rw [upd_ne e]; exact h)
        · by_cases e : u = t.take i
          · rw [e]; exact (hK h).1
          · dsimp only at hu'; rw [upd_ne e] at hu'; exact (hK h).2 u (h u hu')
      split
      · rename_i h
        refine ⟨fun v => ?_, fun _ => Iff.rfl, fun u hu' hv => ?_, fun u l h k hk => .inl ⟨l, h, hk⟩, fun u l h => ⟨l, h, fun _ => id⟩, id⟩
        · constructor
          · intro e; cases e; exact ⟨(hu _).2 (.inl rfl), h, fun w hw _ => by rcases (hu w).1 hw with rfl | hw; exact Nat.le_refl _; have := hs w hw; omega⟩
          · rintro ⟨a, b, c⟩; rcases (hu v).1 a with rfl | a
            · rfl
            · have := c _ ((hu _).2 (.inl rfl)) h; have := hs v a; omega
        · have := hv _ rfl; rcases (hu u).1 hu' with rfl | h
          · omega
          · have := hs u h; omega
      · rename_i h
        exact step _ [t] (by rw [h]; intro h; cases h) rfl (by simp) (fun k hk => .inr (by simpa using hk)) (fun m e => by rw [h] at e; cases e) _ fun _ => ⟨by simp, fun u hu => List.mem_append_left _ hu⟩
      · rename_i l h
        exact step _ _ (by rw [h]; intro h; cases h) rfl (by split <;> simp_all) (fun k hk => by
          split at hk
          · exact .inl ⟨l, h, hk⟩
          · rcases List.mem_append.1 hk with hk | hk
            · exact .inl ⟨l, h, hk⟩
            · exact .inr (by simpa using hk)) (fun m e k hk => by rw [h] at e; cases e; split; exact hk; exact List.mem_append_left _ hk) _ fun hk => ⟨hk _ (by rw [h]; intro h; cases h), fun _ => id⟩
    · obtain rfl : i = 0 := by omega
      rw [ite_eq_right (by omega)]; exact nodot fun i a b => hj i a b
end PyLean.TextLibs.Lg
