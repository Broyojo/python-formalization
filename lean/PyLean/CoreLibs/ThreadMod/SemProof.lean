import PyLean.CoreLibs.ThreadMod.SemLaw

/-! The law of `Semaphore` and `BoundedSemaphore`: statement, proof and wrong bodies -/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PyLean.CoreLibs.ThreadMod

open PyLean
open PyLean.TextLibs.Sh

/-- What one ended call has done to the number of permits: -1 for an `acquire` that gave True, `n` for a `release(n)` that raised nothing -/
def permits : SCall → Ans → Int
  | .acquire _, .ok v => if truthV v = true then -1 else 0
  | .release n, .ok _ => n
  | _, _ => 0
def balance : List (Nat × SCall × Ans) → Int
  | [] => 0
  | (_, c, o) :: l => balance l + permits c o
/-- A thread waits, and its time has not ended. -/
def Asleep (s : SS) : Prop := ∃ t, (t, false) ∈ s.q
def Gives (bd : Bool) : SCall → Ans → Prop
  | .acquire w, o => o = .ok (boolV true) ∨ o = .ok (boolV false) ∧ w ≠ .forever
  | .release n, o => if n < 1 then o = .error few else o = .ok noneV ∨ bd = true ∧ o = .error many
def SemLawOf (bd : Bool) (acq : AcqB) (rel : RelB) : Prop := ∀ (v : Int) (times : Nat → Int) (g : G SS SCall), 0 ≤ v → Reach (ssys acq rel) { value := .int v, init := .int v, times := times } g →
  ∃ i : Int, g.s.value = .int i ∧ 0 ≤ i ∧ (bd = true → i ≤ v) ∧
    ((∀ t n h, g.run t ≠ some (.release n, h)) → 0 ≤ v + balance g.log) ∧
    ((∀ t, g.run t = none) → i = v + balance g.log ∧ g.s.lock = none ∧ g.s.q = [] ∧ g.s.w = []) ∧
    (g.s.lock = none → Asleep g.s → i ≤ g.s.w.length) ∧
    ∀ x ∈ g.log, Gives bd x.2.1 x.2.2
def SemaphoreLaw : Prop := SemLawOf false (fun k W => semaphoreAcquire W k) fun W => semaphoreRelease W
def BoundedSemaphoreLaw : Prop := SemLawOf true (fun k W => semaphoreAcquire W k) fun W => boundedSemaphoreRelease W

/-! ### The invariant -/

def Mem (t : Nat) (s : SS) : Prop := (∃ g, (t, g) ∈ s.q) ∨ ∃ g, (t, g) ∈ s.w
/-- Thread `t` has the lock, and with `d` more woken threads there is one for each permit, if a thread sleeps. -/
def Holds (s : SS) (i : Int) (t : Nat) (d : Int) : Prop := s.lock = some t ∧ ¬ Mem t s ∧ (Asleep s → i ≤ s.w.length + d)
def Free (s : SS) (t : Nat) : Prop := s.lock ≠ some t ∧ ¬ Mem t s
def Lim (w : Wait) (st : V × V) : Prop := match w with
  | .within _ => (∃ m : Int, st.1 = .int m) ∧ (st.2 = noneV ∨ ∃ m : Int, st.2 = .int m)
  | _ => st.1 = noneV
def LocS (bd : Bool) (v0 : Int) (s : SS) (i : Int) (t : Nat) : Option (SCall × SPc) → Prop
  | none => Free s t
  | some (.acquire w, p) => match p with
    | .a0 b tm | .a1 b tm _ => b = w.blocking ∧ tm = w.limit ∧ Free s t
    | .l b _ st => b = w.blocking ∧ Lim w st ∧ Holds s i t 1
    | .t1 b _ tm => b = w.blocking ∧ w ≠ .forever ∧ w ≠ .try_ ∧ (∃ m : Int, tm = .int m) ∧ Holds s i t 0 ∧ i = 0
    | .t2 b _ et => b = w.blocking ∧ w ≠ .forever ∧ w ≠ .try_ ∧ (∃ m : Int, et = .int m) ∧ Holds s i t 0 ∧ i = 0
    | .c b _ st => b = w.blocking ∧ w ≠ .try_ ∧ Lim w st ∧ Holds s i t 0 ∧ i = 0
    | .w b _ _ st => b = w.blocking ∧ w ≠ .try_ ∧ Lim w st ∧ (Holds s i t 0 ∧ i = 0 ∨ s.lock ≠ some t ∧ Mem t s)
    | .v1 _ => Holds s i t 1 ∧ 1 ≤ i
    | .v2 _ c => Holds s i t 1 ∧ 1 ≤ i ∧ c = .int (i - 1)
    | .x _ r => Holds s i t 0 ∧ (r = boolV true ∨ r = boolV false ∧ w ≠ .forever)
    | .done o => Free s t ∧ Gives bd (.acquire w) o
    | _ => False
  | some (.release n, p) => match p with
    | .r0 m | .r1 m _ => m = .int n ∧ 1 ≤ n ∧ Free s t
    | .b2 m _ => m = .int n ∧ 1 ≤ n ∧ bd = true ∧ Holds s i t 0
    | .b3 m _ v => m = .int n ∧ 1 ≤ n ∧ bd = true ∧ v = .int (i + n) ∧ Holds s i t 0
    | .r2 m _ => m = .int n ∧ 1 ≤ n ∧ (bd = true → i + n ≤ v0) ∧ Holds s i t 0
    | .r3 m _ c => m = .int n ∧ 1 ≤ n ∧ (bd = true → i + n ≤ v0) ∧ c = .int (i + n) ∧ Holds s i t 0
    | .r4 m _ | .r5 m _ _ => m = .int n ∧ 1 ≤ n ∧ Holds s i t n
    | .x _ r => r = noneV ∧ 1 ≤ n ∧ Holds s i t 0
    | .xe _ e => bd = true ∧ e = many ∧ 1 ≤ n ∧ Holds s i t 0
    | .done o => Free s t ∧ Gives bd (.release n) o
    | _ => False
/-- What the call under way has done to the number of permits -/
def under : Option (SCall × SPc) → Option Int
  | some (.acquire _, .x _ r) | some (.acquire _, .done (.ok r)) => if truthV r = true then some (-1) else none
  | some (.release n, .r4 _ _) | some (.release n, .r5 _ _ _) | some (.release n, .x _ _) | some (.release n, .done (.ok _)) => some n
  | _ => none
def tot : List (Nat × Int) → Int | [] => 0 | (_, d) :: l => d + tot l
/-- The permits are those of the start, of the calls that have ended and of the calls under way. -/
def Sums (v0 i : Int) (f : Nat → Option (SCall × SPc)) (l : List (Nat × SCall × Ans)) : Prop :=
  ∃ p : List (Nat × Int), (p.map (·.1)).Nodup ∧ (∀ t d, (t, d) ∈ p ↔ under (f t) = some d) ∧ i = v0 + balance l + tot p
def Glb (bd : Bool) (v0 : Int) (s : SS) (i : Int) : Prop :=
  s.value = .int i ∧ s.init = .int v0 ∧ 0 ≤ i ∧ (bd = true → i ≤ v0) ∧ ((s.q ++ s.w).map (·.1)).Nodup ∧ (s.lock = none → Asleep s → i ≤ s.w.length)
def SInv (bd : Bool) (v0 : Int) (s : SS) (f : Nat → Option (SCall × SPc)) (l : List (Nat × SCall × Ans)) : Prop :=
  ∃ i, Glb bd v0 s i ∧ (∀ t, LocS bd v0 s i t (f t)) ∧ Sums v0 i f l ∧ ∀ x ∈ l, Gives bd x.2.1 x.2.2

theorem sums_keep {v0 i : Int} {f : Nat → Option (SCall × SPc)} {l : List (Nat × SCall × Ans)} {t : Nat} {x : Option (SCall × SPc)} (h : Sums v0 i f l) (e : under x = under (f t)) : Sums v0 i (upd f t x) l := by
  obtain ⟨p, a, b, c⟩ := h
  refine ⟨p, a, fun u d => ?_, c⟩
  by_cases hu : u = t
  · subst hu; rw [upd_same, e]; exact b u d
  · rw [upd_other _ hu]; exact b u d
theorem sums_add {v0 i d : Int} {f : Nat → Option (SCall × SPc)} {l : List (Nat × SCall × Ans)} {t : Nat} {x : Option (SCall × SPc)} (h : Sums v0 i f l) (e : under (f t) = none) (e' : under x = some d) : Sums v0 (i + d) (upd f t x) l := by
  obtain ⟨p, a, b, c⟩ := h
  have nt : ∀ d, (t, d) ∉ p := fun d hd => by rw [b, e] at hd; cases hd
  refine ⟨(t, d) :: p, ?_, fun u d' => ?_, by simp only [tot]; omega⟩
  · simp only [List.map_cons, List.nodup_cons]; refine ⟨fun hm => ?_, a⟩
    obtain ⟨⟨_, d'⟩, hd, rfl⟩ := List.mem_map.1 hm; exact nt d' hd
  · by_cases hu : u = t
    · subst hu; rw [upd_same, e']; simp [nt, eq_comm]
    · rw [upd_other _ hu, ← b]; simp [hu]
theorem tot_take : ∀ {p : List (Nat × Int)} {t : Nat} {d : Int}, (p.map (·.1)).Nodup → (t, d) ∈ p → tot p = d + tot (p.filter (·.1 ≠ t))
  | (u, e) :: p, t, d, a, h => by
    simp only [List.map_cons, List.nodup_cons] at a
    rcases List.mem_cons.1 h with h | h
    · cases h
      have : p.filter (·.1 ≠ u) = p := List.filter_eq_self.2 fun x hx => by
        simp only [ne_eq, decide_not, Bool.not_eq_true', decide_eq_false_iff_not]; rintro rfl; exact a.1 (List.mem_map_of_mem hx)
      simp only [ne_eq, decide_not] at this
      simp [tot, List.filter_cons, this]
    · have ne : u ≠ t := by rintro rfl; exact a.1 (List.mem_map_of_mem (f := (·.1)) h)
      have := tot_take a.2 h
      simp only [tot, List.filter_cons, ne_eq, ne, not_false_eq_true, decide_true, ite_true] at this ⊢; omega
theorem sums_end {v0 i : Int} {f : Nat → Option (SCall × SPc)} {l : List (Nat × SCall × Ans)} {t : Nat} {c : SCall} {o : Ans} (h : Sums v0 i f l) (e : f t = some (c, .done o)) (z : under (f t) = none → permits c o = 0) (z' : ∀ d, under (f t) = some d → permits c o = d) : Sums v0 i (upd f t none) ((t, c, o) :: l) := by
  obtain ⟨p, a, b, s⟩ := h
  cases hu : under (f t) with
  | none =>
    refine ⟨p, a, fun u d => ?_, by simp only [balance, z hu]; omega⟩
    by_cases h : u = t
    · subst h; rw [upd_same, b, hu]; simp [under]
    · rw [upd_other _ h]; exact b u d
  | some d =>
    refine ⟨p.filter (·.1 ≠ t), ?_, fun u d' => ?_, ?_⟩
    · exact List.Sublist.nodup (List.filter_sublist.map _) a
    · by_cases h : u = t
      · subst h; rw [upd_same]; simp [under]
      · rw [upd_other _ h, ← b]; simp [h]
    · have := tot_take a ((b t d).2 hu); simp only [balance, z' d hu]; omega

/-- What a step of thread `t` leaves as it is for thread `u` -/
def Frame (s s' : SS) (i i' : Int) (u : Nat) : Prop := (s'.lock = some u ↔ s.lock = some u) ∧ (Mem u s' ↔ Mem u s) ∧ (s.lock = some u → i' = i ∧ s'.w.length = s.w.length ∧ (Asleep s' → Asleep s))
theorem holds_frame {s s' : SS} {i i' : Int} {u : Nat} {d : Int} (h : Frame s s' i i' u) (x : Holds s i u d) : Holds s' i' u d ∧ i' = i := by
  obtain ⟨a, b, c⟩ := h; obtain ⟨x, y, z⟩ := x; obtain ⟨rfl, e, k⟩ := c x
  exact ⟨⟨a.2 x, fun m => y (b.1 m), fun m => by rw [e]; exact z (k m)⟩, rfl⟩
theorem free_frame {s s' : SS} {i i' : Int} {u : Nat} (h : Frame s s' i i' u) (x : Free s u) : Free s' u := ⟨fun m => x.1 (h.1.1 m), fun m => x.2 (h.2.1.1 m)⟩
theorem locs_frame {bd : Bool} {v0 : Int} {s s' : SS} {i i' : Int} {u : Nat} {p : Option (SCall × SPc)} (h : Frame s s' i i' u) (x : LocS bd v0 s i u p) : LocS bd v0 s' i' u p := by
  have H := fun d => holds_frame (d := d) h; have F := free_frame h
  rcases p with _ | ⟨_ | _, p⟩
  · exact F x
  · cases p <;> simp only [LocS] at x ⊢ <;> try exact x.elim
    case w b k k2 st =>
      obtain ⟨a, b, c, x⟩ := x; refine ⟨a, b, c, ?_⟩
      rcases x with ⟨x, z⟩ | ⟨x, z⟩
      · obtain ⟨y, rfl⟩ := H _ x; exact .inl ⟨y, z⟩
      · exact .inr ⟨fun m => x (h.1.1 m), h.2.1.2 z⟩
    all_goals grind
  · cases p <;> simp only [LocS] at x ⊢ <;> try exact x.elim
    all_goals grind

/-! ### One step -/

theorem isIn_some {t : Nat} {g : Bool} : ∀ {l : List (Nat × Bool)}, isIn t l = some g → (t, g) ∈ l
  | [], h => by simp [isIn] at h
  | (u, e) :: l, h => by
    by_cases hu : u = t
    · subst hu; simp [isIn] at h; simp [h]
    · have : isIn t l = some g := by simpa [isIn, hu] using h
      exact List.mem_cons_of_mem _ (isIn_some this)
theorem isIn_none {t : Nat} {l : List (Nat × Bool)} (h : isIn t l = none) (g : Bool) : (t, g) ∉ l := by
  intro m; simp only [isIn, Option.map_eq_none_iff, List.find?_eq_none] at h; simpa using h _ m
theorem mem_out {t u : Nat} {g : Bool} {l : List (Nat × Bool)} : (u, g) ∈ out t l ↔ (u, g) ∈ l ∧ u ≠ t := by simp [out]
theorem frame_same {s s' : SS} {i : Int} {u : Nat} (a : s'.lock = s.lock) (b : s'.q = s.q) (c : s'.w = s.w) : Frame s s' i i u := by
  unfold Frame Mem Asleep; rw [a, b, c]; exact ⟨Iff.rfl, Iff.rfl, fun _ => ⟨rfl, rfl, id⟩⟩
/-- For a step after which thread `t` has the lock, or before which it had it -/
theorem frame_lock {s s' : SS} {i i' : Int} {t u : Nat} (h : u ≠ t) (a : s.lock = none ∨ s.lock = some t) (a' : s'.lock = none ∨ s'.lock = some t) (m : Mem u s' ↔ Mem u s) : Frame s s' i i' u := by
  have n : s.lock ≠ some u := by rcases a with a | a <;> rw [a] <;> simp [Ne.symm h]
  have n' : s'.lock ≠ some u := by rcases a' with a | a <;> rw [a] <;> simp [Ne.symm h]
  exact ⟨by simp [n, n'], m, fun x => absurd x n⟩
theorem nodup_out {t : Nat} {q w : List (Nat × Bool)} (h : ((q ++ w).map (·.1)).Nodup) : ((out t q ++ w).map (·.1)).Nodup ∧ ((q ++ out t w).map (·.1)).Nodup :=
  ⟨((List.filter_sublist.append_right _).map _).nodup h, ((List.filter_sublist.append_left _).map _).nodup h⟩
theorem len_out : ∀ {l : List (Nat × Bool)} {t : Nat} {g : Bool}, (l.map (·.1)).Nodup → (t, g) ∈ l → l.length = (out t l).length + 1
  | (u, e) :: l, t, g, a, h => by
    simp only [List.map_cons, List.nodup_cons] at a
    rcases List.mem_cons.1 h with h | h
    · cases h
      have : out u l = l := List.filter_eq_self.2 fun x hx => by
        simp only [ne_eq, decide_not, Bool.not_eq_true', decide_eq_false_iff_not]; rintro rfl; exact a.1 (List.mem_map_of_mem hx)
      unfold out at this ⊢; simp only [ne_eq, decide_not] at this; simp [List.filter_cons, this]
    · have ne : u ≠ t := by rintro rfl; exact a.1 (List.mem_map_of_mem (f := (·.1)) h)
      have := len_out a.2 h
      unfold out at this ⊢; simp only [List.filter_cons, ne_eq, ne, not_false_eq_true, decide_true, ite_true, List.length_cons] at this ⊢; omega
/-- One step of the call of thread `t` -/
def Step (bd : Bool) (v0 : Int) (s s' : SS) (i : Int) (t : Nat) (c : SCall) (p : SPc) (o : Option Ans) : Prop :=
  ∃ p' i', (o = none ∧ p' = p ∨ ∃ v, o = some (.ok v) ∧ p' = snext bd t p v) ∧ Glb bd v0 s' i' ∧ LocS bd v0 s' i' t (some (c, p')) ∧ (∀ u, u ≠ t → Frame s s' i i' u) ∧
    (i' = i ∧ under (some (c, p')) = under (some (c, p)) ∨ ∃ d, i' = i + d ∧ under (some (c, p)) = none ∧ under (some (c, p')) = some d)
section
variable {bd : Bool} {v0 : Int} {s : SS} {i : Int} {t : Nat} {c : SCall} {p : SPc}
theorem step_read {v : V} (G : Glb bd v0 s i) (h : LocS bd v0 s i t (some (c, snext bd t p v))) (e : under (some (c, snext bd t p v)) = under (some (c, p))) : Step bd v0 s s i t c p (some (.ok v)) :=
  ⟨_, i, .inr ⟨v, rfl, rfl⟩, G, h, fun u _ => frame_same rfl rfl rfl, .inl ⟨rfl, e⟩⟩
theorem step_enter {v : V} (G : Glb bd v0 s i) (l : s.lock = none) (h : Holds { s with lock := some t } i t 0 → LocS bd v0 { s with lock := some t } i t (some (c, snext bd t p v))) (f : Free s t) (e : under (some (c, snext bd t p v)) = under (some (c, p))) : Step bd v0 s { s with lock := some t } i t c p (some (.ok v)) := by
  obtain ⟨a, b, k, d, n, z⟩ := G
  exact ⟨_, i, .inr ⟨v, rfl, rfl⟩, ⟨a, b, k, d, n, by simp⟩, h ⟨rfl, f.2, by have := z l; simpa [Asleep] using this⟩, fun u hu => frame_lock hu (.inl l) (.inr rfl) Iff.rfl, .inl ⟨rfl, e⟩⟩
theorem step_exit {v : V} (G : Glb bd v0 s i) (l : Holds s i t 0) (h : Free { s with lock := none } t → LocS bd v0 { s with lock := none } i t (some (c, snext bd t p v))) (e : under (some (c, snext bd t p v)) = under (some (c, p))) : Step bd v0 s { s with lock := none } i t c p (some (.ok v)) := by
  obtain ⟨a, b, k, d, n, z⟩ := G; obtain ⟨x, y, w⟩ := l
  exact ⟨_, i, .inr ⟨v, rfl, rfl⟩, ⟨a, b, k, d, n, fun _ => by simpa [Asleep] using w⟩, h ⟨by simp, y⟩, fun u hu => frame_lock hu (.inr x) (.inl rfl) Iff.rfl, .inl ⟨rfl, e⟩⟩
theorem step_wait {w : Wait} {b k k2 : V} {st : V × V} {o : Option Ans} {s' : SS} (G : Glb bd v0 s i) (L : LocS bd v0 s i t (some (.acquire w, .w b k k2 st))) (hx : (o, s') ∈ waitE t (some st.1) s) : Step bd v0 s s' i t (.acquire w) (.w b k k2 st) o := by
  obtain ⟨a, b', k0, d, n, z⟩ := G; obtain ⟨hb, wt, lm, L⟩ := L
  have res : ∀ {s' : SS} {g : Bool}, s.lock = none → s'.lock = some t → s'.value = s.value → s'.init = s.init → ((s'.q ++ s'.w).map (·.1)).Nodup → ¬ Mem t s' → (∀ u, u ≠ t → (Mem u s' ↔ Mem u s)) → (Asleep s' → i ≤ s'.w.length + 1) → Step bd v0 s s' i t (.acquire w) (.w b k k2 st) (some (.ok (boolV g))) := by
    intro s' g h1 h2 h3 h4 h5 h6 h7 h8
    exact ⟨_, i, .inr ⟨_, rfl, rfl⟩, ⟨h3 ▸ a, h4 ▸ b', k0, d, h5, by simp [h2]⟩, ⟨hb, lm, h2, h6, h8⟩, fun u hu => frame_lock hu (.inl h1) (.inr h2) (h7 u hu), .inl ⟨rfl, rfl⟩⟩
  unfold waitE at hx
  cases hq : isIn t s.q with
  | some g =>
    have mq := isIn_some hq
    have L' : s.lock ≠ some t := by rcases L with ⟨⟨_, m, _⟩, _⟩ | ⟨m, _⟩; exact absurd (.inl ⟨g, mq⟩) m; exact m
    rw [hq] at hx; simp only [List.mem_append] at hx
    rcases hx with hx | hx
    · split at hx
      · simp only [List.mem_singleton, Prod.mk.injEq] at hx; obtain ⟨rfl, rfl⟩ := hx
        have ks : (s.q.map fun x => if x.1 = t then (t, true) else x).map (·.1) = s.q.map (·.1) := by
          rw [List.map_map]; refine List.map_congr_left fun x _ => ?_; simp only [Function.comp]; split <;> simp_all
        have mm : ∀ u, Mem u { s with q := s.q.map fun x => if x.1 = t then (t, true) else x } ↔ Mem u s := by
          intro u; have : (∃ g, (u, g) ∈ s.q.map fun x => if x.1 = t then (t, true) else x) ↔ ∃ g, (u, g) ∈ s.q := by
            have e : ∀ l : List (Nat × Bool), (∃ g, (u, g) ∈ l) ↔ u ∈ l.map (·.1) := by intro l; simp
            rw [e, e, ks]
          unfold Mem; simp only [this]
        have sl : Asleep { s with q := s.q.map fun x => if x.1 = t then (t, true) else x } → Asleep s := by
          rintro ⟨u, hu⟩; obtain ⟨⟨u', g'⟩, m, e⟩ := List.mem_map.1 hu
          simp only at e; split at e
          · simp at e
          · cases e; exact ⟨u, m⟩
        refine ⟨_, i, .inl ⟨rfl, rfl⟩, ⟨a, b', k0, d, ?_, fun l h => z l (sl h)⟩, ⟨hb, wt, lm, .inr ⟨L', (mm t).2 (.inl ⟨g, mq⟩)⟩⟩, fun u _ => ⟨Iff.rfl, mm u, fun _ => ⟨rfl, rfl, sl⟩⟩, .inl ⟨rfl, rfl⟩⟩
        rw [List.map_append, ks, ← List.map_append]; exact n
      · simp at hx
    · split at hx
      · rename_i hl
        simp only [List.mem_singleton, Prod.mk.injEq] at hx; obtain ⟨rfl, rfl⟩ := hx
        have nw : ∀ g, (t, g) ∉ s.w := by
          intro g' m; rw [List.map_append, List.nodup_append] at n
          exact n.2.2 _ (List.mem_map_of_mem mq) _ (List.mem_map_of_mem m) rfl
        refine res hl.2 rfl rfl rfl (nodup_out n).1 ?_ ?_ ?_
        · simp [Mem, mem_out, nw]
        · intro u hu; simp [Mem, mem_out, hu]
        · rintro ⟨u, hu⟩; have := z hl.2 ⟨u, (mem_out.1 hu).1⟩; simp only; omega
      · simp at hx
  | none =>
    rw [hq] at hx
    cases hw : isIn t s.w with
    | some g =>
      have mw := isIn_some hw
      rw [hw] at hx; simp only at hx; split at hx
      · rename_i hl
        simp only [List.mem_singleton, Prod.mk.injEq] at hx; obtain ⟨rfl, rfl⟩ := hx
        refine res hl rfl rfl rfl (nodup_out n).2 ?_ ?_ ?_
        · simp [Mem, mem_out, isIn_none hq]
        · intro u hu; simp [Mem, mem_out, hu]
        · intro h; have := z hl h
          have nd : (s.w.map (·.1)).Nodup := by rw [List.map_append, List.nodup_append] at n; exact n.2.1
          have := len_out nd mw; simp only; omega
      · simp at hx
    | none =>
      rw [hw] at hx; simp only [List.mem_singleton, Prod.mk.injEq] at hx; obtain ⟨rfl, rfl⟩ := hx
      rcases L with ⟨⟨l, m, x⟩, i0⟩ | ⟨_, m⟩
      · have mm : ∀ u, Mem u { s with lock := none, q := s.q ++ [(t, false)] } ↔ Mem u s ∨ u = t := by
          intro u; simp only [Mem, List.mem_append, List.mem_singleton, Prod.mk.injEq]
          constructor
          · rintro (⟨g, h | ⟨rfl, _⟩⟩ | h)
            · exact .inl (.inl ⟨g, h⟩)
            · exact .inr rfl
            · exact .inl (.inr h)
          · rintro ((⟨g, h⟩ | h) | rfl)
            · exact .inl ⟨g, .inl h⟩
            · exact .inr h
            · exact .inl ⟨false, .inr ⟨rfl, rfl⟩⟩
        refine ⟨_, i, .inl ⟨rfl, rfl⟩, ⟨a, b', k0, d, ?_, fun _ _ => by simp only; omega⟩, ⟨hb, wt, lm, .inr ⟨by simp, (mm t).2 (.inr rfl)⟩⟩, fun u hu => frame_lock hu (.inr l) (.inl rfl) (by rw [mm]; simp [hu]), .inl ⟨rfl, rfl⟩⟩
        have hp : ((s.q ++ [(t, false)] ++ s.w).map (·.1)).Perm (t :: (s.q ++ s.w).map (·.1)) := by
          simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc, List.singleton_append]; exact List.perm_middle
        rw [hp.nodup_iff, List.nodup_cons]; refine ⟨fun h => m ?_, n⟩
        obtain ⟨⟨_, g⟩, hm, rfl⟩ := List.mem_map.1 h
        rcases List.mem_append.1 hm with hm | hm
        · exact .inl ⟨g, hm⟩
        · exact .inr ⟨g, hm⟩
      · rcases m with ⟨g, m⟩ | ⟨g, m⟩
        · exact absurd m (isIn_none hq g)
        · exact absurd m (isIn_none hw g)
theorem step_notify {n : Int} {k k2 v : V} (G : Glb bd v0 s i) (L : LocS bd v0 s i t (some (.release n, .r5 (.int n) k k2))) :
    Step bd v0 s { s with q := s.q.drop n.toNat, w := s.w ++ s.q.take n.toNat } i t (.release n) (.r5 (.int n) k k2) (some (.ok v)) := by
  obtain ⟨a, b, k0, d, nd, z⟩ := G; obtain ⟨_, n1, l, m, x⟩ := L
  have mm : ∀ u, Mem u { s with q := s.q.drop n.toNat, w := s.w ++ s.q.take n.toNat } ↔ Mem u s := by
    intro u; have : ∀ g, (u, g) ∈ s.q ↔ (u, g) ∈ s.q.take n.toNat ∨ (u, g) ∈ s.q.drop n.toNat := fun g => by rw [← List.mem_append, List.take_append_drop]
    simp only [Mem, List.mem_append, this]; grind
  have hx : Asleep { s with q := s.q.drop n.toNat, w := s.w ++ s.q.take n.toNat } → i ≤ (s.w ++ s.q.take n.toNat).length + 0 := by
    rintro ⟨u, hu⟩; have := x ⟨u, List.mem_of_mem_drop hu⟩
    have hl : n.toNat < s.q.length := by have := List.length_pos_of_mem hu; simp only [List.length_drop] at this; omega
    simp only [List.length_append, List.length_take]; omega
  refine ⟨_, i, .inr ⟨v, rfl, rfl⟩, ⟨a, b, k0, d, ?_, by simp [l]⟩, ⟨rfl, n1, l, fun h => m ((mm t).1 h), hx⟩, fun u hu => frame_lock hu (.inr l) (.inr l) (mm u), .inl ⟨rfl, rfl⟩⟩
  have hp : ((s.q.drop n.toNat ++ (s.w ++ s.q.take n.toNat)).map (·.1)).Perm ((s.q ++ s.w).map (·.1)) := by
    refine List.Perm.map _ ?_
    calc s.q.drop n.toNat ++ (s.w ++ s.q.take n.toNat) |>.Perm (s.q.take n.toNat ++ (s.q.drop n.toNat ++ s.w)) := by rw [← List.append_assoc]; exact List.perm_append_comm
      _ = s.q ++ s.w := by rw [← List.append_assoc, List.take_append_drop]
  exact hp.nodup_iff.2 nd
/-- `self._value = i + d` with the lock -/
theorem step_set {d e e' : Int} {v : V} (G : Glb bd v0 s i) (H : Holds s i t e) (h0 : 0 ≤ i + d) (h1 : bd = true → i + d ≤ v0) (he : e + d ≤ e') (h : Holds { s with value := .int (i + d) } (i + d) t e' → LocS bd v0 { s with value := .int (i + d) } (i + d) t (some (c, snext bd t p v)))
    (u0 : under (some (c, p)) = none) (u1 : under (some (c, snext bd t p v)) = some d) : Step bd v0 s { s with value := .int (i + d) } i t c p (some (.ok v)) := by
  obtain ⟨a, b, k0, d', nd, z⟩ := G; obtain ⟨l, m, x⟩ := H
  exact ⟨_, i + d, .inr ⟨v, rfl, rfl⟩, ⟨rfl, b, h0, h1, nd, by simp [l]⟩, h ⟨l, m, fun h => by have := x h; simp only; omega⟩, fun u hu => frame_lock hu (.inr l) (.inr l) Iff.rfl, .inr ⟨d, rfl, u0, u1⟩⟩
theorem one {o o' : Option Ans} {s s' : SS} (h : (o, s') ∈ [(o', s)]) : o = o' ∧ s' = s := by simpa using h
theorem step_all {q : Req} {o : Option Ans} {s' : SS} (G : Glb bd v0 s i) (L : LocS bd v0 s i t (some (c, p))) (hq : sview p = .inl q) (hx : (o, s') ∈ sexec t q s) : Step bd v0 s s' i t c p o := by
  have G' := G; obtain ⟨gv, gi, g0, gb, _, _⟩ := G'
  have weak : ∀ {d d'}, d ≤ d' → Holds s i t d → Holds s i t d' := fun h x => ⟨x.1, x.2.1, fun a => by have := x.2.2 a; omega⟩
  cases c with
  | acquire w =>
    cases p <;> simp only [LocS] at L <;> try exact L.elim
    all_goals simp only [sview, Sum.inl.injEq, reduceCtorEq] at hq
    all_goals subst hq
    case a0 b tm => obtain ⟨rfl, rfl⟩ := one hx; exact step_read G L rfl
    case a1 b tm k =>
      simp only [sexec, ite_true] at hx; split at hx
      · obtain ⟨rfl, rfl⟩ := one hx; rename_i l; obtain ⟨hb, rfl, f⟩ := L
        refine step_enter G l (fun h => ⟨hb, by cases w <;> simp [Lim, Wait.limit, noneV], h.1, h.2.1, fun a => by have := h.2.2 a; omega⟩) f rfl
      · simp at hx
    case l b k st =>
      obtain ⟨rfl, rfl⟩ := one hx; obtain ⟨hb, lm, h⟩ := L
      simp only [ite_true, gv]
      have e : ∀ v, under (some (.acquire w, snext bd t (.l b k st) v)) = none := by intro v; simp only [snext]; repeat' split <;> try rfl
      refine step_read G ?_ (e _)
      by_cases z : i = 0
      · subst z; have h' : Holds _ 0 t 0 := ⟨h.1, h.2.1, fun _ => by omega⟩
        cases w <;> simp only [Lim] at lm
        · simp [snext, hb, Wait.blocking, lm, noneV, LocS, h', Lim]
        · simp [snext, hb, Wait.blocking, LocS, h']
        · obtain ⟨⟨m, hm⟩, y | ⟨m', y⟩⟩ := lm <;> simp [snext, hb, Wait.blocking, hm, y, noneV, LocS, h', int_none]
      · simp only [snext, V.int.injEq, z, ite_false, LocS]; exact ⟨h, by omega⟩
    case t1 b k tm =>
      obtain ⟨rfl, rfl⟩ := one hx; obtain ⟨hb, w1, w2, ⟨m, rfl⟩, h, z⟩ := L
      have H : Holds { s with k := s.k + 1 } i t 0 := h
      refine ⟨_, i, .inr ⟨_, rfl, rfl⟩, G, ?_, fun u _ => frame_same rfl rfl rfl, .inl ⟨rfl, rfl⟩⟩
      simp only [snext, add_int, orE, LocS]; refine ⟨hb, w2, ?_, H, z⟩
      cases w <;> simp_all [Lim]
    case t2 b k et =>
      obtain ⟨rfl, rfl⟩ := one hx; obtain ⟨hb, w1, w2, ⟨m, rfl⟩, h, z⟩ := L
      have H : Holds { s with k := s.k + 1 } i t 0 := h
      refine ⟨_, i, .inr ⟨_, rfl, rfl⟩, G, ?_, fun u _ => frame_same rfl rfl rfl, .inl ⟨rfl, ?_⟩⟩
      · simp only [snext, sub_int, le_int, orE, truth_bool]; split
        · exact ⟨H, .inr ⟨rfl, w1⟩⟩
        · refine ⟨hb, w2, ?_, H, z⟩; cases w <;> simp_all [Lim]
      · simp only [snext, sub_int, le_int, orE, truth_bool]; split <;> rfl
    case c b k st =>
      obtain ⟨rfl, rfl⟩ := one hx; obtain ⟨hb, w2, lm, h, z⟩ := L
      exact step_read G ⟨hb, w2, lm, .inl ⟨h, z⟩⟩ rfl
    case w b k k2 st => exact step_wait G L (by simpa [sexec] using hx)
    case v1 k =>
      obtain ⟨rfl, rfl⟩ := one hx; obtain ⟨h, z⟩ := L
      simp only [ite_true, gv]; exact step_read G ⟨h, z, rfl⟩ rfl
    case v2 k c =>
      obtain ⟨rfl, rfl⟩ := one hx; obtain ⟨h, z, rfl⟩ := L
      exact step_set (d := -1) (e' := 0) G h (by omega) (fun b => by have := gb b; omega) (by omega) (fun h => ⟨h, .inl rfl⟩) rfl rfl
    case x k r =>
      obtain ⟨rfl, rfl⟩ := one (by simpa [sexec] using hx); obtain ⟨h, z⟩ := L
      refine step_exit G h (fun f => ⟨f, ?_⟩) rfl
      rcases z with rfl | ⟨rfl, z⟩
      · exact .inl rfl
      · exact .inr ⟨rfl, z⟩
  | release n =>
    cases p <;> simp only [LocS] at L <;> try exact L.elim
    all_goals simp only [sview, Sum.inl.injEq, reduceCtorEq] at hq
    all_goals subst hq
    case r0 m => obtain ⟨rfl, rfl⟩ := one hx; exact step_read G L rfl
    case r1 m k =>
      simp only [sexec, ite_true] at hx; split at hx
      · obtain ⟨rfl, rfl⟩ := one hx; rename_i l; obtain ⟨hm, n1, f⟩ := L
        cases bd
        · exact step_enter G l (fun h => ⟨hm, n1, by simp, h⟩) f rfl
        · exact step_enter G l (fun h => ⟨hm, n1, rfl, h⟩) f rfl
      · simp at hx
    case b2 m k =>
      obtain ⟨rfl, rfl⟩ := one hx; obtain ⟨rfl, n1, hb, h⟩ := L
      simp only [ite_true, gv]; exact step_read G ⟨rfl, n1, hb, rfl, h⟩ rfl
    case b3 m k v =>
      obtain ⟨rfl, rfl⟩ := one hx; obtain ⟨rfl, n1, hb, rfl, h⟩ := L
      simp only [String.reduceEq, ite_true, ite_false, gi]
      refine step_read G ?_ ?_
      · simp only [snext, lt_int, orE, truth_bool, decide_eq_true_eq]; split
        · exact ⟨hb, rfl, n1, h⟩
        · exact ⟨rfl, n1, fun _ => by omega, h⟩
      · simp only [snext, lt_int, orE, truth_bool]; split <;> rfl
    case r2 m k =>
      obtain ⟨rfl, rfl⟩ := one hx; obtain ⟨rfl, n1, hb, h⟩ := L
      simp only [ite_true, gv]; exact step_read G ⟨rfl, n1, hb, rfl, h⟩ rfl
    case r3 m k c =>
      obtain ⟨rfl, rfl⟩ := one hx; obtain ⟨rfl, n1, hb, rfl, h⟩ := L
      exact step_set (d := n) (e' := n) G h (by omega) hb (by omega) (fun h => ⟨rfl, n1, h⟩) rfl rfl
    case r4 m k => obtain ⟨rfl, rfl⟩ := one hx; exact step_read G L rfl
    case r5 m k k2 =>
      obtain ⟨rfl, _⟩ := id L
      obtain ⟨rfl, rfl⟩ := one (by simpa [sexec] using hx); exact step_notify G L
    case x k r =>
      obtain ⟨rfl, rfl⟩ := one (by simpa [sexec] using hx); obtain ⟨rfl, n1, h⟩ := L
      exact step_exit G h (fun f => ⟨f, by simp [Gives, Int.not_lt.2 n1]⟩) rfl
    case xe k e =>
      obtain ⟨rfl, rfl⟩ := one (by simpa [sexec] using hx); obtain ⟨hb, rfl, n1, h⟩ := L
      exact step_exit G h (fun f => ⟨f, by simp [Gives, Int.not_lt.2 n1, hb]⟩) rfl
end

theorem sinv' {bd : Bool} {v : Int} {times : Nat → Int} {g : G SS SCall} (h0 : 0 ≤ v) (hr : Reach (ssys (fun k W => semaphoreAcquire W k) (srel bd)) { value := .int v, init := .int v, times := times } g) :
    ∃ f, SInv bd v g.s f g.log ∧ Runs (smach bd) g f := by
  refine reach_inv' (slink bd) (SInv bd v) ?_ ?_ ?_ ?_ hr
  · refine ⟨v, ⟨rfl, rfl, h0, fun _ => Int.le_refl _, by simp, by simp [Asleep]⟩, fun t => by simp [LocS, Free, Mem], ⟨[], by simp, by simp [under], by simp [balance, tot]⟩, by simp⟩
  · rintro s f l t c ⟨i, G, L, S, O⟩ ft
    have me := L t; rw [ft] at me
    refine ⟨i, G, fun u => ?_, sums_keep S ?_, O⟩
    · by_cases hu : u = t
      · subst hu; rw [upd_same]; cases c with
        | acquire w => exact ⟨rfl, rfl, me⟩
        | release n =>
          simp only [smach, sinit]; split
          · rename_i hn; exact ⟨me, by simp [Gives, hn]⟩
          · exact ⟨rfl, by omega, me⟩
      · rw [upd_other _ hu]; exact L u
    · rw [ft]; cases c with
      | acquire w => rfl
      | release n => simp only [smach, sinit]; split <;> rfl
  · rintro s f l t c p q o s' ⟨i, G, L, S, O⟩ ft hq hx
    have me := L t; rw [ft] at me
    obtain ⟨p', i', hp, G', L', F, U⟩ := step_all G me hq hx
    have S' : Sums v i' (upd f t (some (c, p'))) l := by
      rcases U with ⟨rfl, e⟩ | ⟨d, rfl, e, e'⟩
      · exact sums_keep S (by rw [ft]; exact e)
      · exact sums_add S (by rw [ft]; exact e) e'
    have all : SInv bd v s' (upd f t (some (c, p'))) l := by
      refine ⟨i', G', fun u => ?_, S', O⟩
      by_cases hu : u = t
      · subst hu; rw [upd_same]; exact L'
      · rw [upd_other _ hu]; exact locs_frame (F u hu) (L u)
    rcases hp with ⟨rfl, rfl⟩ | ⟨v, rfl, rfl⟩
    · have : upd f t (some (c, p')) = f := by funext u; by_cases hu : u = t
                                              · subst hu; rw [upd_same, ft]
                                              · rw [upd_other _ hu]
      rw [this] at all; exact all
    · exact all
  · rintro s f l t c p o ⟨i, G, L, S, O⟩ ft hq
    have me := L t; rw [ft] at me
    have hp : p = .done o := by simp only [smach] at hq; cases p <;> simp [sview] at hq; rw [hq]
    subst hp
    have me' : Free s t ∧ Gives bd c o := by cases c <;> exact me
    refine ⟨i, G, fun u => ?_, sums_end S ft ?_ ?_, fun x hx => ?_⟩
    · by_cases hu : u = t
      · subst hu; rw [upd_same]; exact me'.1
      · rw [upd_other _ hu]; exact L u
    · rw [ft]; intro h; cases c <;> cases o <;> simp_all [under, permits]
    · rw [ft]; intro d h; cases c <;> cases o <;> simp_all [under, permits]
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact me'.2
      · exact O x hx
theorem sinv {bd : Bool} {v : Int} {times : Nat → Int} {g : G SS SCall} (h0 : 0 ≤ v) (hr : Reach (ssys (fun k W => semaphoreAcquire W k) (srel bd)) { value := .int v, init := .int v, times := times } g) :
    ∃ f, SInv bd v g.s f g.log ∧ ∀ t, (f t).map (·.1) = (g.run t).map (·.1) := by
  obtain ⟨f, i, r⟩ := sinv' h0 hr
  exact ⟨f, i, r.weak⟩
theorem semLaw (bd : Bool) : SemLawOf bd (fun k W => semaphoreAcquire W k) (srel bd) := by
  intro v times g h0 hr
  obtain ⟨f, ⟨i, G, L, S, O⟩, fg⟩ := sinv h0 hr
  obtain ⟨gv, gi, g0, gb, _, z⟩ := G; obtain ⟨p, _, hp, e⟩ := S
  refine ⟨i, gv, g0, gb, fun hn => ?_, fun hn => ?_, z, O⟩
  · have : ∀ p : List (Nat × Int), (∀ x ∈ p, x.2 = -1) → tot p ≤ 0 := by
      intro p; induction p with
      | nil => intro _; simp [tot]
      | cons x p ih => intro h; have := ih fun y hy => h y (List.mem_cons_of_mem _ hy); have := h x List.mem_cons_self; simp only [tot]; omega
    have := this p fun ⟨t, d⟩ hd => by
      have hu := (hp t d).1 hd; have fr := fg t
      rcases hf : f t with _ | ⟨_ | n, q⟩
      · rw [hf] at hu; simp [under] at hu
      · rw [hf] at hu; simp only [under] at hu; split at hu <;> simp_all <;> split at hu <;> simp_all
      · rw [hf] at fr; rcases hg : g.run t with _ | ⟨c, h⟩
        · rw [hg] at fr; simp at fr
        · rw [hg] at fr; simp at fr; subst fr; exact absurd hg (hn t n h)
    omega
  · have hf : ∀ t, f t = none := fun t => by have := fg t; rw [hn t] at this; simpa using this
    have lf : ∀ t, Free g.s t := fun t => by have := L t; rw [hf t] at this; exact this
    have pn : p = [] := List.eq_nil_iff_forall_not_mem.2 fun ⟨t, d⟩ h => by have := (hp t d).1 h; rw [hf t] at this; simp [under] at this
    refine ⟨by rw [e, pn]; simp [tot], ?_, ?_, ?_⟩
    · cases h : g.s.lock with | none => rfl | some t => exact absurd h (lf t).1
    · exact List.eq_nil_iff_forall_not_mem.2 fun ⟨t, d⟩ h => (lf t).2 (.inl ⟨d, h⟩)
    · exact List.eq_nil_iff_forall_not_mem.2 fun ⟨t, d⟩ h => (lf t).2 (.inr ⟨d, h⟩)
theorem semaphoreLaw_proven : SemaphoreLaw := semLaw false
theorem boundedSemaphoreLaw_proven : BoundedSemaphoreLaw := semLaw true

/-! ### Wrong bodies -/

def s0 (v : Int) : SS := { value := .int v, init := .int v, times := fun _ => 0 }
/-- `notify()` for `notify(n)`: two permits come and one of the two threads sleeps on. -/
theorem semaphore_w1_refuted : ¬ SemLawOf false (fun k W => semaphoreAcquire W k) fun W => semaphoreRelease_w1 W := fun law => by
  obtain ⟨g, ⟨i, hi, _, _, _, _, h, _⟩, v⟩ := law_at (law 0 (fun _ => 0) · (by omega)) ([(0, .start (.acquire .forever))] ++ goes 0 5 ++ [(1, .start (.acquire .forever))] ++ goes 1 5 ++ [(2, .start (.release 2))] ++ goes 2 7)
    (fun g => decide (g.s.value = .int 2 ∧ g.s.lock = none ∧ g.s.q = [(1, false)] ∧ g.s.w = [(0, false)])) (a := true) (by decide +kernel)
  replace v := of_decide_eq_true v
  have := h v.2.1 ⟨1, by simp [v]⟩
  rw [v.1] at hi; cases hi; rw [v.2.2.2] at this; simp at this
/-- `acquire` without `self._value -= 1`: two threads get the one permit. -/
theorem semaphore_w2_refuted : ¬ SemLawOf false (fun k W => semaphoreAcquire_w1 W k) fun W => semaphoreRelease W := fun law => by
  obtain ⟨g, ⟨i, _, _, _, h, _⟩, v, n⟩ := law_at' (law 1 (fun _ => 0) · (by omega)) ([(0, .start (.acquire .forever))] ++ goes 0 5 ++ [(1, .start (.acquire .forever))] ++ goes 1 5)
    (fun g => decide (balance g.log = -2 ∧ (g.run 0).isNone = true ∧ (g.run 1).isNone = true)) (a := true) (by decide +kernel)
  replace v := of_decide_eq_true v
  refine absurd (h fun t m x hx => ?_) (by omega)
  · by_cases h0 : t = 0
    · subst h0; rw [Option.isNone_iff_eq_none.1 v.2.1] at hx; cases hx
    · by_cases h1 : t = 1
      · subst h1; rw [Option.isNone_iff_eq_none.1 v.2.2] at hx; cases hx
      · rw [n t (by simp [goes, h0, h1])] at hx; cases hx
/-- `if self._value >= self._initial_value`: `release(2)` after one `acquire` goes over the first value. -/
theorem boundedSemaphore_w1_refuted : ¬ SemLawOf true (fun k W => semaphoreAcquire W k) fun W => boundedSemaphoreRelease_w1 W := fun law => by
  obtain ⟨g, ⟨i, hi, _, h, _⟩, v⟩ := law_at (law 1 (fun _ => 0) · (by omega)) ([(0, .start (.acquire .forever))] ++ goes 0 7 ++ [(1, .start (.release 2))] ++ goes 1 8)
    (fun g => g.s.value) (a := .int 2) (by decide +kernel)
  rw [v] at hi; cases hi; have := h rfl; omega
end PyLean.CoreLibs.ThreadMod
