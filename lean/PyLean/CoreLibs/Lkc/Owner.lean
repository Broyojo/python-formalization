import PyLean.CoreLibs.Lkc.Threads

/-! What stays true in every step of the threads, and the laws that come from it. -/

namespace PyLean.CoreLibs.Lkc

def Pc.onLot : Pc → Bool
  | uclock _ _ | ustore _ _ | uwake _ => true
  | _ => false
def Pc.tries : Pc → Bool
  | dead _ | load _ | cas _ _ => true
  | _ => false
theorem upd_same (f : Nat → T) (t : Nat) (x : T) : upd f t x t = x := by simp [upd]
theorem upd_other (f : Nat → T) {t u : Nat} (x : T) (h : u ≠ t) : upd f t x u = f u := by simp [upd, h]
theorem tries_iff (g : G) (t : Nat) : Trying g t ↔ (∃ p, g.th t = .at p ∧ p.tries = true) ∨ ∃ u, g.th u = .at (.uwake (some false)) ∧ g.lot = some (u, some t) := by
  unfold Trying
  constructor
  · rintro (⟨l, h | h | ⟨v, h⟩⟩ | h)
    · exact .inl ⟨_, h, rfl⟩
    · exact .inl ⟨_, h, rfl⟩
    · exact .inl ⟨_, h, rfl⟩
    · exact .inr h
  · rintro (⟨p, h, k⟩ | h)
    · left
      cases p <;> simp [Pc.tries] at k
      · rename_i v l; exact ⟨l, .inr (.inr ⟨v, h⟩)⟩
      · rename_i l; exact ⟨l, .inl h⟩
      · rename_i l; exact ⟨l, .inr (.inl h)⟩
    · exact .inr h
theorem lot_at {g : G} {h : Option Nat} (i : Inv g h) {t : Nat} {p : Pc} (k : g.th t = .at p) (o : p.onLot = true) : ∃ w, g.lot = some (t, w) := by
  apply i.lot
  cases p <;> simp [Pc.onLot] at o
  · exact .inl ⟨_, _, k⟩
  · exact .inr (.inl ⟨_, _, k⟩)
  · exact .inr (.inr ⟨_, k⟩)

theorem busy_iff (p : Pc) : ((∃ f b, p = .uclock f b) ∨ (∃ v b, p = .ustore v b) ∨ ∃ b, p = .uwake b) ↔ p.onLot = true := by
  cases p <;> simp [Pc.onLot]
/-- The parts busy and back of Inv, for the threads f -/
def Kept (g : G) (f : Nat → T) : Prop :=
  (∀ t w, g.lot = some (t, w) → ∃ p, f t = .at p ∧ ((∃ f b, p = .uclock f b) ∨ (∃ v b, p = .ustore v b) ∨ ∃ b, p = .uwake b)) ∧ ∀ w l, f w = .called l → ∃ t, g.lot = some (t, some w)
/-- Threads at places without the lock of the queue can change, for who has that lock and who was taken out of the queue. -/
theorem keeps {g : G} {h : Option Nat} (i : Inv g h) (f : Nat → T) (on : ∀ u p, p.onLot = true → g.th u = .at p → f u = .at p) (ca : ∀ u l, f u = .called l → g.th u = .called l) :
    Kept g f := by
  constructor
  · intro t w z
    obtain ⟨p, a, b⟩ := i.busy t w z
    exact ⟨p, on t p ((busy_iff p).1 b) a, b⟩
  · intro w l z; exact i.back w l (ca w l z)
theorem keeps_at {g : G} {h : Option Nat} (i : Inv g h) (t : Nat) (p q : Pc) (k : g.th t = .at p) (hp : p.onLot = false) : Kept g (upd g.th t (.at q)) :=
  keeps i (upd g.th t (.at q)) (fun u x hx z => by
    have : u ≠ t := by rintro rfl; rw [k] at z; injection z with z; subst z; rw [hp] at hx; simp at hx
    rw [upd_other _ _ this]; exact z) (fun u l z => by
    by_cases e : u = t
    · subst e; rw [upd_same] at z; simp at z
    · rwa [upd_other _ _ e] at z)

/-- A thread goes from a place to another one, neither of the two with the lock of the queue; the word, the owner and the queue stay. -/
theorem quiet {g : G} {h : Option Nat} (i : Inv g h) (t : Nat) (p q : Pc) (k : g.th t = .at p) (hp : p.onLot = false) (hq : q.onLot = false)
    (same : (T.at q).has = (T.at p).has) (fine : (T.at q).fine) (tr : g.bits.locked = false → p.tries = true → q.tries = true) : Inv { g with th := upd g.th t (.at q) } h := by
  have at' (u : Nat) (x : Pc) (hx : x.onLot = true) : upd g.th t (.at q) u = .at x ↔ g.th u = .at x := by
    by_cases e : u = t
    · subst e; rw [upd_same, k]
      constructor <;> intro z <;> injection z with z <;> subst z <;> simp_all
    · rw [upd_other _ _ e]
  have gv (u : Nat) : Given { g with th := upd g.th t (.at q) } u ↔ Given g u := by
    unfold Given; simp only [at' _ (.uwake (some true)) rfl]
  have hs (u : Nat) : (upd g.th t (.at q) u).has = (g.th u).has := by
    by_cases e : u = t
    · subst e; rw [upd_same, k, same]
    · rw [upd_other _ _ e]
  constructor
  · exact i.word
  · intro u; dsimp only; rw [hs]; exact i.only u
  · intro u; rw [gv]; exact i.given u
  · intro u z; have := i.holder u z; unfold Holds at *; rw [gv]; dsimp only; rw [hs]; exact this
  · intro u; dsimp only; by_cases e : u = t
    · subst e; rw [upd_same]; exact fine
    · rw [upd_other _ _ e]; exact i.fine u
  · exact i.nodup
  · intro u; dsimp only; rw [i.queue]; by_cases e : u = t
    · subst e; rw [upd_same, k]; simp
    · rw [upd_other _ _ e]
  · exact i.parked
  · intro u; dsimp only; simp only [at' _ (.uclock _ _) rfl, at' _ (.ustore _ _) rfl, at' _ (.uwake _) rfl]; exact i.lot u
  · intro u; dsimp only; simp only [at' _ (.uclock _ _) rfl, at' _ (.ustore _ _) rfl]; exact i.more u
  · intro u w; dsimp only; simp only [at' _ (.uclock _ _) rfl, at' _ (.ustore _ _) rfl, at' _ (.uwake _) rfl]; exact i.target u w
  · intro u w z
    obtain ⟨l, c⟩ := i.called u w z
    have : w ≠ t := by rintro rfl; rw [k] at c; simp at c
    exact ⟨l, by dsimp only; rw [upd_other _ _ this]; exact c⟩
  · exact (keeps_at i t p q k hp).1
  · exact (keeps_at i t p q k hp).2
  · intro a b
    obtain ⟨u, z⟩ := i.trying a b
    refine ⟨u, ?_⟩
    rw [tries_iff] at z ⊢
    rcases z with ⟨x, y, z⟩ | ⟨x, y, z⟩
    · left
      by_cases e : u = t
      · subst e; rw [k] at y; injection y with y; subst y
        exact ⟨q, upd_same _ _ _, tr b z⟩
      · exact ⟨x, by dsimp only; rw [upd_other _ _ e]; exact y, z⟩
    · exact .inr ⟨x, (at' _ (.uwake (some false)) rfl).2 y, z⟩

/-- The word is free, and a thread takes the lock. -/
theorem takes {g : G} {h : Option Nat} (i : Inv g h) (t : Nat) (p : Pc) (k : g.th t = .at p) (hp : p.onLot = false) (free : g.bits.locked = false) :
    Inv { g with bits := { g.bits with locked := true }, th := upd g.th t (.at (.done 1)) } (some t) := by
  have none' : h = none := by have := i.word; rw [free] at this; cases h with
    | none => rfl
    | some _ => simp at this
  subst none'
  have at' (u : Nat) (x : Pc) (hx : x.onLot = true) : upd g.th t (.at (.done 1)) u = .at x ↔ g.th u = .at x := by
    by_cases e : u = t
    · subst e; rw [upd_same, k]
      constructor
      · intro z; injection z with z; subst z; exact absurd hx (by decide)
      · intro z; injection z with z; subst z; rw [hp] at hx; exact absurd hx (by decide)
    · rw [upd_other _ _ e]
  constructor
  · rfl
  · intro u z; dsimp only at z; by_cases e : u = t
    · rw [e]
    · rw [upd_other _ _ e] at z; exact absurd (i.only u z) (by simp)
  · rintro u ⟨x, y, z⟩; exact absurd (i.given u ⟨x, (at' _ (.uwake (some true)) rfl).1 y, z⟩) (by simp)
  · rintro u z; injection z with z; subst z; left; dsimp only; rw [upd_same]; rfl
  · intro u; dsimp only; by_cases e : u = t
    · subst e; rw [upd_same]; trivial
    · rw [upd_other _ _ e]; exact i.fine u
  · exact i.nodup
  · intro u; dsimp only; rw [i.queue]; by_cases e : u = t
    · subst e; rw [upd_same, k]; simp
    · rw [upd_other _ _ e]
  · exact i.parked
  · intro u; dsimp only; simp only [at' _ (.uclock _ _) rfl, at' _ (.ustore _ _) rfl, at' _ (.uwake _) rfl]; exact i.lot u
  · intro u; dsimp only; simp only [at' _ (.uclock _ _) rfl, at' _ (.ustore _ _) rfl]; exact i.more u
  · intro u w; dsimp only; simp only [at' _ (.uclock _ _) rfl, at' _ (.ustore _ _) rfl, at' _ (.uwake _) rfl]; exact i.target u w
  · intro u w z
    obtain ⟨l, c⟩ := i.called u w z
    have : w ≠ t := by rintro rfl; rw [k] at c; simp at c
    exact ⟨l, by dsimp only; rw [upd_other _ _ this]; exact c⟩
  · exact (keeps_at i t p (.done 1) k hp).1
  · exact (keeps_at i t p (.done 1) k hp).2
  · intro _ b; simp at b

theorem toPark_quiet {v : Bits} (l : L) (h : v.locked = true) : (toPark v l).onLot = false ∧ (T.at (toPark v l)).has = false ∧ (T.at (toPark v l)).fine := by
  obtain ⟨a, b⟩ := v; subst h
  cases b <;> simp [toPark, Pc.onLot, T.has, T.fine]
theorem enter_quiet (v : Bits) (l : L) : (enter v l).onLot = false ∧ (T.at (enter v l)).has = false ∧ (T.at (enter v l)).fine ∧ (v.locked = false → (enter v l).tries = true) := by
  unfold enter
  cases h : v.locked
  · simp [Pc.onLot, T.has, T.fine, Pc.tries, h]
  · by_cases a : l.t = 0
    · simp [a, Pc.onLot, T.has, T.fine]
    · by_cases b : l.fl.python = true
      · simp [a, b, Pc.onLot, T.has, T.fine, h]
      · simp only [a, b, Bool.true_eq_false, if_false, Bool.false_eq_true, false_implies, and_true]; exact toPark_quiet l h
theorem enter0_quiet (v : Bits) (l : L) : (enter0 v l).onLot = false ∧ (T.at (enter0 v l)).has = false ∧ (T.at (enter0 v l)).fine := by
  unfold enter0; split <;> simp [Pc.onLot, T.has, T.fine]
theorem after_quiet (l : L) : (after l).onLot = false ∧ (T.at (after l)).has = false ∧ (T.at (after l)).fine ∧ (after l).tries = true := by
  unfold after; split <;> simp [Pc.onLot, T.has, T.fine, Pc.tries]

theorem enterU_quiet (v : Bits) (h : v.locked = true) : (enterU v).onLot = false ∧ (T.at (enterU v)).has = true ∧ (T.at (enterU v)).fine := by
  obtain ⟨a, b⟩ := v; subst h
  cases b <;> simp [enterU, Pc.onLot, T.has, T.fine]

theorem run_inv {g : G} {h : Option Nat} (i : Inv g h) (t : Nat) (p : Pc) (a : Ans) (k : g.th t = .at p) (pl : p.plain = true) : ∃ h', Inv { g with bits := (p.resume a g.bits).2, th := upd g.th t (.at (p.resume a g.bits).1) } h' := by
  have f := i.fine t
  rw [k] at f
  cases p <;> simp [Pc.plain] at pl
  case load0 l =>
    refine ⟨h, ?_⟩
    simp only [Pc.resume]
    split
    · exact quiet i t _ _ k rfl rfl rfl (by simpa [T.fine]) (by simp [Pc.tries])
    · have := enter0_quiet g.bits l
      exact quiet i t _ _ k rfl this.1 (by rw [this.2.1]; rfl) this.2.2 (by simp [Pc.tries])
  case cas0 v l =>
    simp only [T.fine] at f
    simp only [Pc.resume]
    split
    · rename_i e; subst e; exact ⟨_, takes i t _ k rfl f⟩
    · have := enter0_quiet g.bits l
      exact ⟨h, quiet i t _ _ k rfl this.1 (by rw [this.2.1]; rfl) this.2.2 (by simp [Pc.tries])⟩
  case clock v l =>
    have := enter_quiet v { l with e := if l.t > 0 then addTime a.r l.t else 0, f := wrap (a.r + 1000000) }
    simp only [Pc.resume]
    exact ⟨h, quiet i t _ _ k rfl this.1 (by rw [this.2.1]; rfl) this.2.2.1 (by simp [Pc.tries])⟩
  case cas v l =>
    simp only [T.fine] at f
    simp only [Pc.resume]
    split
    · rename_i e; subst e; exact ⟨_, takes i t _ k rfl f⟩
    · have := enter_quiet g.bits l
      exact ⟨h, quiet i t _ _ k rfl this.1 (by rw [this.2.1]; rfl) this.2.2.1 (fun x _ => this.2.2.2 x)⟩
  case fin v l =>
    simp only [T.fine] at f
    refine ⟨h, ?_⟩
    simp only [Pc.resume]
    split
    · exact quiet i t _ _ k rfl rfl rfl (by simp [T.fine]) (by simp [Pc.tries])
    · have := toPark_quiet l f
      exact quiet i t _ _ k rfl this.1 (by rw [this.2.1]; rfl) this.2.2 (by simp [Pc.tries])
  case raise => simp only [Pc.resume]; exact ⟨h, quiet i t _ _ k rfl rfl rfl (by simp [T.fine]) (by simp [Pc.tries])⟩
  case mark v l =>
    simp only [T.fine] at f; subst f
    simp only [Pc.resume]
    split
    · rename_i e
      have j := quiet i t _ (.park l) k rfl rfl rfl (by simp [T.fine]) (by simp [Pc.tries])
      refine ⟨h, ?_⟩
      have hw := j.word
      rw [show ({ g with th := upd g.th t (.at (.park l)) } : G).bits = g.bits from rfl, e] at hw
      exact { j with word := hw, parked := fun _ => rfl, trying := fun _ z => by simp at z }
    · have := enter_quiet g.bits l
      exact ⟨h, quiet i t _ _ k rfl this.1 (by rw [this.2.1]; rfl) this.2.2.1 (by simp [Pc.tries])⟩
  case pend l =>
    refine ⟨h, ?_⟩
    simp only [Pc.resume]
    split
    · exact quiet i t _ _ k rfl rfl rfl (by simp [T.fine]) (by simp [Pc.tries])
    · have := after_quiet l
      exact quiet i t _ _ k rfl this.1 (by rw [this.2.1]; rfl) this.2.2.1 (by simp [Pc.tries])
  case dead l => simp only [Pc.resume]; exact ⟨h, quiet i t _ _ k rfl rfl rfl (by simp [T.fine]) (by simp [Pc.tries])⟩
  case load l =>
    simp only [Pc.resume]
    have := enter_quiet g.bits l
    exact ⟨h, quiet i t _ _ k rfl this.1 (by rw [this.2.1]; rfl) this.2.2.1 (fun x _ => this.2.2.2 x)⟩
  case uload =>
    have o : h = some t := i.only t (by rw [k]; rfl)
    have w := i.word; rw [o] at w
    have := enterU_quiet g.bits w
    simp only [Pc.resume]
    exact ⟨h, quiet i t _ _ k rfl this.1 (by rw [this.2.1]; rfl) this.2.2 (by simp [Pc.tries])⟩
  case ucas v =>
    have o : h = some t := i.only t (by rw [k]; rfl)
    have w := i.word; rw [o] at w
    simp only [T.fine] at f; subst f
    simp only [Pc.resume]
    split
    · rename_i e
      have empty : g.queue = [] := by
        by_cases z : g.queue = []
        · exact z
        · have := i.parked z; rw [e] at this; simp at this
      have j := quiet i t _ (.ucas ⟨true, false⟩) k rfl rfl rfl (by simp [T.fine]) (by simp [Pc.tries])
      refine ⟨none, ⟨rfl, ?_, ?_, by simp, ?_, i.nodup, ?_, fun z => absurd empty z, ?_, ?_, ?_, ?_, (keeps_at i t _ (.freed 0) k rfl).1, (keeps_at i t _ (.freed 0) k rfl).2, fun z => absurd empty z⟩⟩
      · intro u z; dsimp only at z; by_cases e : u = t
        · subst e; rw [upd_same] at z; simp [T.has] at z
        · rw [upd_other _ _ e] at z; have := i.only u z; rw [o] at this; injection this with this; exact absurd this.symm e
      · rintro u ⟨x, y, z⟩
        dsimp only at y z
        have xt : x ≠ t := by rintro rfl; rw [upd_same] at y; simp at y
        rw [upd_other _ _ xt] at y
        have := i.given u ⟨x, y, z⟩; rw [o] at this; injection this with this; subst this
        obtain ⟨l, c⟩ := i.called x t z
        rw [k] at c; simp at c
      · intro u; dsimp only; by_cases e : u = t
        · subst e; rw [upd_same]; simp [T.fine]
        · rw [upd_other _ _ e]; exact i.fine u
      · intro u; dsimp only; rw [i.queue]; by_cases e : u = t
        · subst e; rw [upd_same, k]; simp
        · rw [upd_other _ _ e]
      · intro u; dsimp only; by_cases e : u = t
        · subst e; rw [upd_same]; simp
        · rw [upd_other _ _ e]; exact i.lot u
      · intro u; dsimp only; by_cases e : u = t
        · subst e; rw [upd_same]; simp
        · rw [upd_other _ _ e]; exact i.more u
      · intro u x; dsimp only; by_cases e : u = t
        · subst e; rw [upd_same]; simp
        · rw [upd_other _ _ e]; exact i.target u x
      · intro u x z
        obtain ⟨l, c⟩ := i.called u x z
        have : x ≠ t := by rintro rfl; rw [k] at c; simp at c
        exact ⟨l, by dsimp only; rw [upd_other _ _ this]; exact c⟩
    · have := enterU_quiet g.bits w
      exact ⟨h, quiet i t _ _ k rfl this.1 (by rw [this.2.1]; rfl) this.2.2 (by simp [Pc.tries])⟩
  case uclock f' more =>
    obtain ⟨w, lw⟩ := lot_at i k rfl
    have m1 := (i.more t).1 _ _ k
    have t1 := (i.target t w lw).1 _ _ k
    have o : h = some t := i.only t (by rw [k]; rfl)
    have at' (x : T) (hx : (∀ f b, x ≠ .at (.uclock f b)) ∧ ∀ v b, x ≠ .at (.ustore v b)) (b' : Bits) (c : Option Bool) (u : Nat) : upd g.th t (.at (.ustore b' c)) u = x ↔ g.th u = x := by
      by_cases e : u = t
      · subst e; rw [upd_same, k]; exact ⟨fun z => absurd z.symm (hx.2 _ _), fun z => absurd z.symm (hx.1 _ _)⟩
      · rw [upd_other _ _ e]
    refine ⟨h, ?_⟩
    simp only [Pc.resume]
    have gv (u : Nat) : Given { g with th := upd g.th t (.at (.ustore ⟨decide (a.r > f'), more⟩ (some (decide (a.r > f'))))) } u ↔ Given g u := by
      unfold Given; simp only [at' (.at (.uwake (some true))) (by simp)]
    have hs (u : Nat) (b' : Bits) (c : Option Bool) : (upd g.th t (.at (.ustore b' c)) u).has = (g.th u).has := by
      by_cases e : u = t
      · subst e; rw [upd_same, k]; rfl
      · rw [upd_other _ _ e]
    constructor
    · exact i.word
    · intro u; dsimp only; rw [hs]; exact i.only u
    · intro u; rw [gv]; exact i.given u
    · intro u z; have := i.holder u z; unfold Holds at *; rw [gv]; dsimp only; rw [hs]; exact this
    · intro u; dsimp only; by_cases e : u = t
      · subst e; rw [upd_same]; simp [T.fine]
      · rw [upd_other _ _ e]; exact i.fine u
    · exact i.nodup
    · intro u; dsimp only; rw [i.queue]; simp only [at' (.asleep _) (by simp)]
    · exact i.parked
    · intro u; dsimp only; by_cases e : u = t
      · subst e; exact fun _ => ⟨w, lw⟩
      · rw [upd_other _ _ e]; exact i.lot u
    · intro u; dsimp only; by_cases e : u = t
      · subst e; rw [upd_same]; refine ⟨by simp, ?_⟩
        intro v b z; injection z with z; injection z with z1 z2; subst z1 z2
        refine ⟨m1, ?_, by simp⟩
        by_cases q : a.r > f' <;> simp [q]
      · rw [upd_other _ _ e]; exact i.more u
    · intro u x q; dsimp only; by_cases e : u = t
      · subst e; rw [upd_same]; refine ⟨by simp, ?_, by simp⟩
        intro v b z; injection z with z; injection z with z1 z2; subst z1 z2
        have : w = x := by have := lw.symm.trans q; simpa using this
        subst this
        cases w <;> simp_all
      · rw [upd_other _ _ e]; exact i.target u x q
    · intro u x z
      obtain ⟨l, c⟩ := i.called u x z
      exact ⟨l, (at' (.called l) (by simp) _ _ _).2 c⟩
    · intro u x z
      have : u = t := by rw [lw] at z; injection z with z; injection z with z _; exact z.symm
      subst this; exact ⟨_, upd_same _ _ _, .inr (.inl ⟨_, _, rfl⟩)⟩
    · intro u l z; exact i.back u l ((at' (.called l) (by simp) _ _ _).1 z)
    · intro _ b; have := i.word; rw [o] at this; dsimp only at b; rw [b] at this; simp at this
  case ustore v b =>
    obtain ⟨w, lw⟩ := lot_at i k rfl
    obtain ⟨m1, m2, m3⟩ := (i.more t).2 _ _ k
    have t1 := (i.target t w lw).2.1 _ _ k
    have o : h = some t := i.only t (by rw [k]; rfl)
    simp only [Pc.resume]
    have alone (u : Nat) (z : ∃ x, g.lot = some (u, x)) : u = t := by obtain ⟨x, z⟩ := z; rw [lw] at z; injection z with z; injection z with z _; exact z.symm
    have gv (u : Nat) : Given { g with bits := v, th := upd g.th t (.at (.uwake b)) } u ↔ b = some true ∧ w = some u := by
      unfold Given; dsimp only
      constructor
      · rintro ⟨x, y, z⟩
        have := alone x ⟨_, z⟩; subst this
        rw [upd_same] at y; injection y with y; injection y with y
        rw [lw] at z; injection z with z; injection z with _ z; exact ⟨y, z⟩
      · rintro ⟨rfl, rfl⟩; exact ⟨t, upd_same _ _ _, lw⟩
    have nohas (u : Nat) : (upd g.th t (.at (.uwake b)) u).has = false := by
      by_cases e : u = t
      · subst e; rw [upd_same]; rfl
      · rw [upd_other _ _ e]; cases z : (g.th u).has
        · rfl
        · have := i.only u z; rw [o] at this; injection this with this; exact absurd this.symm e
    refine ⟨if b = some true then w else none, ?_⟩
    constructor
    · rw [m2]; rcases b with _ | _ | _ <;> simp_all
    · intro u z; dsimp only at z; rw [nohas] at z; simp at z
    · intro u z; rw [gv] at z; rw [if_pos z.1, z.2]
    · intro u z; right; rw [gv]; split at z
      · exact ⟨‹_›, z⟩
      · simp at z
    · intro u; dsimp only; by_cases e : u = t
      · subst e; rw [upd_same]; simp [T.fine]
      · rw [upd_other _ _ e]; exact i.fine u
    · exact i.nodup
    · intro u; dsimp only; rw [i.queue]; by_cases e : u = t
      · subst e; rw [upd_same, k]; simp
      · rw [upd_other _ _ e]
    · exact m1
    · intro u; dsimp only; by_cases e : u = t
      · subst e; exact fun _ => ⟨w, lw⟩
      · rw [upd_other _ _ e]; exact i.lot u
    · intro u; dsimp only; by_cases e : u = t
      · subst e; rw [upd_same]; simp
      · rw [upd_other _ _ e]; exact i.more u
    · intro u x q; dsimp only; by_cases e : u = t
      · subst e; rw [upd_same]; refine ⟨by simp, by simp, ?_⟩
        intro c z; injection z with z; injection z with z; subst z
        have : w = x := by have := lw.symm.trans q; simpa using this
        subst this; exact t1
      · rw [upd_other _ _ e]; exact i.target u x q
    · intro u x z
      obtain ⟨l, c⟩ := i.called u x z
      have : x ≠ t := by rintro rfl; rw [k] at c; simp at c
      exact ⟨l, by dsimp only; rw [upd_other _ _ this]; exact c⟩
    · intro u x z
      have := alone u ⟨x, z⟩; subst this
      exact ⟨_, upd_same _ _ _, .inr (.inr ⟨_, rfl⟩)⟩
    · intro u l z; dsimp only at z
      by_cases e : u = t
      · subst e; rw [upd_same] at z; simp at z
      · rw [upd_other _ _ e] at z; exact i.back u l z
    · intro q free
      dsimp only at q free
      rw [m2] at free
      cases w with
      | none => cases b with
        | none => exact absurd (m3 rfl) q
        | some b => simp at t1
      | some w => cases b with
        | none => simp at t1
        | some b => cases b with
          | true => simp at free
          | false => exact ⟨w, .inr ⟨t, upd_same _ _ _, lw⟩⟩

theorem same_or (g : G) (t u : Nat) (x : T) : (u = t ∧ upd g.th t x u = x) ∨ (u ≠ t ∧ upd g.th t x u = g.th u) := by
  by_cases e : u = t
  · exact .inl ⟨e, by rw [e, upd_same]⟩
  · exact .inr ⟨e, upd_other _ _ e⟩
/-- Where a thread is after a park without success -/
theorem parkEnd (l : L) (r : Int) (b : Bits) (h : r ≠ 0) : (((Pc.park l).resume ⟨r, 0, 0⟩ b).1).onLot = false ∧ (T.at (((Pc.park l).resume ⟨r, 0, 0⟩ b).1)).has = false ∧ (T.at (((Pc.park l).resume ⟨r, 0, 0⟩ b).1)).fine := by
  simp only [Pc.resume, h, if_false]
  have := after_quiet l
  split
  · simp [Pc.onLot, T.has, T.fine]
  · split
    · simp [Pc.onLot, T.has, T.fine]
    · split
      · simp [Pc.onLot, T.has, T.fine]
      · exact ⟨this.1, this.2.1, this.2.2.1⟩
/-- A thread goes into the queue or out of it, while nobody has its lock. -/
theorem moves {g : G} {h : Option Nat} (i : Inv g h) (t : Nat) (x : T) (q : List Nat) (free : g.lot = none) (h0 : (g.th t).has = false) (h1 : x.has = false) (h2 : x.fine) (h3 : ∀ p, x = .at p → p.onLot = false) (h4 : ∀ l, x ≠ .called l)
    (nd : q.Nodup) (mem : ∀ u, u ∈ q ↔ (u ≠ t ∧ u ∈ g.queue) ∨ (u = t ∧ ∃ l, x = .asleep l)) (pk : q ≠ [] → g.bits.parked = true) (tr : q ≠ [] → g.bits.locked = false → ∃ u, u ≠ t ∧ Trying g u) : Inv { g with th := upd g.th t x, queue := q } h := by
  have gv (g' : G) (e : g'.lot = none) (u : Nat) : ¬ Given g' u := by rintro ⟨_, _, z⟩; rw [e] at z; simp at z
  have nolot (u : Nat) (p : Pc) (o : p.onLot = true) : g.th u ≠ .at p := by intro z; obtain ⟨w, z⟩ := lot_at i z o; rw [free] at z; simp at z
  have nolot' (u : Nat) (p : Pc) (o : p.onLot = true) : upd g.th t x u ≠ .at p := by
    rcases same_or g t u x with ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e]
    · intro z; have := h3 p z; rw [o] at this; simp at this
    · exact nolot u p o
  constructor
  · exact i.word
  · intro u z; dsimp only at z
    rcases same_or g t u x with ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e] at z
    · rw [h1] at z; simp at z
    · exact i.only u z
  · intro u z; exact absurd z (gv { g with th := upd g.th t x, queue := q } free u)
  · intro u z
    rcases i.holder u z with y | y
    · left; dsimp only
      rcases same_or g t u x with ⟨e', e⟩ | ⟨_, e⟩ <;> rw [e]
      · subst e'; rw [h0] at y; simp at y
      · exact y
    · exact absurd y (gv _ free u)
  · intro u; dsimp only
    rcases same_or g t u x with ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e]
    · exact h2
    · exact i.fine u
  · exact nd
  · intro u; dsimp only; rw [mem]
    rcases same_or g t u x with ⟨e', e⟩ | ⟨e', e⟩ <;> rw [e]
    · simp [e']
    · simp [e', i.queue]
  · exact pk
  · rintro u (⟨f, b, z⟩ | ⟨v, b, z⟩ | ⟨b, z⟩)
    · exact absurd z (nolot' u _ rfl)
    · exact absurd z (nolot' u _ rfl)
    · exact absurd z (nolot' u _ rfl)
  · intro u; exact ⟨fun f b z => absurd z (nolot' u _ rfl), fun f b z => absurd z (nolot' u _ rfl)⟩
  · intro u w z; dsimp only at z; rw [free] at z; simp at z
  · intro u w z; dsimp only at z; rw [free] at z; simp at z
  · intro u w z; dsimp only at z; rw [free] at z; simp at z
  · intro u l z; dsimp only at z
    rcases same_or g t u x with ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e] at z
    · exact absurd z (h4 l)
    · exact i.back u l z
  · intro a b
    obtain ⟨u, ut, z⟩ := tr a b
    refine ⟨u, ?_⟩
    rw [tries_iff] at z ⊢
    rcases z with ⟨y, z, w⟩ | ⟨_, _, z⟩
    · exact .inl ⟨y, by dsimp only; rw [upd_other _ _ ut]; exact z, w⟩
    · rw [free] at z; simp at z

/-- The lock goes from a thread in no call to another one in no call. -/
theorem passes {g : G} {h : Option Nat} (i : Inv g h) (t u : Nat) (e : g.th t = .at (.done 1)) (k : Idle (g.th u)) : Inv { g with th := upd (upd g.th t (.at (.freed 0))) u (.at (.done 1)) } (some u) := by
  have o : h = some t := i.only t (by rw [e]; rfl)
  obtain ⟨p, kp, pl, ph, pt⟩ : ∃ p, g.th u = .at p ∧ p.onLot = false ∧ (T.at p).has = false ∧ p.tries = false := by
    rcases k with ⟨r, n, k⟩ | ⟨r, k⟩
    · exact ⟨_, k, rfl, by simp [T.has, n], rfl⟩
    · exact ⟨_, k, rfl, rfl, rfl⟩
  have ut : u ≠ t := by rintro rfl; rw [e] at kp; injection kp with kp; subst kp; simp [T.has] at ph
  have cases' (v : Nat) : (v = u ∧ upd (upd g.th t (.at (.freed 0))) u (.at (.done 1)) v = .at (.done 1)) ∨ (v = t ∧ upd (upd g.th t (.at (.freed 0))) u (.at (.done 1)) v = .at (.freed 0)) ∨ (v ≠ u ∧ v ≠ t ∧ upd (upd g.th t (.at (.freed 0))) u (.at (.done 1)) v = g.th v) := by
    by_cases a : v = u
    · exact .inl ⟨a, by rw [a, upd_same]⟩
    · by_cases b : v = t
      · exact .inr (.inl ⟨b, by rw [upd_other _ _ a, b, upd_same]⟩)
      · exact .inr (.inr ⟨a, b, by rw [upd_other _ _ a, upd_other _ _ b]⟩)
  have at' (v : Nat) (x : Pc) (hx : x.onLot = true) : upd (upd g.th t (.at (.freed 0))) u (.at (.done 1)) v = .at x ↔ g.th v = .at x := by
    rcases cases' v with ⟨a, c⟩ | ⟨a, c⟩ | ⟨a, d, c⟩ <;> rw [c]
    · rw [a, kp]; constructor <;> intro z <;> injection z with z <;> subst z
      · simp [Pc.onLot] at hx
      · rw [pl] at hx; simp at hx
    · rw [a, e]; constructor <;> intro z <;> injection z with z <;> subst z <;> simp [Pc.onLot] at hx
  have nogive (v : Nat) : ¬ Given g v := by
    rintro ⟨x, y, z⟩
    have := i.given v ⟨x, y, z⟩; rw [o] at this; injection this with this; subst this
    obtain ⟨_, c⟩ := i.called x t z; rw [e] at c; simp at c
  have kk := keeps i (upd (upd g.th t (.at (.freed 0))) u (.at (.done 1))) (fun v x hx z => (at' v x hx).2 z) (fun v l z => by
    rcases cases' v with ⟨a, c⟩ | ⟨a, c⟩ | ⟨a, d, c⟩ <;> rw [c] at z
    · simp at z
    · simp at z
    · exact z)
  constructor
  · have := i.word; rw [o] at this; exact this
  · intro v z; dsimp only at z
    rcases cases' v with ⟨a, c⟩ | ⟨a, c⟩ | ⟨a, d, c⟩ <;> rw [c] at z
    · rw [a]
    · simp [T.has] at z
    · have := i.only v z; rw [o] at this; injection this with this; exact absurd this.symm d
  · rintro v ⟨x, y, z⟩; exact absurd ⟨x, (at' _ _ rfl).1 y, z⟩ (nogive v)
  · intro v z; injection z with z; subst z; left; dsimp only; rw [upd_same]; rfl
  · intro v; dsimp only
    rcases cases' v with ⟨a, c⟩ | ⟨a, c⟩ | ⟨a, d, c⟩ <;> rw [c]
    · trivial
    · rfl
    · exact i.fine v
  · exact i.nodup
  · intro v; dsimp only; rw [i.queue]
    rcases cases' v with ⟨a, c⟩ | ⟨a, c⟩ | ⟨a, d, c⟩ <;> rw [c]
    · rw [a, kp]; simp
    · rw [a, e]; simp
  · exact i.parked
  · intro v; dsimp only; simp only [at' _ (.uclock _ _) rfl, at' _ (.ustore _ _) rfl, at' _ (.uwake _) rfl]; exact i.lot v
  · intro v; dsimp only; simp only [at' _ (.uclock _ _) rfl, at' _ (.ustore _ _) rfl]; exact i.more v
  · intro v w; dsimp only; simp only [at' _ (.uclock _ _) rfl, at' _ (.ustore _ _) rfl, at' _ (.uwake _) rfl]; exact i.target v w
  · intro v x z
    obtain ⟨l, c⟩ := i.called v x z
    refine ⟨l, ?_⟩
    dsimp only
    rcases cases' x with ⟨a, d⟩ | ⟨a, d⟩ | ⟨a, f, d⟩
    · rw [a, kp] at c; simp at c
    · rw [a, e] at c; simp at c
    · rw [d]; exact c
  · exact kk.1
  · exact kk.2
  · intro _ b; have := i.word; rw [o] at this; dsimp only at b; rw [b] at this; simp at this

theorem step_inv {g k : G} {h : Option Nat} (i : Inv g h) (s : Step g k) : ∃ h', Inv k h' := by
  cases s with
  | lock t l e =>
    rcases e with ⟨r, n, e⟩ | ⟨r, e⟩
    · exact ⟨h, quiet i t _ _ e rfl rfl (by simp [T.has, n]) trivial (by simp [Pc.tries])⟩
    · exact ⟨h, quiet i t _ _ e rfl rfl rfl trivial (by simp [Pc.tries])⟩
  | pass t u e k => exact ⟨_, passes i t u e k⟩
  | unlock t e => exact ⟨h, quiet i t _ _ e rfl rfl rfl trivial (by simp [Pc.tries])⟩
  | run t p a e pl => exact run_inv i t p a e pl
  | sleep t l e free same =>
    refine ⟨h, moves i t _ _ free (by rw [e]; rfl) rfl trivial (by simp) (by simp) ?_ ?_ (fun _ => by rw [same]) (fun _ z => by rw [same] at z; simp at z)⟩
    · have : t ∉ g.queue := by rw [i.queue, e]; simp
      rw [List.nodup_append]; exact ⟨i.nodup, by simp, by simp; exact fun a b c => this (c ▸ b)⟩
    · intro u
      have : u ∈ g.queue → u ≠ t := by rintro z rfl; rw [i.queue, e] at z; simp at z
      simp only [List.mem_append, List.mem_singleton]
      constructor
      · rintro (z | z)
        · exact .inl ⟨this z, z⟩
        · exact .inr ⟨z, l, rfl⟩
      · rintro (z | z)
        · exact .inl z.2
        · exact .inr z.1
  | again t l e free other =>
    have := parkEnd l (-1) g.bits (by decide)
    exact ⟨h, quiet i t _ _ e rfl this.1 (by rw [this.2.1]; rfl) this.2.2 (by simp [Pc.tries])⟩
  | leave t l r e free why =>
    have := parkEnd l r g.bits (by omega)
    refine ⟨h, moves i t _ _ free (by rw [e]; rfl) this.2.1 this.2.2 (by rintro p z; injection z with z; rw [← z]; exact this.1) (by simp) (i.nodup.erase t) ?_ ?_ ?_⟩
    · intro u; rw [i.nodup.mem_erase_iff]; simp
    · intro z; apply i.parked; intro y; rw [y] at z; simp at z
    · intro z b
      obtain ⟨u, y⟩ := i.trying (by intro y; rw [y] at z; simp at z) b
      refine ⟨u, ?_, y⟩
      rintro rfl
      rw [tries_iff] at y
      rcases y with ⟨_, y, _⟩ | ⟨_, _, y⟩
      · rw [e] at y; simp at y
      · rw [free] at y; simp at y
  | take t w q l more e free first hw hm =>
    have o : h = some t := i.only t (by rw [e]; rfl)
    have wt : w ≠ t := by rintro rfl; rw [e] at hw; simp at hw
    have nd := i.nodup; rw [first, List.nodup_cons] at nd
    have nolot (u : Nat) (p : Pc) (o : p.onLot = true) : g.th u ≠ .at p := by intro z; obtain ⟨w, z⟩ := lot_at i z o; rw [free] at z; simp at z
    have cases' (u : Nat) (x : T) : (u = t ∧ upd (upd g.th w (.called l)) t x u = x) ∨ (u = w ∧ upd (upd g.th w (.called l)) t x u = .called l) ∨ (u ≠ t ∧ u ≠ w ∧ upd (upd g.th w (.called l)) t x u = g.th u) := by
      by_cases a : u = t
      · exact .inl ⟨a, by rw [a, upd_same]⟩
      · by_cases b : u = w
        · exact .inr (.inl ⟨b, by rw [upd_other _ _ a, b, upd_same]⟩)
        · exact .inr (.inr ⟨a, b, by rw [upd_other _ _ a, upd_other _ _ b]⟩)
    have pl : (Pc.upark.resume ⟨1, l.f, more⟩ g.bits).1 = .uclock l.f (decide (more ≠ 0)) := by simp [Pc.resume]
    rw [pl]
    refine ⟨h, ?_⟩
    constructor
    · exact i.word
    · intro u z; dsimp only at z
      rcases cases' u (.at (.uclock l.f (decide (more ≠ 0)))) with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, c, b⟩ <;> rw [b] at z
      · rw [a]; exact o
      · simp [T.has] at z
      · exact i.only u z
    · rintro u ⟨x, y, z⟩; dsimp only at y
      rcases cases' x (.at (.uclock l.f (decide (more ≠ 0)))) with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, c, b⟩ <;> rw [b] at y
      · simp at y
      · simp at y
      · exact absurd y (nolot x _ rfl)
    · intro u z; rw [o] at z; injection z with z; subst z; left; dsimp only; rw [upd_same]; rfl
    · intro u; dsimp only
      rcases cases' u (.at (.uclock l.f (decide (more ≠ 0)))) with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, c, b⟩ <;> rw [b]
      · trivial
      · trivial
      · exact i.fine u
    · exact nd.2
    · intro u; dsimp only
      have old := i.queue u
      rw [first, List.mem_cons] at old
      rcases cases' u (.at (.uclock l.f (decide (more ≠ 0)))) with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, c, b⟩ <;> rw [b]
      · subst a; rw [e] at old; simp at old; simp [old.2]
      · subst a; simp [nd.1]
      · rw [← old]; simp [c]
    · intro z; exact i.parked (by rw [first]; simp)
    · intro u; dsimp only
      rcases cases' u (.at (.uclock l.f (decide (more ≠ 0)))) with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, c, b⟩ <;> rw [b]
      · intro _; exact ⟨some w, by rw [a]⟩
      · simp
      · rintro (⟨f, b, z⟩ | ⟨v, b, z⟩ | ⟨b, z⟩) <;> exact absurd z (nolot u _ rfl)
    · intro u; dsimp only
      rcases cases' u (.at (.uclock l.f (decide (more ≠ 0)))) with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, c, b⟩ <;> rw [b]
      · refine ⟨?_, by simp⟩; intro f b z y; injection z with z; injection z with _ z; rw [← z]; simpa using hm y
      · simp
      · exact ⟨fun f b z => absurd z (nolot u _ rfl), fun f b z => absurd z (nolot u _ rfl)⟩
    · intro u x z; dsimp only at z ⊢
      injection z with z; injection z with z1 z2; subst z1 z2
      rw [upd_same]; simp
    · intro u x z; dsimp only at z ⊢
      injection z with z; injection z with z1 z2; injection z2 with z2; subst z1 z2
      exact ⟨l, by rw [upd_other _ _ wt, upd_same]⟩
    · intro u x z; dsimp only at z ⊢
      injection z with z; injection z with z1 z2; subst z1
      exact ⟨_, upd_same _ _ _, .inl ⟨_, _, rfl⟩⟩
    · intro u k z; dsimp only at z ⊢
      rcases cases' u (.at (.uclock l.f (decide (more ≠ 0)))) with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, c, b⟩ <;> rw [b] at z
      · simp at z
      · exact ⟨t, by rw [a]⟩
      · obtain ⟨_, y⟩ := i.back u k z; rw [free] at y; simp at y
    · intro _ z; have := i.word; rw [o] at this; dsimp only at z; rw [z] at this; simp at this
  | takeNone t e free empty =>
    have o : h = some t := i.only t (by rw [e]; rfl)
    have nolot (u : Nat) (p : Pc) (o : p.onLot = true) : g.th u ≠ .at p := by intro z; obtain ⟨w, z⟩ := lot_at i z o; rw [free] at z; simp at z
    have pl : (Pc.upark.resume ⟨0, 0, 0⟩ g.bits).1 = .ustore ⟨false, false⟩ none := by simp [Pc.resume]
    rw [pl]
    refine ⟨h, ?_⟩
    constructor
    · exact i.word
    · intro u z; dsimp only at z
      rcases same_or g t u (.at (.ustore ⟨false, false⟩ none)) with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [b] at z
      · rw [a]; exact o
      · exact i.only u z
    · rintro u ⟨x, y, z⟩; dsimp only at y
      rcases same_or g t x (.at (.ustore ⟨false, false⟩ none)) with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [b] at y
      · simp at y
      · exact absurd y (nolot x _ rfl)
    · intro u z; rw [o] at z; injection z with z; subst z; left; dsimp only; rw [upd_same]; rfl
    · intro u; dsimp only
      rcases same_or g t u (.at (.ustore ⟨false, false⟩ none)) with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [b]
      · trivial
      · exact i.fine u
    · exact i.nodup
    · intro u; dsimp only; rw [i.queue]
      rcases same_or g t u (.at (.ustore ⟨false, false⟩ none)) with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [b]
      · subst a; rw [e]; simp
    · exact i.parked
    · intro u; dsimp only
      rcases same_or g t u (.at (.ustore ⟨false, false⟩ none)) with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [b]
      · intro _; exact ⟨none, by rw [a]⟩
      · rintro (⟨f, b, z⟩ | ⟨v, b, z⟩ | ⟨b, z⟩) <;> exact absurd z (nolot u _ rfl)
    · intro u; dsimp only
      rcases same_or g t u (.at (.ustore ⟨false, false⟩ none)) with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [b]
      · refine ⟨by simp, ?_⟩; intro v b z; injection z with z; injection z with z1 z2; subst z1 z2
        exact ⟨fun z => absurd empty z, rfl, fun _ => empty⟩
      · exact ⟨fun f b z => absurd z (nolot u _ rfl), fun f b z => absurd z (nolot u _ rfl)⟩
    · intro u x z; dsimp only at z ⊢
      injection z with z; injection z with z1 z2; subst z1 z2
      rw [upd_same]; simp
    · intro u x z; dsimp only at z; injection z with z; injection z with _ z; simp at z
    · intro u x z; dsimp only at z ⊢
      injection z with z; injection z with z1 z2; subst z1
      exact ⟨_, upd_same _ _ _, .inr (.inl ⟨_, _, rfl⟩)⟩
    · intro u k z; dsimp only at z ⊢
      rcases same_or g t u (.at (.ustore ⟨false, false⟩ none)) with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [b] at z
      · simp at z
      · obtain ⟨_, y⟩ := i.back u k z; rw [free] at y; simp at y
    · intro z; exact absurd empty z
  | wake t w l b e mine hw =>
    have wt : w ≠ t := by rintro rfl; rw [e] at hw; simp at hw
    have alone (u : Nat) (p : Pc) (z : g.th u = .at p) (o : p.onLot = true) : u = t := by obtain ⟨_, y⟩ := lot_at i z o; rw [mine] at y; injection y with y; injection y with y _; exact y.symm
    have pl : ((Pc.park l).resume ⟨0, if b then 1 else 0, 0⟩ g.bits).1 = if b then .done 1 else after l := by cases b <;> simp [Pc.resume]
    rw [pl]
    have aq := after_quiet l
    have pq : (if b then Pc.done 1 else after l).onLot = false ∧ (T.at (if b then Pc.done 1 else after l)).has = b ∧ (T.at (if b then Pc.done 1 else after l)).fine := by
      cases b
      · exact ⟨aq.1, aq.2.1, aq.2.2.1⟩
      · exact ⟨rfl, rfl, trivial⟩
    have tries : b = false → (if b then Pc.done 1 else after l).tries = true := by rintro rfl; exact aq.2.2.2
    generalize (if b then Pc.done 1 else after l) = p at pq tries ⊢
    have cases' (u : Nat) : (u = t ∧ upd (upd g.th w (.at p)) t (.at (.freed 0)) u = .at (.freed 0)) ∨ (u = w ∧ upd (upd g.th w (.at p)) t (.at (.freed 0)) u = .at p) ∨ (u ≠ t ∧ u ≠ w ∧ upd (upd g.th w (.at p)) t (.at (.freed 0)) u = g.th u) := by
      by_cases a : u = t
      · exact .inl ⟨a, by rw [a, upd_same]⟩
      · by_cases b : u = w
        · exact .inr (.inl ⟨b, by rw [upd_other _ _ a, b, upd_same]⟩)
        · exact .inr (.inr ⟨a, b, by rw [upd_other _ _ a, upd_other _ _ b]⟩)
    have nolot (u : Nat) (x : Pc) (o : x.onLot = true) : upd (upd g.th w (.at p)) t (.at (.freed 0)) u ≠ .at x := by
      intro z
      rcases cases' u with ⟨a, c⟩ | ⟨a, c⟩ | ⟨a, d, c⟩ <;> rw [c] at z
      · injection z with z; rw [← z] at o; simp [Pc.onLot] at o
      · injection z with z; rw [← z, pq.1] at o; simp at o
      · exact a (alone u x z o)
    refine ⟨h, ?_⟩
    constructor
    · exact i.word
    · intro u z; dsimp only at z
      rcases cases' u with ⟨a, c⟩ | ⟨a, c⟩ | ⟨a, d, c⟩ <;> rw [c] at z
      · simp [T.has] at z
      · rw [pq.2.1] at z; subst z; rw [a]; exact i.given w ⟨t, e, mine⟩
      · exact i.only u z
    · rintro u ⟨_, _, z⟩; simp at z
    · intro u z; left; dsimp only
      rcases i.holder u z with y | ⟨x, y, v⟩
      · have ut : u ≠ t := by rintro rfl; rw [e] at y; simp [T.has] at y
        have uw : u ≠ w := by rintro rfl; rw [hw] at y; simp [T.has] at y
        rw [upd_other _ _ ut, upd_other _ _ uw]; exact y
      · have := alone x _ y rfl; subst this
        rw [e] at y; injection y with y; injection y with y; injection y with y
        rw [mine] at v; injection v with v; injection v with _ v; injection v with v; subst v
        rw [upd_other _ _ wt, upd_same, pq.2.1]; exact y
    · intro u; dsimp only
      rcases cases' u with ⟨a, c⟩ | ⟨a, c⟩ | ⟨a, d, c⟩ <;> rw [c]
      · rfl
      · exact pq.2.2
      · exact i.fine u
    · exact i.nodup
    · intro u; dsimp only; rw [i.queue]
      rcases cases' u with ⟨a, c⟩ | ⟨a, c⟩ | ⟨a, d, c⟩ <;> rw [c]
      · rw [a, e]; simp
      · rw [a, hw]; simp
    · exact i.parked
    · rintro u (⟨f, b, z⟩ | ⟨v, b, z⟩ | ⟨b, z⟩) <;> exact absurd z (nolot u _ rfl)
    · intro u; exact ⟨fun f b z => absurd z (nolot u _ rfl), fun f b z => absurd z (nolot u _ rfl)⟩
    · intro u x z; simp at z
    · intro u x z; simp at z
    · intro u x z; simp at z
    · intro u k z; dsimp only at z
      rcases cases' u with ⟨a, c⟩ | ⟨a, c⟩ | ⟨a, d, c⟩ <;> rw [c] at z
      · simp at z
      · simp at z
      · obtain ⟨_, y⟩ := i.back u k z; rw [mine] at y; injection y with y; injection y with _ y; injection y with y; exact absurd y.symm d
    · intro y z
      obtain ⟨u, k⟩ := i.trying y z
      rw [tries_iff] at k
      rcases k with ⟨x, k, m⟩ | ⟨x, k, m⟩
      · refine ⟨u, (tries_iff _ _).2 (.inl ⟨x, ?_, m⟩)⟩
        have ut : u ≠ t := by rintro rfl; rw [e] at k; injection k with k; subst k; simp [Pc.tries] at m
        have uw : u ≠ w := by rintro rfl; rw [hw] at k; simp at k
        dsimp only; rw [upd_other _ _ ut, upd_other _ _ uw]; exact k
      · have := alone x _ k rfl; subst this
        rw [e] at k; injection k with k; injection k with k; injection k with k
        exact ⟨w, (tries_iff _ _).2 (.inl ⟨p, by dsimp only; rw [upd_other _ _ wt, upd_same], tries k⟩)⟩
  | wakeNone t e mine =>
    have alone (u : Nat) (p : Pc) (z : g.th u = .at p) (o : p.onLot = true) : u = t := by obtain ⟨_, y⟩ := lot_at i z o; rw [mine] at y; injection y with y; injection y with y _; exact y.symm
    have nolot (u : Nat) (x : Pc) (o : x.onLot = true) : upd g.th t (.at (.freed 0)) u ≠ .at x := by
      intro z
      rcases same_or g t u (.at (.freed 0)) with ⟨a, c⟩ | ⟨a, c⟩ <;> rw [c] at z
      · injection z with z; rw [← z] at o; simp [Pc.onLot] at o
      · exact a (alone u x z o)
    have nogive (u x : Nat) (b : Bool) : ¬ (g.th x = .at (.uwake (some b)) ∧ g.lot = some (x, some u)) := by
      rintro ⟨_, z⟩; rw [mine] at z; injection z with z; injection z with _ z; simp at z
    refine ⟨h, ?_⟩
    constructor
    · exact i.word
    · intro u z; dsimp only at z
      rcases same_or g t u (.at (.freed 0)) with ⟨a, c⟩ | ⟨a, c⟩ <;> rw [c] at z
      · simp [T.has] at z
      · exact i.only u z
    · rintro u ⟨_, _, z⟩; simp at z
    · intro u z; left; dsimp only
      rcases i.holder u z with y | ⟨x, y⟩
      · have ut : u ≠ t := by rintro rfl; rw [e] at y; simp [T.has] at y
        rw [upd_other _ _ ut]; exact y
      · exact absurd y (nogive u x _)
    · intro u; dsimp only
      rcases same_or g t u (.at (.freed 0)) with ⟨a, c⟩ | ⟨a, c⟩ <;> rw [c]
      · rfl
      · exact i.fine u
    · exact i.nodup
    · intro u; dsimp only; rw [i.queue]
      rcases same_or g t u (.at (.freed 0)) with ⟨a, c⟩ | ⟨a, c⟩ <;> rw [c]
      · rw [a, e]; simp
    · exact i.parked
    · rintro u (⟨f, b, z⟩ | ⟨v, b, z⟩ | ⟨b, z⟩) <;> exact absurd z (nolot u _ rfl)
    · intro u; exact ⟨fun f b z => absurd z (nolot u _ rfl), fun f b z => absurd z (nolot u _ rfl)⟩
    · intro u x z; simp at z
    · intro u x z; simp at z
    · intro u x z; simp at z
    · intro u k z; dsimp only at z
      rcases same_or g t u (.at (.freed 0)) with ⟨a, c⟩ | ⟨a, c⟩ <;> rw [c] at z
      · simp at z
      · obtain ⟨_, y⟩ := i.back u k z; rw [mine] at y; injection y with y; injection y with _ y; simp at y
    · intro y z
      obtain ⟨u, k⟩ := i.trying y z
      rw [tries_iff] at k
      rcases k with ⟨x, k, m⟩ | ⟨x, k⟩
      · refine ⟨u, (tries_iff _ _).2 (.inl ⟨x, ?_, m⟩)⟩
        have ut : u ≠ t := by rintro rfl; rw [e] at k; injection k with k; subst k; simp [Pc.tries] at m
        dsimp only; rw [upd_other _ _ ut]; exact k
      · exact absurd k (nogive u x _)

theorem reach_inv {g : G} (r : Reach g) : ∃ h, Inv g h := by
  induction r with
  | start =>
    refine ⟨none, ?_⟩
    constructor <;> simp [started, T.has, Given, T.fine]
  | step _ s ih => obtain ⟨h, i⟩ := ih; exact step_inv i s

/-- The laws for any number of threads, in any order of their steps; who has the lock can leave it to another one. -/
structure Threads : Prop where
  /-- Two threads never have the lock at the same time, those included to which it is handed over. -/
  one : ∀ g, Reach g → ∀ t u, Holds g t → Holds g u → t = u
  /-- The word says just whether a thread has it. -/
  word : ∀ g, Reach g → (g.bits.locked = true ↔ ∃ t, Holds g t)
  /-- No wake up is lost: while threads sleep, one that does not has the lock, or the lock is free and one that does not is about to take it. -/
  noneLost : ∀ g, Reach g → g.queue ≠ [] → ∃ t, t ∉ g.queue ∧ (Holds g t ∨ g.bits.locked = false ∧ Trying g t)
  /-- Who sleeps is in the queue once, and the word says that there is somebody. -/
  asleep : ∀ g, Reach g → g.queue.Nodup ∧ (∀ t, t ∈ g.queue ↔ ∃ l, g.th t = .asleep l) ∧ (g.queue ≠ [] → g.bits.parked = true)
  /-- Who was taken out of the queue and is not awake yet has a thread that is going to wake it: this one has the lock of the queue, is in mutex_unpark() or just after it, and has an entry to wake. -/
  called : ∀ g, Reach g → ∀ w l, g.th w = .called l → ∃ t, g.lot = some (t, some w) ∧ ((∃ f b, g.th t = .at (.uclock f b)) ∨ (∃ v b, g.th t = .at (.ustore v (some b))) ∨ ∃ b, g.th t = .at (.uwake (some b)))
  /-- The unlock of an owner does not fail. -/
  freed : ∀ g, Reach g → ∀ t r, g.th t = .at (.freed r) → r = 0
theorem threads : Threads := by
  have out {g : G} {h : Option Nat} (i : Inv g h) {t : Nat} (k : Holds g t ∨ Trying g t) : t ∉ g.queue := by
    intro z; rw [i.queue] at z; obtain ⟨l, z⟩ := z
    rcases k with (k | ⟨u, _, k⟩) | k
    · rw [z] at k; simp [T.has] at k
    · obtain ⟨_, c⟩ := i.called u t k; rw [z] at c; simp at c
    · rw [tries_iff] at k
      rcases k with ⟨_, k, _⟩ | ⟨u, _, k⟩
      · rw [z] at k; simp at k
      · obtain ⟨_, c⟩ := i.called u t k; rw [z] at c; simp at c
  have own {g : G} {h : Option Nat} (i : Inv g h) {t : Nat} (k : Holds g t) : h = some t := k.elim (i.only t) (i.given t)
  constructor
  · intro g r t u a b
    obtain ⟨h, i⟩ := reach_inv r
    have := (own i a).symm.trans (own i b); injection this
  · intro g r
    obtain ⟨h, i⟩ := reach_inv r
    rw [i.word]
    constructor
    · intro z; obtain ⟨t, z⟩ := Option.isSome_iff_exists.1 z; exact ⟨t, i.holder t z⟩
    · rintro ⟨t, z⟩; rw [own i z]; rfl
  · intro g r q
    obtain ⟨h, i⟩ := reach_inv r
    cases w : g.bits.locked
    · obtain ⟨t, z⟩ := i.trying q w; exact ⟨t, out i (.inr z), .inr ⟨rfl, z⟩⟩
    · have := i.word; rw [w] at this
      obtain ⟨t, z⟩ := Option.isSome_iff_exists.1 this.symm
      exact ⟨t, out i (.inl (i.holder t z)), .inl (i.holder t z)⟩
  · intro g r
    obtain ⟨h, i⟩ := reach_inv r
    exact ⟨i.nodup, i.queue, i.parked⟩
  · intro g r w l k
    obtain ⟨h, i⟩ := reach_inv r
    obtain ⟨t, z⟩ := i.back w l k
    refine ⟨t, z, ?_⟩
    obtain ⟨_, a2, a3⟩ := i.target t _ z
    obtain ⟨p, a, ⟨f, b, rfl⟩ | ⟨v, b, rfl⟩ | ⟨b, rfl⟩⟩ := i.busy t _ z
    · exact .inl ⟨f, b, a⟩
    · have := a2 v b a; cases b with
      | none => simp at this
      | some b => exact .inr (.inl ⟨v, b, a⟩)
    · have := a3 b a; cases b with
      | none => simp at this
      | some b => exact .inr (.inr ⟨b, a⟩)
  · intro g r t x k
    obtain ⟨h, i⟩ := reach_inv r
    have := i.fine t; rw [k] at this; exact this

end PyLean.CoreLibs.Lkc
