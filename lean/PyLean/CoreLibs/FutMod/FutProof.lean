import PyLean.CoreLibs.FutMod.FutLaw

/-! The invariant of the law of `Future`, and that each step keeps it -/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PyLean.CoreLibs.FutMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.ThreadMod

def Away (s : FS) (t : Nat) : Prop := s.lock ≠ some t ∧ t ∉ s.q ∧ t ∉ s.w
def Own (s : FS) (t : Nat) : Prop := s.lock = some t ∧ t ∉ s.q ∧ t ∉ s.w
/-- Before it is finished a future has no result and no exception, and when it is done nobody sleeps. -/
def Neat (s : FS) : Prop := (s.st ≠ sF → s.res = noneV ∧ s.exc = noneV) ∧ (finOf s ≠ none → s.q = [])
/-- A call of `set_result` or `set_exception` that has set the state -/
def Past : FCall × FPc → Prop
  | (c, p) => isSet c = true ∧ match p with | .s5 _ | .s6 _ _ | .s7 _ | .s8 _ _ | .xi _ _ | .i _ => True | .done o => o = .ok noneV | _ => False
def LocF (s : FS) (t : Nat) : Option (FCall × FPc) → Prop
  | none => Away s t
  | some (c, p) => match p with
    | .s0 b v | .s1 b v _ => c = .set b v ∧ Away s t
    | .s2 b v _ => c = .set b v ∧ Own s t ∧ Neat s
    | .sx _ => (∃ b v, c = .set b v) ∧ Own s t ∧ Neat s ∧ finOf s ≠ none
    | .s3 b v _ => c = .set b v ∧ Own s t ∧ Neat s ∧ finOf s = none
    | .s4 _ => ∃ b v, c = .set b v ∧ Own s t ∧ finOf s = none ∧ s.res = (if b = true then noneV else v) ∧ s.exc = (if b = true then v else noneV)
    | .s5 _ | .s6 _ _ | .s7 _ | .s8 _ _ => ∃ b v, c = .set b v ∧ Own s t ∧ s.st = sF ∧ finOf s = some (target b v)
    | .c0 | .c1 _ => c = .cancel ∧ Away s t
    | .c2 _ => c = .cancel ∧ Own s t ∧ Neat s
    | .c3 _ => c = .cancel ∧ Own s t ∧ Neat s ∧ s.st ≠ sF
    | .c4 _ => c = .cancel ∧ Own s t ∧ Neat s ∧ finOf s = none
    | .c5 _ | .c6 _ _ => c = .cancel ∧ Own s t ∧ s.res = noneV ∧ s.exc = noneV ∧ s.st = sC
    | .r0 | .r1 _ => c = .run ∧ Away s t
    | .r2 _ | .r8 _ | .r9 _ _ | .r10 _ _ _ => c = .run ∧ Own s t ∧ Neat s
    | .r3 _ => c = .run ∧ Own s t ∧ Neat s ∧ s.st = sC
    | .r4 _ | .r5 _ _ => c = .run ∧ Own s t ∧ Neat s ∧ s.st = sN
    | .r6 _ => c = .run ∧ Own s t ∧ Neat s
    | .r7 _ => c = .run ∧ Own s t ∧ Neat s ∧ s.st = sP
    | .g0 l | .g1 l _ => ∃ n, c = .result n ∧ l = limitV n ∧ Away s t
    | .g2 l _ a => ∃ n, c = .result n ∧ l = limitV n ∧ Own s t ∧ Neat s ∧ (a = true → n ≠ none ∨ finOf s ≠ none)
    | .g3 l _ a => ∃ n, c = .result n ∧ l = limitV n ∧ Own s t ∧ Neat s ∧ (a = true → n ≠ none ∨ finOf s ≠ none) ∧ s.st ≠ sC ∧ s.st ≠ sN
    | .g4 _ => ∃ n, c = .result n ∧ Own s t ∧ Neat s ∧ s.st = sF
    | .g5 _ => ∃ n, c = .result n ∧ Own s t ∧ Neat s ∧ s.st = sF ∧ s.exc ≠ noneV
    | .g6 _ => ∃ n, c = .result n ∧ Own s t ∧ Neat s ∧ s.st = sF ∧ s.exc = noneV
    | .g7 l _ => ∃ n, c = .result n ∧ l = limitV n ∧ Own s t ∧ Neat s ∧ finOf s = none
    | .g8 l _ _ => ∃ n, c = .result n ∧ l = limitV n ∧ (Own s t ∧ Neat s ∧ finOf s = none ∨ s.lock ≠ some t ∧ (t ∈ s.q ∨ t ∈ s.w))
    | .x _ r => Own s t ∧ Neat s ∧ Fits (finOf s) c (.ok r) ∧ isSet c = false
    | .xe _ e => Own s t ∧ Neat s ∧ Fits (finOf s) c (.error e)
    | .xi _ r => Own s t ∧ Neat s ∧ Fits (finOf s) c (.ok r)
    | .i r => Away s t ∧ Fits (finOf s) c (.ok r)
    | .done o => Away s t ∧ Fits (finOf s) c o
def GlF (s : FS) : Prop := (s.lock = none → Neat s) ∧ (s.w ≠ [] → finOf s ≠ none) ∧ ∀ t, t ∈ s.q → t ∉ s.w
/-- What a step of another thread leaves as it is for thread `u` -/
def FrameF (s s' : FS) (u : Nat) : Prop := s' = s ∨ s.lock ≠ some u ∧ s'.lock ≠ some u ∧ (u ∈ s'.q ∨ u ∈ s'.w ↔ u ∈ s.q ∨ u ∈ s.w) ∧ ∀ x, finOf s = some x → finOf s' = some x
theorem fits_mono {F F' : Option Fin} {c : FCall} {o : Ans} (h : ∀ x, F = some x → F' = some x) (f : Fits F c o) : Fits F' c o := by
  have h' : F ≠ none → F' ≠ none := by cases F with | none => simp | some x => rw [h x rfl]; simp
  cases c <;> simp only [Fits] at f ⊢ <;> grind
theorem locF_frame {s s' : FS} {u : Nat} {p : Option (FCall × FPc)} (h : FrameF s s' u) (x : LocF s u p) : LocF s' u p := by
  rcases h with rfl | ⟨a, b, m, f⟩
  · exact x
  · rcases p with _ | ⟨c, p⟩
    · simp only [LocF, Away] at x ⊢; grind
    · cases p <;> simp only [LocF, Away, Own] at x ⊢
      case i r => exact ⟨by grind, fits_mono f x.2⟩
      case done o => exact ⟨by grind, fits_mono f x.2⟩
      all_goals grind
theorem fone {o o' : Option Ans} {s s' : FS} (h : (o, s') ∈ [(o', s)]) : o = o' ∧ s' = s := by simpa using h
/-- One step of the call of thread `t` -/
def StepF (s s' : FS) (t : Nat) (c : FCall) (p : FPc) (o : Option Ans) : Prop :=
  ∃ p', (o = none ∧ p' = p ∨ ∃ v, o = some (.ok v) ∧ p' = fnext t p v) ∧ GlF s' ∧ LocF s' t (some (c, p')) ∧ (∀ u, u ≠ t → FrameF s s' u) ∧
    (Past (c, p') → Past (c, p) ∨ s.st ≠ sF ∧ s'.st = sF) ∧ (s.st = sF → s'.st = sF)
theorem sPR : (sP = sR) = False := by decide
theorem sPC : (sP = sC) = False := by decide
theorem sPN : (sP = sN) = False := by decide
theorem sPF : (sP = sF) = False := by decide
theorem sRC : (sR = sC) = False := by decide
theorem sRN : (sR = sN) = False := by decide
theorem sRF : (sR = sF) = False := by decide
theorem sCN : (sC = sN) = False := by decide
theorem sCF : (sC = sF) = False := by decide
theorem sNF : (sN = sF) = False := by decide
theorem sNC : (sN = sC) = False := by decide
theorem sFC : (sF = sC) = False := by decide
theorem sFN : (sF = sN) = False := by decide
theorem sCR : (sC = sR) = False := by decide
theorem limit_none {n : Option Int} : limitV n = noneV ↔ n = none := by cases n <;> simp [limitV, noneV]
section
variable {s : FS} {t : Nat} {c : FCall} {p : FPc}
theorem fin_done : doneV s.st = true ↔ finOf s ≠ none := by
  unfold doneV finOf; by_cases a : s.st = sC <;> by_cases b : s.st = sN <;> by_cases d : s.st = sF <;> by_cases e : s.exc = noneV <;>
    simp only [a, b, d, e, sFC, sFN, sNC, sCN, sNF, sCF, or_self, or_true, true_or, or_false, false_or, ite_true, ite_false, decide_true, decide_false, ne_eq, reduceCtorEq, not_false_eq_true, not_true_eq_false, Bool.false_eq_true]
theorem fin_f (h : s.st = sF) : finOf s = if s.exc = noneV then some (.value s.res) else some (.raised s.exc) := by simp only [finOf, h, sFC, sFN, or_self, ite_false, ite_true]
theorem fin_n (a : s.st ≠ sC) (b : s.st ≠ sN) (d : s.st ≠ sF) : finOf s = none := by simp only [finOf, a, b, d, or_self, ite_false]
theorem fin_none (h : finOf s = none) : s.st ≠ sC ∧ s.st ≠ sN ∧ s.st ≠ sF := by
  unfold finOf at h; by_cases a : s.st = sC <;> by_cases b : s.st = sN <;> by_cases d : s.st = sF <;> by_cases e : s.exc = noneV <;> simp_all
/-- A step that only reads -/
theorem readF {v : V} (G : GlF s) (h : LocF s t (some (c, fnext t p v))) (q : Past (c, fnext t p v) → Past (c, p)) : StepF s s t c p (some (.ok v)) :=
  ⟨_, .inr ⟨v, rfl, rfl⟩, G, h, fun _ _ => .inl rfl, fun x => .inl (q x), id⟩
/-- The lock is taken. -/
theorem enterF {v : V} (G : GlF s) (l : s.lock = none) (h : Neat s → LocF { s with lock := some t } t (some (c, fnext t p v))) (q : Past (c, fnext t p v) → Past (c, p)) : StepF s { s with lock := some t } t c p (some (.ok v)) :=
  ⟨_, .inr ⟨v, rfl, rfl⟩, ⟨by simp, G.2⟩, h (G.1 l), fun u hu => .inr ⟨by simp [l], by simp [Ne.symm hu], Iff.rfl, fun _ h => h⟩, fun x => .inl (q x), id⟩
/-- The lock is freed. -/
theorem exitF {v : V} (G : GlF s) (l : s.lock = some t) (n : Neat s) (h : LocF { s with lock := none } t (some (c, fnext t p v))) (q : Past (c, fnext t p v) → Past (c, p)) : StepF s { s with lock := none } t c p (some (.ok v)) :=
  ⟨_, .inr ⟨v, rfl, rfl⟩, ⟨fun _ => n, G.2⟩, h, fun u hu => .inr ⟨by simp [l, Ne.symm hu], by simp, Iff.rfl, fun _ h => h⟩, fun x => .inl (q x), id⟩
/-- A field is set, or all are woken, by the thread that has the lock. -/
theorem writeF {v : V} {s' : FS} (l : s.lock = some t) (l' : s'.lock = some t) (m : ∀ u, u ∈ s'.q ∨ u ∈ s'.w ↔ u ∈ s.q ∨ u ∈ s.w) (f : ∀ x, finOf s = some x → finOf s' = some x) (G : GlF s') (h : LocF s' t (some (c, fnext t p v)))
    (q : Past (c, fnext t p v) → Past (c, p) ∨ s.st ≠ sF ∧ s'.st = sF) (st : s.st = sF → s'.st = sF) : StepF s s' t c p (some (.ok v)) :=
  ⟨_, .inr ⟨v, rfl, rfl⟩, G, h, fun u hu => .inr ⟨by simp [l, Ne.symm hu], by simp [l', Ne.symm hu], m u, f⟩, q, st⟩
set_option maxHeartbeats 1000000 in
theorem stepF_wait {l k k2 : V} {o : Option Ans} {s' : FS} (G : GlF s) (L : LocF s t (some (c, .g8 l k k2))) (hx : (o, s') ∈ fwait t (some l) s) : StepF s s' t c (.g8 l k k2) o := by
  obtain ⟨n, rfl, rfl, L⟩ := L
  unfold fwait at hx
  split at hx
  · rename_i mw
    split at hx
    · rename_i lk
      have qn : t ∉ s.q := fun h => G.2.2 t h mw
      have fin : finOf s ≠ none := G.2.1 (List.ne_nil_of_mem mw)
      have N := G.1 lk
      have : ∃ v, o = some (.ok v) ∧ s' = { s with lock := some t, w := s.w.filter (· ≠ t) } := by
        rcases List.mem_append.1 hx with h | h
        · have := fone h; exact ⟨_, this.1, this.2⟩
        · split at h
          · have := fone h; exact ⟨_, this.1, this.2⟩
          · simp at h
      obtain ⟨v, rfl, rfl⟩ := this
      refine ⟨_, .inr ⟨v, rfl, rfl⟩, ⟨by simp, fun _ => fin, fun u h => ?_⟩, ⟨n, rfl, rfl, ⟨rfl, qn, by simp⟩, N, fun _ => .inr fin⟩, fun u hu => .inr ⟨by simp [lk], by simp [Ne.symm hu], by simp [hu], fun _ h => h⟩, fun h => .inl (by simp [Past, fnext] at h), id⟩
      intro h'; exact G.2.2 u h (List.mem_filter.1 h').1
    · simp at hx
  · rename_i mw
    split at hx
    · rename_i mq
      split at hx
      · rename_i lk
        obtain ⟨rfl, rfl⟩ := fone hx
        have N := G.1 lk.1
        have nl : n ≠ none := fun h => lk.2 (by rw [limit_none.2 h])
        refine ⟨_, .inr ⟨_, rfl, rfl⟩, ⟨by simp, G.2.1, fun u h => G.2.2 u (List.mem_filter.1 h).1⟩, ⟨n, rfl, rfl, ⟨rfl, by simp, mw⟩, ⟨N.1, fun h => ?_⟩, fun _ => .inl nl⟩, fun u hu => .inr ⟨by simp [lk.1], by simp [Ne.symm hu], by simp [hu], fun _ h => h⟩, fun h => .inl (by simp [Past, fnext] at h), id⟩
        have : s.q = [] := N.2 h
        simp [this]
      · simp at hx
    · rename_i mq
      obtain ⟨rfl, rfl⟩ := fone hx
      rcases L with ⟨O, N, F⟩ | ⟨_, h | h⟩
      · refine ⟨_, .inl ⟨rfl, rfl⟩, ⟨fun _ => ⟨N.1, fun h => absurd F h⟩, G.2.1, fun u h => ?_⟩, ⟨n, rfl, rfl, .inr ⟨by simp, .inl (by simp)⟩⟩, fun u hu => .inr ⟨by simp [O.1, Ne.symm hu], by simp, by simp [hu], fun _ h => h⟩, fun h => .inl h, id⟩
        rcases List.mem_append.1 h with h | h
        · exact G.2.2 u h
        · rw [List.mem_singleton.1 h]; exact mw
      · exact absurd h mq
      · exact absurd h mw
set_option maxHeartbeats 2000000 in
theorem stepF_all {q : Req} {o : Option Ans} {s' : FS} (G : GlF s) (L : LocF s t (some (c, p))) (hq : fview p = .inl q) (hx : (o, s') ∈ fexec t q s) : StepF s s' t c p o := by
  cases p <;> simp only [fview, Sum.inl.injEq, reduceCtorEq] at hq
  all_goals subst hq
  all_goals try simp only [fexec, String.reduceEq, ite_true, ite_false] at hx
  all_goals try (obtain ⟨rfl, rfl⟩ := fone hx)
  case s0 => exact readF G L (by simp [Past, fnext])
  case s1 =>
    split at hx
    · obtain ⟨rfl, rfl⟩ := fone hx; rename_i l; exact enterF G l (fun N => ⟨L.1, ⟨rfl, L.2.2⟩, N⟩) (by simp [Past, fnext])
    · simp at hx
  case s2 b v k =>
    refine readF G ?_ ?_ <;> simp only [fnext] <;> split <;> rename_i h
    · exact ⟨⟨b, v, L.1⟩, L.2.1, L.2.2, fin_done.1 h⟩
    · exact ⟨L.1, L.2.1, L.2.2, Classical.not_not.1 fun h' => h (fin_done.2 h')⟩
    all_goals simp [Past]
  case sx k =>
    obtain ⟨⟨b, v, rfl⟩, O, N, F⟩ := L
    exact readF G ⟨O, N, .inr ⟨F, _, rfl⟩⟩ (by simp [Past, fnext])
  case s3 b v k =>
    obtain ⟨rfl, O, N, F⟩ := L
    have ne := fin_none F
    have cl := N.1 ne.2.2
    cases b
    · refine writeF O.1 O.1 (fun _ => Iff.rfl) (fun x h => by rw [F] at h; cases h) ⟨fun h => by simp [O.1] at h, fun h => absurd F (G.2.1 h), G.2.2⟩ ⟨false, v, rfl, O, fin_n ne.1 ne.2.1 ne.2.2, rfl, cl.2⟩ (by simp [Past, fnext]) id
    · refine writeF O.1 O.1 (fun _ => Iff.rfl) (fun x h => by rw [F] at h; cases h) ⟨fun h => by simp [O.1] at h, fun h => absurd F (G.2.1 h), G.2.2⟩ ⟨true, v, rfl, O, fin_n ne.1 ne.2.1 ne.2.2, cl.1, rfl⟩ (by simp [Past, fnext]) id
  case s4 k =>
    obtain ⟨b, v, rfl, O, F, r, e⟩ := L
    have ne := fin_none F
    refine writeF O.1 O.1 (fun _ => Iff.rfl) (fun x h => by rw [F] at h; cases h) ⟨fun h => by simp [O.1] at h, fun h => absurd F (G.2.1 h), G.2.2⟩ ⟨b, v, rfl, O, rfl, ?_⟩ (fun _ => .inr ⟨ne.2.2, rfl⟩) fun _ => rfl
    rw [fin_f rfl]; simp only [r, e, target]; cases b <;> simp only [reduceCtorEq, ite_true, ite_false, Bool.false_eq_true]
    split <;> rfl
  case s5 => exact readF G L (by simp [Past, fnext])
  case s6 => exact readF G L (by simp [Past, fnext])
  case s7 => exact readF G L (by simp [Past, fnext])
  case s8 k k2 =>
    obtain ⟨b, v, rfl, O, e, F⟩ := L
    refine writeF O.1 O.1 (fun u => by simp [or_comm]) (fun _ h => h) ⟨fun h => by simp [O.1] at h, fun _ => by rw [show finOf { s with q := [], w := s.w ++ s.q } = finOf s from rfl, F]; simp, fun u h => by simp at h⟩ ⟨⟨O.1, by simp, ?_⟩, ⟨fun h => absurd e h, fun _ => rfl⟩, .inl ⟨rfl, F⟩⟩ (fun _ => .inl ⟨rfl, trivial⟩) id
    simp only [List.mem_append, not_or]; exact ⟨O.2.2, O.2.1⟩
  case c0 => exact readF G L (by simp [Past, fnext])
  case c1 =>
    split at hx
    · obtain ⟨rfl, rfl⟩ := fone hx; rename_i l; exact enterF G l (fun N => ⟨L.1, ⟨rfl, L.2.2⟩, N⟩) (by simp [Past, fnext])
    · simp at hx
  case c2 k =>
    obtain ⟨rfl, O, N⟩ := L
    refine readF G ?_ ?_ <;> simp only [fnext] <;> split <;> (try split)
    · exact ⟨O, N, .inr rfl, rfl⟩
    · exact ⟨O, N, .inr rfl, rfl⟩
    · rename_i h; exact ⟨rfl, O, N, h⟩
    all_goals simp [Past]
  case c3 k =>
    obtain ⟨rfl, O, N, ne⟩ := L
    refine readF G ?_ ?_ <;> simp only [fnext] <;> split <;> (try split)
    · rename_i h; exact ⟨O, N, .inl ⟨rfl, by simp only [finOf, h, true_or, ite_true]⟩, rfl⟩
    · rename_i h; exact ⟨O, N, .inl ⟨rfl, by simp only [finOf, h, or_true, ite_true]⟩, rfl⟩
    · rename_i h h'; exact ⟨rfl, O, N, fin_n h h' ne⟩
    all_goals simp [Past]
  case c4 k =>
    obtain ⟨rfl, O, N, F⟩ := L
    have ne := fin_none F
    exact writeF O.1 O.1 (fun _ => Iff.rfl) (fun x h => by rw [F] at h; cases h) ⟨fun h => by simp [O.1] at h, fun h => absurd F (G.2.1 h), G.2.2⟩ ⟨rfl, O, (N.1 ne.2.2).1, (N.1 ne.2.2).2, rfl⟩ (by simp [Past, fnext]) (fun h => absurd h ne.2.2)
  case c5 => exact readF G L (by simp [Past, fnext])
  case c6 k k2 =>
    obtain ⟨rfl, O, r, e, h⟩ := L
    have F : finOf s = some .cancelled := by simp only [finOf, h, true_or, ite_true]
    refine writeF O.1 O.1 (fun u => by simp [or_comm]) (fun _ h => h) ⟨fun h => by simp [O.1] at h, fun _ => by rw [show finOf { s with q := [], w := s.w ++ s.q } = finOf s from rfl, F]; simp, fun u h => by simp at h⟩ ⟨⟨O.1, by simp, ?_⟩, ⟨fun _ => ⟨r, e⟩, fun _ => rfl⟩, .inl ⟨rfl, F⟩⟩ (by simp [Past, isSet]) id
    simp only [List.mem_append, not_or]; exact ⟨O.2.2, O.2.1⟩
  case r0 => exact readF G L (by simp [Past, fnext])
  case r1 =>
    split at hx
    · obtain ⟨rfl, rfl⟩ := fone hx; rename_i l; exact enterF G l (fun N => ⟨L.1, ⟨rfl, L.2.2⟩, N⟩) (by simp [Past, fnext])
    · simp at hx
  case r2 k =>
    obtain ⟨rfl, O, N⟩ := L
    refine readF G ?_ ?_ <;> simp only [fnext] <;> split
    · rename_i h; exact ⟨rfl, O, N, h⟩
    · exact ⟨rfl, O, N⟩
    all_goals simp [Past]
  case r3 k =>
    obtain ⟨rfl, O, N, h⟩ := L
    have F : finOf s = some .cancelled := by simp only [finOf, h, true_or, ite_true]
    have F' : finOf { s with st := sN } = some .cancelled := by simp only [finOf, or_true, ite_true]
    have cl := N.1 (by rw [h, ne_eq, sCF]; simp)
    exact writeF O.1 O.1 (fun _ => Iff.rfl) (fun x h => by rw [F] at h; rw [F', h]) ⟨fun h => by simp [O.1] at h, fun _ => by rw [F']; simp, G.2.2⟩ ⟨rfl, O, ⟨fun _ => cl, fun _ => N.2 (by rw [F]; simp)⟩, rfl⟩ (by simp [Past, fnext]) (fun x => by rw [h, sCF] at x; exact x.elim)
  case r4 => exact readF G L (by simp [Past, fnext])
  case r5 =>
    obtain ⟨rfl, O, N, h⟩ := L
    exact readF G ⟨O, N, .inr (.inl ⟨rfl, by simp only [finOf, h, or_true, ite_true]⟩), rfl⟩ (by simp [Past, fnext])
  case r6 k =>
    obtain ⟨rfl, O, N⟩ := L
    refine readF G ?_ ?_ <;> simp only [fnext] <;> split
    · rename_i h; exact ⟨rfl, O, N, h⟩
    · exact ⟨rfl, O, N⟩
    all_goals simp [Past]
  case r7 k =>
    obtain ⟨rfl, O, N, h⟩ := L
    have F : finOf s = none := fin_n (by rw [h]; decide) (by rw [h]; decide) (by rw [h]; decide)
    have F' : finOf { s with st := sR } = none := fin_n (show sR ≠ sC by decide) (show sR ≠ sN by decide) (show sR ≠ sF by decide)
    have cl := N.1 (by rw [h, ne_eq, sPF]; simp)
    exact writeF O.1 O.1 (fun _ => Iff.rfl) (fun x h => by rw [F] at h; cases h) ⟨fun h => by simp [O.1] at h, fun h => absurd F (G.2.1 h), G.2.2⟩ ⟨O, ⟨fun _ => cl, fun h => absurd F' h⟩, .inl rfl, rfl⟩ (by simp [Past, fnext]) (fun x => by rw [h, sPF] at x; exact x.elim)
  case r8 => exact readF G L (by simp [Past, fnext])
  case r9 => exact readF G L (by simp [Past, fnext])
  case r10 => obtain ⟨rfl, O, N⟩ := L; exact readF G ⟨O, N, .inr (.inr rfl)⟩ (by simp [Past, fnext])
  case g0 => exact readF G L (by simp [Past, fnext])
  case g1 =>
    obtain ⟨n, rfl, rfl, A⟩ := L
    split at hx
    · obtain ⟨rfl, rfl⟩ := fone hx; rename_i l; exact enterF G l (fun N => ⟨n, rfl, rfl, ⟨rfl, A.2⟩, N, by simp⟩) (by simp [Past, fnext])
    · simp at hx
  case g2 l k a =>
    obtain ⟨n, rfl, rfl, O, N, ha⟩ := L
    refine readF G ?_ ?_ <;> simp only [fnext] <;> split <;> (try split)
    · rename_i h; exact ⟨O, N, .inl ⟨by simp only [finOf, h, true_or, ite_true], rfl⟩⟩
    · rename_i h; exact ⟨O, N, .inl ⟨by simp only [finOf, h, or_true, ite_true], rfl⟩⟩
    · rename_i h h'; exact ⟨n, rfl, rfl, O, N, ha, h, h'⟩
    all_goals simp [Past]
  case g3 l k a =>
    obtain ⟨n, rfl, rfl, O, N, ha, n1, n2⟩ := L
    refine readF G ?_ ?_ <;> simp only [fnext] <;> split <;> (try split)
    · rename_i h; exact ⟨n, rfl, O, N, h⟩
    · rename_i h h'; exact ⟨O, N, .inr (.inr (.inr ⟨(ha h').resolve_right fun x => x (fin_n n1 n2 h), rfl⟩))⟩
    · rename_i h h'; exact ⟨n, rfl, rfl, O, N, fin_n n1 n2 h⟩
    all_goals simp [Past]
  case g4 k =>
    obtain ⟨n, rfl, O, N, h⟩ := L
    refine readF G ?_ ?_ <;> simp only [fnext] <;> split <;> rename_i e
    · exact ⟨n, rfl, O, N, h, by simpa using e⟩
    · exact ⟨n, rfl, O, N, h, by simpa using e⟩
    all_goals simp [Past]
  case g5 k =>
    obtain ⟨n, rfl, O, N, h, e⟩ := L
    refine readF G ?_ ?_ <;> simp only [fnext] <;> split <;> rename_i i
    · exact ⟨O, N, .inr (.inr (.inl ⟨_, by rw [fin_f h, ite_eq_right e], by unfold raiseV; rw [ite_eq_left i]⟩))⟩
    · exact ⟨O, N, .inr (.inr (.inl ⟨_, by rw [fin_f h, ite_eq_right e], by unfold raiseV; rw [ite_eq_right i]⟩))⟩
    all_goals simp [Past]
  case g6 k =>
    obtain ⟨n, rfl, O, N, h, e⟩ := L
    exact readF G ⟨O, N, .inr (.inl ⟨_, by rw [fin_f h, ite_eq_left e], rfl⟩), rfl⟩ (by simp [Past, fnext])
  case g7 => obtain ⟨n, rfl, rfl, H⟩ := L; exact readF G ⟨n, rfl, rfl, .inl H⟩ (by simp [Past, fnext])
  case g8 l k k2 => exact stepF_wait G L (by simpa using hx)
  case x k r => obtain ⟨O, N, F, i⟩ := L; exact exitF G O.1 N ⟨⟨by simp, O.2⟩, F⟩ (by simp [Past, i])
  case xe k e => obtain ⟨O, N, F⟩ := L; exact exitF G O.1 N ⟨⟨by simp, O.2⟩, F⟩ (by simp [Past, fnext])
  case xi k r => obtain ⟨O, N, F⟩ := L; exact exitF G O.1 N ⟨⟨by simp, O.2⟩, F⟩ (fun h => ⟨h.1, trivial⟩)
  case i r => exact readF G L (fun h => ⟨h.1, trivial⟩)
end
end PyLean.CoreLibs.FutMod
