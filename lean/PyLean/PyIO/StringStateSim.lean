import PyLean.PyIO.StringStateLemmas

/-!
Simulation of the list specification `SL` by the C `StringIO` with its representation
(`SX`, `PyIO/StringState.lean`) when no allocation fails: the accumulating and realized
states, the capacity and the cells are invisible.
-/

namespace PyLean.PyIO

open PyLean

namespace SX

open SL

/-- The realized buffer holds `t` (and is at least one cell longer, with room bounded
by the last resize). -/
def Real (x : St) (t : List Nat) : Prop :=
  x.mode = .realized ∧ x.size = t.length ∧ x.size < x.cap ∧ x.cap ≤ 2 * x.size + 8 ∧
  ∀ i, i < x.size → x.buf i = t[i]?

/-- The writer holds `t`. -/
def Acc (x : St) (t : List Nat) : Prop :=
  x.mode = .accum ∧ x.writer = some t ∧ x.size = t.length ∧ x.cap ≤ 8

/-- `x` represents `a`: same flags, position and configuration, and an open initialized
object holds `a.text`, accumulated or realized. -/
def Coh (x : St) (a : L) : Prop :=
  x.exact = a.exact ∧ x.ok = a.ok ∧ x.closed = a.closed ∧ x.pos = a.pos ∧ x.cfg = a.cfg ∧
  (x.ok = true → x.closed = false → Acc x a.text ∨ Real x a.text)

theorem not_big (n : Nat) (h : n < 2 ^ 55) : ¬ bigOverflow n := by
  unfold bigOverflow
  have hmax : ssizeMax = 9223372036854775807 := by decide
  rw [hmax, sizeMaxDiv4_eq]
  omega

theorem cells_real (x : St) (t : List Nat) (hsz : ∀ i, i < x.size → x.buf i = t[i]?)
    (hlen : x.size = t.length) : ∀ n a, a + n ≤ x.size → cells x a n = some (slice t a n) := by
  intro n
  induction n with
  | zero => intro a _; simp [cells, slice]
  | succ n ih =>
    intro a ha
    have h1 : a < t.length := by omega
    have hb : x.buf a = some t[a] := by rw [hsz a (by omega)]; simp [h1]
    simp only [cells, hb, ih (a + 1) (by omega)]
    simp only [slice, List.drop_eq_getElem_cons h1, List.take_succ_cons]

theorem slice_all (t : List Nat) : slice t 0 t.length = t := by simp [slice]

/-- `realize` succeeds and leaves a realized buffer holding the text. -/
theorem realize_coh (x : St) (t : List Nat) (hx : Acc x t ∨ Real x t) (ht : t.length < 2 ^ 53) :
    ∃ y, realize noFail x = (y, .ok ()) ∧ Real y t ∧ y.exact = x.exact ∧ y.ok = x.ok ∧
      y.closed = x.closed ∧ y.pos = x.pos ∧ y.cfg = x.cfg := by
  rcases hx with ⟨hm, hw, hs, hc⟩ | hr
  · have hne : x.mode ≠ .realized := by rw [hm]; decide
    obtain ⟨hbig, hok⟩ := resize_noFail { x with mode := .realized, writer := none } t.length
      (by simp; omega)
    obtain ⟨c, b, hres, h1, h2, h3⟩ := hok (not_big _ (by omega))
    refine ⟨{ x with mode := .realized, writer := none, cap := c,
                     buf := fun i => if i < t.length then t[i]? else b i }, ?_, ?_, rfl, rfl, rfl, rfl, rfl⟩
    · unfold realize
      simp only [hne, ↓reduceIte, hw, noFail, Bool.false_eq_true, and_false]
      rw [hres]
    · refine ⟨rfl, hs, by simp; omega, by simp; omega, ?_⟩
      intro i hi
      simp only [hs] at hi
      simp [hi]
  · refine ⟨x, ?_, hr, rfl, rfl, rfl, rfl, rfl⟩
    unfold realize
    simp [hr.1]

/-- The cells of a write (`writeRealized`) are those of `writeAt`. -/
theorem cells_write (b : Nat → Option Nat) (t d : List Nat) (size pos : Nat)
    (hb : ∀ i, i < size → b i = t[i]?) (hl : size = t.length) :
    ∀ i, i < max size (pos + d.length) →
      (if pos ≤ i ∧ i < pos + d.length then d[i - pos]?
       else if pos > size then (if size ≤ i ∧ i < pos then some 0 else b i) else b i) =
      (writeAt t pos d)[i]? := by
  intro i hi
  rw [getElem?_writeAt]
  by_cases h1 : pos ≤ i ∧ i < pos + d.length
  · simp only [h1, and_self, ↓reduceIte]
    have : ¬ i < pos := by omega
    simp [this, h1.2]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : i < pos
    · simp only [h2, ↓reduceIte]
      by_cases h3 : pos > size
      · simp only [h3, ↓reduceIte]
        by_cases h4 : size ≤ i
        · simp [h4, h2, show ¬ i < t.length by omega]
        · simp [h4, show i < t.length by omega, hb i (by omega)]
      · simp [h3, show i < t.length by omega, hb i (by omega)]
    · have h5 : ¬ i < pos + d.length := by omega
      have h6 : i < size := by omega
      simp only [h2, h5, ↓reduceIte, show ¬ pos > size by omega]
      exact hb i h6

/-- The two outcomes of `writeRealized` on a realized buffer below `2 ^ 55` cells. -/
theorem writeRealized_out (x : St) (t d : List Nat) (hr : Real x t) (hc : x.cap < 2 ^ 55) :
    (x.pos + d.length > x.size ∧ bigOverflow (x.pos + d.length) →
      writeRealized noFail x d = (x, .error bufTooLarge)) ∧
    (¬ (x.pos + d.length > x.size ∧ bigOverflow (x.pos + d.length)) →
      ∃ y, writeRealized noFail x d = (y, .ok ()) ∧ Real y (writeAt t x.pos d) ∧
        y.pos = x.pos + d.length ∧ y.exact = x.exact ∧ y.ok = x.ok ∧ y.closed = x.closed ∧
        y.cfg = x.cfg) := by
  obtain ⟨hm, hs, hlt, hcap, hb⟩ := hr
  obtain ⟨hbig, hok⟩ := resize_noFail x (x.pos + d.length) hc
  constructor
  · rintro ⟨h1, h2⟩
    unfold writeRealized
    simp only [h1, ↓reduceIte, hbig h2]
  · intro hn
    by_cases h1 : x.pos + d.length > x.size
    · have h2 : ¬ bigOverflow (x.pos + d.length) := fun h => hn ⟨h1, h⟩
      obtain ⟨c, b, hres, hc1, hc2, hc3⟩ := hok h2
      have hb' : ∀ i, i < x.size → b i = t[i]? := fun i hi => by rw [hc3 i (by omega)]; exact hb i hi
      by_cases h3 : x.pos > x.size
      · refine ⟨advance { x with cap := c, buf := fun i =>
            if x.pos ≤ i ∧ i < x.pos + d.length then d[i - x.pos]?
            else if x.size ≤ i ∧ i < x.pos then some 0 else b i } d.length,
          ?_, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, rfl, rfl, rfl, rfl⟩
        · unfold writeRealized
          simp only [h1, ↓reduceIte, hres, h3]
        all_goals simp only [advance]
        · exact hm
        · simp [length_writeAt, hs]
        · omega
        · omega
        · intro i hi
          rw [← cells_write b t d x.size x.pos hb' hs i (by omega)]
          simp [h3]
      · refine ⟨advance { x with cap := c, buf := fun i =>
            if x.pos ≤ i ∧ i < x.pos + d.length then d[i - x.pos]? else b i } d.length,
          ?_, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, rfl, rfl, rfl, rfl⟩
        · unfold writeRealized
          simp only [h1, ↓reduceIte, hres, h3]
        all_goals simp only [advance]
        · exact hm
        · simp [length_writeAt, hs]
        · omega
        · omega
        · intro i hi
          rw [← cells_write b t d x.size x.pos hb' hs i (by omega)]
          simp [h3]
    · have h3 : ¬ x.pos > x.size := by omega
      refine ⟨advance { x with buf := fun i =>
            if x.pos ≤ i ∧ i < x.pos + d.length then d[i - x.pos]? else x.buf i } d.length,
          ?_, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, rfl, rfl, rfl, rfl⟩
      · unfold writeRealized
        simp only [h1, ↓reduceIte, h3]
      all_goals simp only [advance]
      · exact hm
      · simp [length_writeAt, hs]
      · omega
      · omega
      · intro i hi
        rw [← cells_write x.buf t d x.size x.pos hb hs i (by omega)]
        simp [h3]

/-- `y` is `x` after a write: same flags, configuration `c`, position `p`, holding `u`. -/
def After (y x : St) (c : Cfg) (p : Nat) (u : List Nat) : Prop :=
  y.exact = x.exact ∧ y.ok = x.ok ∧ y.closed = x.closed ∧ y.cfg = c ∧ y.pos = p ∧ (Acc y u ∨ Real y u)

theorem real_cap (x : St) (t : List Nat) (hr : Real x t) (ht : t.length < 2 ^ 53) : x.cap < 2 ^ 55 := by
  obtain ⟨_, hs, _, hc, _⟩ := hr; omega

/-- The three outcomes of `write_str` on an open object that holds `t`. -/
theorem writeStr_out (x : St) (t obj : List Nat) (hx : Acc x t ∨ Real x t) (ht : t.length < 2 ^ 53)
    (hsm : x.mode = .accum → t.length + (decode x.cfg obj).2.length < 2 ^ 53) :
    ((x.pos : Int) > ssizeMax - (decode x.cfg obj).2.length →
      writeStr noFail x obj = ({ x with cfg := (decode x.cfg obj).1 },
        .error (.overflowError "new position too large"))) ∧
    (¬ (x.pos : Int) > ssizeMax - (decode x.cfg obj).2.length →
      x.pos + (decode x.cfg obj).2.length > t.length ∧ bigOverflow (x.pos + (decode x.cfg obj).2.length) →
      (writeStr noFail x obj).2 = .error bufTooLarge ∧
      After (writeStr noFail x obj).1 x (decode x.cfg obj).1 x.pos t) ∧
    (¬ (x.pos : Int) > ssizeMax - (decode x.cfg obj).2.length →
      ¬ (x.pos + (decode x.cfg obj).2.length > t.length ∧ bigOverflow (x.pos + (decode x.cfg obj).2.length)) →
      (writeStr noFail x obj).2 = .ok () ∧
      After (writeStr noFail x obj).1 x (decode x.cfg obj).1 (x.pos + (decode x.cfg obj).2.length)
        (writeAt t x.pos (decode x.cfg obj).2)) := by
  generalize hd : decode x.cfg obj = p at hsm ⊢
  obtain ⟨c, d⟩ := p
  simp only
  have hw : writeStr noFail x obj =
      if (x.pos : Int) > ssizeMax - d.length then ({ x with cfg := c }, .error (.overflowError "new position too large"))
      else if x.mode = .accum then
        if x.size = x.pos then
          match x.writer with
          | none => ({ x with cfg := c }, .error nullWriter)
          | some w => (advance { x with cfg := c, writer := some (w ++ d) } d.length, .ok ())
        else
          match realize noFail { x with cfg := c } with
          | (y, .error e) => (y, .error e)
          | (y, .ok ()) => writeRealized noFail y d
      else writeRealized noFail { x with cfg := c } d := by
    unfold writeStr
    simp only [hd, noFail, Bool.false_eq_true, and_false, ↓reduceIte]
    rfl
  rw [hw]
  simp only at hsm
  refine ⟨fun h => by rw [if_pos h], fun h1 h2 => ?_, fun h1 h2 => ?_⟩ <;> rw [if_neg h1]
  · -- the buffer overflows
    rcases hx with ⟨hm, hwr, hs, hc⟩ | hr
    · rw [if_pos hm]
      by_cases hp : x.size = x.pos
      · exfalso
        have := hsm hm
        exact not_big _ (by omega) h2.2
      · rw [if_neg hp]
        obtain ⟨y, hy, hry, he, hok, hcl, hpos, hcfg⟩ :=
          realize_coh { x with cfg := c } t (Or.inl ⟨hm, hwr, hs, hc⟩) ht
        have hpos' : y.pos = x.pos := hpos
        rw [hy]
        dsimp only
        have hyc := real_cap y t hry ht
        obtain ⟨hy1, _⟩ := writeRealized_out y t d hry hyc
        have hys : y.size = t.length := hry.2.1
        rw [hy1 (by rw [hpos', hys]; exact h2)]
        exact ⟨rfl, he, hok, hcl, hcfg, hpos', Or.inr hry⟩
    · have hm : ¬ x.mode = .accum := by rw [hr.1]; decide
      rw [if_neg hm]
      have hr' : Real { x with cfg := c } t := hr
      obtain ⟨hy1, _⟩ := writeRealized_out { x with cfg := c } t d hr' (real_cap x t hr ht)
      have hxs : x.size = t.length := hr.2.1
      rw [hy1 (by show x.pos + d.length > x.size ∧ _; rw [hxs]; exact h2)]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, Or.inr hr'⟩
  · -- success
    rcases hx with ⟨hm, hwr, hs, hc⟩ | hr
    · rw [if_pos hm]
      by_cases hp : x.size = x.pos
      · rw [if_pos hp, hwr]
        refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, Or.inl ⟨?_, ?_, ?_, ?_⟩⟩
        · simp [advance, hm]
        · simp [advance, ← hp, hs, writeAt_end]
        · simp [advance, length_writeAt]; omega
        · simp [advance]; omega
      · rw [if_neg hp]
        obtain ⟨y, hy, hry, he, hok, hcl, hpos, hcfg⟩ :=
          realize_coh { x with cfg := c } t (Or.inl ⟨hm, hwr, hs, hc⟩) ht
        have hpos' : y.pos = x.pos := hpos
        rw [hy]
        dsimp only
        have hyc := real_cap y t hry ht
        obtain ⟨_, hy2⟩ := writeRealized_out y t d hry hyc
        have hys : y.size = t.length := hry.2.1
        obtain ⟨z, hz, hrz, hzp, hze, hzo, hzc, hzcfg⟩ :=
          hy2 (by rw [hpos', hys]; exact h2)
        rw [hz]
        rw [hpos'] at hrz hzp
        exact ⟨rfl, by rw [hze, he], by rw [hzo, hok], by rw [hzc, hcl], by rw [hzcfg, hcfg], hzp, Or.inr hrz⟩
    · have hm : ¬ x.mode = .accum := by rw [hr.1]; decide
      rw [if_neg hm]
      have hr' : Real { x with cfg := c } t := hr
      obtain ⟨_, hy2⟩ := writeRealized_out { x with cfg := c } t d hr' (real_cap x t hr ht)
      have hxs : x.size = t.length := hr.2.1
      obtain ⟨z, hz, hrz, hzp, hze, hzo, hzc, hzcfg⟩ :=
        hy2 (by show ¬ (x.pos + d.length > x.size ∧ _); rw [hxs]; exact h2)
      rw [hz]
      exact ⟨rfl, hze, hzo, hzc, hzcfg, hzp, Or.inr hrz⟩

theorem length_slice (t : List Nat) (a n : Nat) (h : a + n ≤ t.length) : (slice t a n).length = n := by
  simp [slice]; omega

theorem readlineRaw_shape (A : Alloc) (y : St) (lim : Int) :
    (readlineRaw A y lim).1 = { y with pos := (readlineRaw A y lim).1.pos } := by
  unfold readlineRaw
  dsimp only
  repeat' split
  all_goals rfl

theorem readlineL_shape (a : L) (lim : Int) : (readlineL a lim).1 = { a with pos := (readlineL a lim).1.pos } := by
  unfold readlineL
  split <;> rfl

/-- `_stringio_readline` on a realized buffer is `SL.readlineL`. -/
theorem readlineRaw_real (y : St) (a : L) (hr : Real y a.text) (hpos : y.pos = a.pos) (hcfg : y.cfg = a.cfg)
    (lim : Int) : (readlineRaw noFail y lim).2 = (readlineL a lim).2 ∧
      (readlineRaw noFail y lim).1.pos = (readlineL a lim).1.pos := by
  obtain ⟨hm, hs, hlt, hcap, hb⟩ := hr
  unfold readlineRaw readlineL
  by_cases h1 : y.pos ≥ y.size
  · have h1' : a.pos ≥ a.text.length := by omega
    simp only [h1, h1', ↓reduceIte, true_and]
    exact hpos
  · have h1' : ¬ a.pos ≥ a.text.length := by omega
    simp only [h1, h1', ↓reduceIte]
    rw [hs, hpos]
    generalize hl : (if lim < 0 ∨ lim > ↑(a.text.length - a.pos) then a.text.length - a.pos else lim.toNat) = l
    have hle : a.pos + l ≤ a.text.length := by
      rw [← hl]; split <;> omega
    have hcp : ¬ a.pos + l ≥ y.cap := by omega
    simp only [hcp, ↓reduceIte]
    rw [cells_real y a.text hb hs l a.pos (by omega)]
    simp only
    have hk := findLineEnding_lineLen y.cfg (slice a.text a.pos l)
    rw [length_slice _ _ _ hle] at hk
    rw [hk, hcfg]
    simp only [noFail, Bool.false_eq_true, ↓reduceIte]
    refine ⟨?_, by simp⟩
    split <;> simp_all

/-- Coherence survives a change of position in both. -/
theorem coh_pos (x : St) (a : L) (h : Coh x a) (p : Nat) : Coh { x with pos := p } { a with pos := p } := by
  obtain ⟨he, hok, hcl, _, hcfg, hc⟩ := h
  exact ⟨he, hok, hcl, rfl, hcfg, hc⟩

/-- One step agrees: same result, and the new states are coherent. -/
def Sim (x : St) (a : L) (o : XOp) : Prop :=
  (step noFail x o).2 = (SL.step a o).2 ∧ Coh (step noFail x o).1 (SL.step a o).1

theorem open_size (x : St) (t : List Nat) (h : Acc x t ∨ Real x t) : x.size = t.length := by
  rcases h with h | h
  · exact h.2.2.1
  · exact h.2.1

theorem not_ok_t {α : Type} {b : Bool} (h : b = true) (t e : α) : (if (!b) = true then t else e) = e := by
  simp [h]
theorem not_ok_f {α : Type} {b : Bool} (h : b = false) (t e : α) : (if (!b) = true then t else e) = t := by
  simp [h]
theorem b_t {α : Type} {b : Bool} (h : b = true) (t e : α) : (if b = true then t else e) = t := by
  simp [h]
theorem b_f {α : Type} {b : Bool} (h : b = false) (t e : α) : (if b = true then t else e) = e := by
  simp [h]

/-- Split on `ok` and `closed` of both objects: the refusals agree. -/
theorem sim_checks (x : St) (a : L) (h : Coh x a) (rX : St × Py Val) (rA : L × Py Val)
    (hopen : x.ok = true → x.closed = false → rX.2 = rA.2 ∧ Coh rX.1 rA.1) :
    (if (!x.ok) = true then (x, .error uninitErr) else
      if x.closed = true then (x, .error SC.closedErr) else rX).2 =
    (if (!a.ok) = true then (a, .error uninitErr) else
      if a.closed = true then (a, .error SC.closedErr) else rA).2 ∧
    Coh (if (!x.ok) = true then (x, .error uninitErr) else
      if x.closed = true then (x, .error SC.closedErr) else rX).1
    (if (!a.ok) = true then (a, .error uninitErr) else
      if a.closed = true then (a, .error SC.closedErr) else rA).1 := by
  have H := h
  obtain ⟨he, hok, hcl, hpos, hcfg, hc⟩ := h
  by_cases hxo : x.ok = true
  · rw [not_ok_t hxo, not_ok_t (show a.ok = true by rw [← hok]; exact hxo)]
    by_cases hxc : x.closed = true
    · rw [b_t hxc, b_t (show a.closed = true by rw [← hcl]; exact hxc)]
      exact ⟨rfl, H⟩
    · have hxc' : x.closed = false := by simpa using hxc
      rw [b_f hxc', b_f (show a.closed = false by rw [← hcl]; exact hxc')]
      exact hopen hxo hxc'
  · have hxo' : x.ok = false := by simpa using hxo
    rw [not_ok_f hxo', not_ok_f (show a.ok = false by rw [← hok]; exact hxo')]
    exact ⟨rfl, H⟩

theorem sim_tell (x : St) (a : L) (h : Coh x a) : Sim x a .tell := by
  have H := h
  obtain ⟨he, hok, hcl, hpos, hcfg, hc⟩ := h
  simp only [Sim, step, SL.step, SX.stepWith, SL.stepWith]
  exact sim_checks x a H _ _ (fun _ _ => ⟨by simp [hpos], H⟩)

theorem sim_lineBuffering (x : St) (a : L) (h : Coh x a) : Sim x a .lineBuffering := by
  have H := h
  simp only [Sim, step, SL.step, SX.stepWith, SL.stepWith]
  exact sim_checks x a H _ _ (fun _ _ => ⟨rfl, H⟩)

theorem sim_newlines (x : St) (a : L) (h : Coh x a) : Sim x a .newlines := by
  have H := h
  obtain ⟨he, hok, hcl, hpos, hcfg, hc⟩ := h
  simp only [Sim, step, SL.step, SX.stepWith, SL.stepWith]
  exact sim_checks x a H _ _ (fun _ _ => by rw [hcfg]; split <;> exact ⟨rfl, H⟩)

theorem sim_closed (x : St) (a : L) (h : Coh x a) : Sim x a .closed := by
  have H := h
  obtain ⟨he, hok, hcl, hpos, hcfg, hc⟩ := h
  simp only [Sim, step, SL.step, SX.stepWith, SL.stepWith]
  by_cases hxo : x.ok = true
  · rw [not_ok_t hxo, not_ok_t (show a.ok = true by rw [← hok]; exact hxo)]
    exact ⟨by rw [hcl], H⟩
  · have hxo' : x.ok = false := by simpa using hxo
    rw [not_ok_f hxo', not_ok_f (show a.ok = false by rw [← hok]; exact hxo')]
    exact ⟨rfl, H⟩

theorem sim_seek (x : St) (a : L) (h : Coh x a) (p w : Int) : Sim x a (.seek p w) := by
  have H := h
  obtain ⟨he, hok, hcl, hpos, hcfg, hc⟩ := h
  simp only [Sim, step, SL.step, SX.stepWith, SL.stepWith]
  cases argSsize p with
  | error e => exact ⟨rfl, H⟩
  | ok p =>
    cases argCInt w with
    | error e => exact ⟨rfl, H⟩
    | ok w =>
      simp only
      refine sim_checks x a H _ _ (fun hxo hxc => ?_)
      have hsz := open_size x a.text (hc hxo hxc)
      split
      · exact ⟨rfl, H⟩
      · split
        · exact ⟨rfl, H⟩
        · split
          · exact ⟨rfl, H⟩
          · rw [show (if w = 1 then a.pos else if w = 2 then a.text.length else p.toNat) =
              (if w = 1 then x.pos else if w = 2 then x.size else p.toNat) by rw [hpos, hsz]]
            exact ⟨rfl, coh_pos x a H _⟩

theorem coh_of (y : St) (a : L) (x : St) (H : Coh x a) (he : y.exact = x.exact) (hok : y.ok = x.ok)
    (hcl : y.closed = x.closed) (hpos : y.pos = x.pos) (hcfg : y.cfg = x.cfg)
    (hc : Acc y a.text ∨ Real y a.text) : Coh y a := by
  obtain ⟨he', hok', hcl', hpos', hcfg', _⟩ := H
  exact ⟨he.trans he', hok.trans hok', hcl.trans hcl', hpos.trans hpos', hcfg.trans hcfg', fun _ _ => hc⟩

theorem sim_read (x : St) (a : L) (h : Coh x a) (hs : a.text.length < 2 ^ 53) (size : Option Int) :
    Sim x a (.read size) := by
  have H := h
  obtain ⟨he, hok, hcl, hpos, hcfg, hc⟩ := h
  simp only [Sim, step, SL.step, SX.stepWith, SL.stepWith]
  cases optSsize (-1) size with
  | error e => exact ⟨rfl, H⟩
  | ok sz =>
    simp only
    refine sim_checks x a H _ _ (fun hxo hxc => ?_)
    have hx := hc hxo hxc
    have hsz := open_size x a.text hx
    rw [show ((a.text.length : Int) - (a.pos : Int)) = (x.size : Int) - (x.pos : Int) by rw [hsz, hpos]]
    generalize hS : (if sz < 0 ∨ sz > (x.size : Int) - (x.pos : Int) then
      (if (x.size : Int) - (x.pos : Int) < 0 then 0 else (x.size : Int) - (x.pos : Int)) else sz) = S
    by_cases hf : x.mode = .accum ∧ x.pos = 0 ∧ S = (x.size : Int) - (x.pos : Int)
    · rw [if_pos hf]
      rcases hx with ⟨hm, hw, hs', hcap⟩ | hr
      · simp only [makeIntermediate, hw, noFail, Bool.false_eq_true, and_false, ↓reduceIte]
        refine ⟨?_, ⟨he, hok, hcl, ?_, hcfg, fun _ _ => Or.inl ⟨rfl, rfl, hs', hcap⟩⟩⟩
        · have h0 : a.pos = 0 := by rw [← hpos]; exact hf.2.1
          have hS' : S.toNat = a.text.length := by omega
          rw [h0, hS', slice_all]
        · show x.size = a.pos + S.toNat
          omega
      · exact absurd (hr.1 ▸ hf.1) (by decide)
    · rw [if_neg hf]
      obtain ⟨y, hy, hry, hye, hyo, hyc, hyp, hycfg⟩ := realize_coh x a.text hx hs
      rw [hy]
      dsimp only
      have Hy := coh_of y a x H hye hyo hyc hyp hycfg (Or.inr hry)
      rw [show a.pos + S.toNat = y.pos + S.toNat by rw [hyp, hpos]]
      refine ⟨?_, coh_pos y a Hy _⟩
      unfold fromCells
      by_cases hz : S.toNat = 0
      · simp [hz, slice]
      · simp only [hz, ↓reduceIte]
        have hle : y.pos + S.toNat ≤ y.size := by
          rw [hyp, hry.2.1, ← hsz]
          rw [← hS] at hz
          split at hz
          · split at hz <;> omega
          · omega
        rw [cells_real y a.text hry.2.2.2.2 hry.2.1 _ _ hle]
        simp [noFail, hyp, hpos]

theorem coh_after (y x : St) (a : L) (c : Cfg) (p : Nat) (u : List Nat) (H : Coh x a)
    (hA : After y x c p u) : Coh y { a with cfg := c, text := u, pos := p } := by
  obtain ⟨he, hok, hcl, _, _, _⟩ := H
  obtain ⟨he', hok', hcl', hc', hp', hu⟩ := hA
  exact ⟨he'.trans he, hok'.trans hok, hcl'.trans hcl, hp', hc', fun _ _ => hu⟩

theorem sim_write (x : St) (a : L) (h : Coh x a) (obj : List Nat) (hs : Small0 a (.write obj)) :
    Sim x a (.write obj) := by
  have H := h
  obtain ⟨he, hok, hcl, hpos, hcfg, hc⟩ := h
  obtain ⟨hs1, hs2⟩ := hs
  have hsm := hs2 obj rfl
  simp only [Sim, step, SL.step, SX.stepWith, SL.stepWith]
  refine sim_checks x a H _ _ (fun hxo hxc => ?_)
  by_cases hl : obj.length > 0
  · rw [if_pos hl, if_pos hl]
    have hx := hc hxo hxc
    have hsz := open_size x a.text hx
    obtain ⟨o1, o2, o3⟩ := writeStr_out x a.text obj hx hs1 (fun _ => by rw [hcfg]; exact hsm)
    rw [← hcfg]
    generalize hW : writeStr noFail x obj = W at o1 o2 o3
    generalize hd : decode x.cfg obj = p at o1 o2 o3 ⊢
    obtain ⟨c, d⟩ := p
    obtain ⟨y, r⟩ := W
    simp only at o1 o2 o3 ⊢
    rw [← hpos, ← hsz]
    by_cases c1 : (x.pos : Int) > ssizeMax - d.length
    · rw [if_pos c1]
      have := o1 c1
      simp only [Prod.mk.injEq] at this
      obtain ⟨rfl, rfl⟩ := this
      refine ⟨rfl, ?_⟩
      exact coh_after _ x a c x.pos a.text H ⟨rfl, rfl, rfl, rfl, rfl, hx⟩
    · rw [if_neg c1]
      by_cases c2 : x.pos + d.length > x.size ∧ bigOverflow (x.pos + d.length)
      · rw [if_pos c2]
        obtain ⟨r2, af⟩ := o2 c1 (by rw [← hsz]; exact c2)
        subst r2
        exact ⟨rfl, coh_after y x a c x.pos a.text H af⟩
      · rw [if_neg c2]
        obtain ⟨r3, af⟩ := o3 c1 (by rw [← hsz]; exact c2)
        subst r3
        exact ⟨rfl, coh_after y x a c (x.pos + d.length) _ H af⟩
  · rw [if_neg hl, if_neg hl]
    exact ⟨rfl, H⟩

theorem sim_truncate (x : St) (a : L) (h : Coh x a) (hs : a.text.length < 2 ^ 53) (pos : Option Int) :
    Sim x a (.truncate pos) := by
  have H := h
  obtain ⟨he, hok, hcl, hpos, hcfg, hc⟩ := h
  simp only [Sim, step, SL.step, SX.stepWith, SL.stepWith]
  refine sim_checks x a H _ _ (fun hxo hxc => ?_)
  have hx := hc hxo hxc
  have hsz := open_size x a.text hx
  simp only [← hpos]
  rcases pos with _ | v <;> dsimp only
  rotate_left
  rcases asLong v with e | n
  · exact ⟨rfl, H⟩
  rotate_left
  generalize ((x.pos : Nat) : Int) = n
  all_goals
    try dsimp only
    split
    · exact ⟨rfl, H⟩
    · rename_i hn
      by_cases hlt : n < x.size
      · rw [if_pos hlt]
        obtain ⟨y, hy, hry, hye, hyo, hyc, hyp, hycfg⟩ := realize_coh x a.text hx hs
        rw [hy]
        dsimp only
        have hyc' := real_cap y a.text hry hs
        have hys : y.size = a.text.length := hry.2.1
        obtain ⟨_, hok2⟩ := resize_noFail y n.toNat hyc'
        obtain ⟨c, b, hres, hc1, hc2, hc3⟩ := hok2 (not_big _ (by omega))
        rw [hres]
        refine ⟨rfl, ?_⟩
        have hnl : n.toNat < a.text.length := by omega
        refine coh_after _ x a a.cfg x.pos _ H ⟨hye, hyo, hyc, hycfg.trans hcfg, hyp, Or.inr ?_⟩
        refine ⟨hry.1, ?_, hc1, hc2, ?_⟩
        · simp; omega
        · intro i hi
          simp only at hi ⊢
          rw [hc3 i (by omega), hry.2.2.2.2 i (by omega), List.getElem?_take]
          simp [hi]
      · rw [if_neg hlt]
        rw [List.take_of_length_le (by omega)]
        exact ⟨rfl, coh_pos x a H x.pos⟩

theorem sim_getvalue (x : St) (a : L) (h : Coh x a) : Sim x a .getvalue := by
  have H := h
  obtain ⟨he, hok, hcl, hpos, hcfg, hc⟩ := h
  simp only [Sim, step, SL.step, SX.stepWith, SL.stepWith]
  refine sim_checks x a H _ _ (fun hxo hxc => ?_)
  rcases hc hxo hxc with ⟨hm, hw, hs', hcap⟩ | hr
  · rw [if_pos hm]
    simp only [makeIntermediate, hw, noFail, Bool.false_eq_true, and_false, ↓reduceIte]
    exact ⟨by first | rfl | trivial, ⟨he, hok, hcl, hpos, hcfg, fun _ _ => Or.inl ⟨rfl, rfl, hs', hcap⟩⟩⟩
  · rw [if_neg (by rw [hr.1]; decide)]
    refine ⟨?_, H⟩
    unfold fromCells
    by_cases hz : x.size = 0
    · have : a.text = [] := List.eq_nil_of_length_eq_zero (by rw [← hr.2.1]; exact hz)
      simp [hz, this]
    · simp only [hz, ↓reduceIte]
      rw [cells_real x a.text hr.2.2.2.2 hr.2.1 _ _ (by omega), hr.2.1, slice_all]
      simp [noFail]

theorem sim_close (x : St) (a : L) (h : Coh x a) : Sim x a .close := by
  obtain ⟨he, hok, hcl, hpos, hcfg, hc⟩ := h
  simp only [Sim, step, SL.step, SX.stepWith, SL.stepWith, close, resize0_eq]
  obtain ⟨f1, f2, f3, _, _, _, f7, f8⟩ := r0_fields { x with closed := true }
  refine ⟨by first | rfl | trivial, f1.trans he, f2.trans hok, f3, f7.trans hpos, ?_, fun _ h2 => ?_⟩
  · simp only [show (r0 { x with closed := true }).cfg = a.cfg from f8.trans hcfg]
  · simp only [f3] at h2; exact absurd h2 (by decide)

theorem sim_next (x : St) (a : L) (h : Coh x a) (hs : a.text.length < 2 ^ 53) : Sim x a .next := by
  have H := h
  obtain ⟨he, hok, hcl, hpos, hcfg, hc⟩ := h
  simp only [Sim, step, SL.step, SX.stepWith, SL.stepWith]
  refine sim_checks x a H _ _ (fun hxo hxc => ?_)
  obtain ⟨y, hy, hry, hye, hyo, hyc, hyp, hycfg⟩ := realize_coh x a.text (hc hxo hxc) hs
  rw [hy]
  dsimp only
  have Hy := coh_of y a x H hye hyo hyc hyp hycfg (Or.inr hry)
  have hsel : (if y.exact = true then readlineRaw noFail y (-1) else readline (runHook noFail) noFail y .none) =
      readlineRaw noFail y (-1) := by
    split
    · rfl
    · unfold readline
      have hyo' : y.ok = true := hyo.trans hxo
      have hyc' : y.closed = false := hyc.trans hxc
      simp only [convSize, hyo', hyc', Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      unfold realize
      simp [hry.1]
  rw [hsel]
  obtain ⟨h1, h2⟩ := readlineRaw_real y a hry (hyp.trans hpos) (hycfg.trans hcfg) (-1)
  have e1 := readlineRaw_shape noFail y (-1)
  have e2 := readlineL_shape a (-1)
  generalize readlineRaw noFail y (-1) = R at h1 h2 e1 ⊢
  generalize readlineL a (-1) = Q at h1 h2 e2 ⊢
  obtain ⟨y', r⟩ := R
  obtain ⟨a', q⟩ := Q
  simp only at h1 h2 e1 e2 ⊢
  subst h1
  have Hc : Coh y' a' := by rw [e1, e2, h2]; exact coh_pos y a Hy _
  cases r with
  | error e => exact ⟨rfl, Hc⟩
  | ok v =>
    simp only
    split
    · exact ⟨rfl, Hc⟩
    · exact ⟨rfl, Hc⟩

/-- `__init__` with a valid `newline` and no failing allocation: the resized, emptied
object `z` with the new configuration, then the write of `value` or a fresh writer. -/
theorem init_noFail (x : St) (v nl cstr : Option (List Nat)) (hn : newlineCStr nl = .ok cstr)
    (hb : ¬ badNewline cstr = true) :
    ∃ z : St, z.exact = x.exact ∧ z.ok = false ∧ z.closed = x.closed ∧
      z.cfg = initCfg { x.cfg with readnl := none, writenl := none, hasDecoder := false } cstr ∧
      1 < z.cap ∧ z.cap ≤ 4 ∧ z.size = 0 ∧
      init noFail x v nl =
        (match (if (v.getD []).length > 0 then writeStr noFail { z with mode := .realized, pos := 0 } (v.getD [])
            else ({ z with writer := some [], mode := .accum }, .ok ()) : St × Py Unit) with
          | (y, .error e) => (y, .error e)
          | (y, .ok ()) => ({ y with pos := 0, closed := false, ok := true }, .ok .none)) := by
  unfold init
  rw [hn]
  simp only [hb, ↓reduceIte, noFail, Bool.false_eq_true, and_false, resize0_eq]
  refine ⟨_, ?_, ?_, ?_, ?_, (r0_cap _).1, (r0_cap _).2, ?_, rfl⟩
  all_goals
    simp only [r0_exact, r0_ok, r0_closed, r0_size, r0_cfg]
  all_goals (cases cstr <;> simp only [initCfg] <;> (try split) <;> simp_all)
theorem sim_init (x : St) (a : L) (h : Coh x a) (v nl : Option (List Nat)) : Sim x a (.init v nl) := by
  have H := h
  obtain ⟨he, hok, hcl, hpos, hcfg, hc⟩ := h
  simp only [Sim, step, SL.step, SX.stepWith, SL.stepWith]
  cases hn : newlineCStr nl with
  | error e =>
    unfold init; rw [hn]; exact ⟨rfl, H⟩
  | ok cstr =>
    dsimp only
    by_cases hb : badNewline cstr = true
    · unfold init; rw [hn]; simp only [hb, ↓reduceIte]; exact ⟨by first | rfl | trivial, H⟩
    · rw [if_neg hb]
      obtain ⟨z, z1, z2, z3, z4, z5, z6, z7, hi⟩ := init_noFail x v nl cstr hn hb
      rw [hi, ← hcfg, ← z4]
      generalize v.getD [] = w
      by_cases hl : w.length > 0
      · rw [if_pos hl, if_pos hl]
        have hR : Real { z with mode := .realized, pos := 0 } [] := ⟨rfl, z7, by simp; omega, by simp; omega,
          fun i hi => by simp at hi; omega⟩
        obtain ⟨o1, o2, o3⟩ := writeStr_out { z with mode := .realized, pos := 0 } [] w (Or.inr hR)
          (by simp) (fun hm => by simp at hm)
        generalize hW : writeStr noFail { z with mode := .realized, pos := 0 } w = W at o1 o2 o3
        simp only at o1 o2 o3
        generalize hd : decode z.cfg w = p at o1 o2 o3 ⊢
        obtain ⟨c, d⟩ := p
        obtain ⟨y, r⟩ := W
        simp only at o1 o2 o3 ⊢
        have hmax : ssizeMax = 9223372036854775807 := by decide
        by_cases c1 : ((0 : Nat) : Int) > ssizeMax - d.length
        · have := o1 c1
          simp only [Prod.mk.injEq] at this
          obtain ⟨rfl, rfl⟩ := this
          have c1' : (d.length : Int) > ssizeMax ∨ bigOverflow d.length := Or.inl (by omega)
          rw [if_pos c1', if_pos (show (d.length : Int) > ssizeMax by omega)]
          exact ⟨rfl, z1.trans he, z2, z3.trans hcl, rfl, rfl, fun h1 _ => by simp [z2] at h1⟩
        · by_cases c2 : 0 + d.length > ([] : List Nat).length ∧ bigOverflow (0 + d.length)
          · obtain ⟨r2, af⟩ := o2 c1 c2
            subst r2
            have c1' : (d.length : Int) > ssizeMax ∨ bigOverflow d.length := Or.inr (by simpa using c2.2)
            rw [if_pos c1', if_neg (show ¬ (d.length : Int) > ssizeMax by omega)]
            obtain ⟨y1, y2, y3, y4, y5, _⟩ := af
            exact ⟨rfl, y1.trans (z1.trans he), y2.trans z2, y3.trans (z3.trans hcl), y5, y4,
              fun h1 _ => by simp [y2, z2] at h1⟩
          · obtain ⟨r3, af⟩ := o3 c1 c2
            subst r3
            have c1' : ¬ ((d.length : Int) > ssizeMax ∨ bigOverflow d.length) := by
              rintro (h1 | h1)
              · omega
              · exact c2 ⟨by simp; exact (Nat.pos_of_ne_zero (fun h0 => by
                  rw [h0] at h1; exact not_big 0 (by decide) h1)), by simpa using h1⟩
            rw [if_neg c1']
            obtain ⟨y1, y2, y3, y4, y5, y6⟩ := af
            have hwd : writeAt [] 0 d = d := by simpa using writeAt_end [] d
            rw [hwd] at y6
            exact ⟨rfl, y1.trans (z1.trans he), rfl, rfl, rfl, y4, fun _ _ => y6⟩
      · rw [if_neg hl, if_neg hl]
        exact ⟨rfl, z1.trans he, rfl, rfl, rfl, rfl, fun _ _ => Or.inl ⟨rfl, rfl, z7, by simp; omega⟩⟩

/-- A hook action agrees, with or without the (unused) hook runner. -/
theorem sim_hop (x : St) (a : L) (h : Coh x a) (o : HOp) (hs : Small0 a o.toX) : Sim x a o.toX := by
  cases o with
  | init v nl => exact sim_init x a h v nl
  | read n => exact sim_read x a h hs.1 n
  | write s => exact sim_write x a h s hs
  | seek p => exact sim_seek x a h p 0
  | close => exact sim_close x a h

theorem stepB_toX (x : St) (o : HOp) :
    SX.stepWith (fun x _ => x) noFail x o.toX = step noFail x o.toX := by
  cases o <;> rfl

theorem stepBL_toX (a : L) (o : HOp) : SL.stepWith (fun a _ => a) a o.toX = SL.step a o.toX := by
  cases o <;> rfl

/-- `__index__`'s actions keep the two objects coherent. -/
theorem hook_sim (hook : List HOp) : ∀ (x : St) (a : L), Coh x a → HookFits a hook →
    Coh (runHook noFail x hook) (runHookL a hook) ∧ (runHookL a hook).text.length < 2 ^ 53 := by
  induction hook with
  | nil => intro x a h hf; exact ⟨h, hf⟩
  | cons o t ih =>
    intro x a h hf
    simp only [runHook, runHookL]
    rw [stepB_toX, stepBL_toX]
    have hf' := hf.2
    rw [stepBL_toX] at hf'
    exact ih _ _ (sim_hop x a h o hf.1).2 hf'

/-- The conversion of the `readline` argument agrees, `__index__` included. -/
theorem conv_sim (x : St) (a : L) (H : Coh x a) (size : SArg)
    (hs : ∀ hook r, size = .index hook r → HookFits a hook) (ht : a.text.length < 2 ^ 53) :
    (convSize (runHook noFail) x size).2 = (sizeArg runHookL a size).2 ∧
    Coh (convSize (runHook noFail) x size).1 (sizeArg runHookL a size).1 ∧
    (sizeArg runHookL a size).1.text.length < 2 ^ 53 := by
  cases size with
  | none => exact ⟨rfl, H, ht⟩
  | int v =>
    refine ⟨?_, H, ht⟩
    by_cases hv : ssizeMin ≤ v ∧ v ≤ ssizeMax
    · simp [convSize, sizeArg, optSsize, InSsize, hv]
    · simp [convSize, sizeArg, optSsize, InSsize, hv]
  | noIndex t => exact ⟨rfl, H, ht⟩
  | index hook r =>
    obtain ⟨hc, hl⟩ := hook_sim hook x a H (hs hook r rfl)
    cases r with
    | raise => exact ⟨rfl, hc, hl⟩
    | nonInt t => exact ⟨rfl, hc, hl⟩
    | val v => exact ⟨rfl, hc, hl⟩

theorem sim_readline (x : St) (a : L) (h : Coh x a) (size : SArg) (hs : Small a (.readline size)) :
    Sim x a (.readline size) := by
  simp only [Sim, step, SL.step, SX.stepWith, SL.stepWith, readline]
  obtain ⟨c1, c2, c3⟩ := conv_sim x a h size (fun hook r he => hs.2 hook r (by rw [he])) hs.1.1
  generalize convSize (runHook noFail) x size = C at c1 c2 c3 ⊢
  generalize sizeArg runHookL a size = D at c1 c2 c3 ⊢
  obtain ⟨x, r⟩ := C
  obtain ⟨a, q⟩ := D
  simp only at c1 c2 c3 ⊢
  subst c1
  have H := c2
  obtain ⟨he, hok, hcl, hpos, hcfg, hc⟩ := c2
  cases r with
  | error e => exact ⟨rfl, H⟩
  | ok sz =>
    simp only
    refine sim_checks x a H _ _ (fun hxo hxc => ?_)
    obtain ⟨y, hy, hry, hye, hyo, hyc, hyp, hycfg⟩ := realize_coh x a.text (hc hxo hxc) c3
    rw [hy]
    dsimp only
    have Hy := coh_of y a x H hye hyo hyc hyp hycfg (Or.inr hry)
    obtain ⟨h1, h2⟩ := readlineRaw_real y a hry (hyp.trans hpos) (hycfg.trans hcfg) sz
    refine ⟨h1, ?_⟩
    rw [readlineRaw_shape, readlineL_shape, h2]
    exact coh_pos y a Hy _

theorem step_sim (x : St) (a : L) (o : XOp) (h : Coh x a) (hs : Small a o) : Sim x a o := by
  cases o with
  | init v nl => exact sim_init x a h v nl
  | read s => exact sim_read x a h hs.1.1 s
  | readline s => exact sim_readline x a h s hs
  | write s => exact sim_write x a h s hs.1
  | seek p w => exact sim_seek x a h p w
  | tell => exact sim_tell x a h
  | truncate p => exact sim_truncate x a h hs.1.1 p
  | getvalue => exact sim_getvalue x a h
  | close => exact sim_close x a h
  | next => exact sim_next x a h hs.1.1
  | closed => exact sim_closed x a h
  | lineBuffering => exact sim_lineBuffering x a h
  | newlines => exact sim_newlines x a h

theorem runOps_sim (ops : List XOp) : ∀ (x : St) (a : L), Coh x a → Fits a ops →
    runOps noFail x ops = SL.runOps a ops := by
  induction ops with
  | nil => intro x a _ _; rfl
  | cons o os ih =>
    intro x a h hf
    obtain ⟨h1, h2⟩ := step_sim x a o h hf.1
    simp only [runOps, SL.runOps]
    rw [h1, ih _ _ h2 hf.2]

theorem new_coh (exact : Bool) : ∃ x, new noFail exact = .ok x ∧ Coh x (L.new exact) :=
  ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, fun h _ => by simp at h⟩

end SX

end PyLean.PyIO
