import PyLean.CoreLibs.HttpMod.ReadLaws

/-! `readinto` and `readline` over chunks; the law about any order of calls; bodies with a length. -/

namespace PyLean.CoreLibs.HttpMod

open PyLean PyLean.CoreLibs.Cli
set_option linter.unusedSectionVars false

section
variable {ω U α β : Type} {W : World ω U} {u : U} {rest : ω → Bytes}

/-- `_safe_readinto` of the part of the buffer after `v`, for `c.length` bytes, that are there. -/
theorem into_ev (S : Stream W u rest) {s : RS ω U} {c w v r : Bytes} {off len : Nat} (hu : s.r.fp = some u) (hl : len = c.length) (hr : c.length ≤ r.length) (ho : off = v.length) (hb : s.buf = v ++ r) (h : rest s.ext = c ++ w) :
    ∃ e, safeInto W off len s = (.ok (c.length : Int), { s with buf := v ++ c ++ r.drop c.length, ext := e }) ∧ rest e = w := by
  subst hl; subst ho
  obtain ⟨e, h1, h2⟩ := S.readinto c.length s.ext
  rw [h, List.take_left] at h1; rw [h, List.drop_left] at h2
  refine ⟨e, ?_, h2⟩
  have g : intoAt W v.length c.length s = (.ok (c.length : Int), { s with buf := v ++ c ++ r.drop c.length, ext := e }) := by
    unfold intoAt; rw [ev_bind (ev_fp (f := fun u => W.readinto u c.length) hu h1)]
    show ((.ok (c.length : Int), _) : Out (Exc U) (RS ω U) Int) = _
    congr 1
    show ({ s with buf := s.buf.take v.length ++ c.take c.length ++ s.buf.drop (v.length + (c.take c.length).length), ext := e } : RS ω U) = _
    rw [List.take_length, hb, List.take_left, List.drop_append]
    simp
  unfold safeInto; rw [ev_bind g, if_neg (by omega)]; rfl
theorem intoLoop_ev (S : Stream W u rest) (hs : Sane W) (after : Bytes) : ∀ (n : Nat) (v r : Bytes) (s : RS ω U) (d : Bytes), s.r.chunked = some true → s.r.method ≠ some (cs "HEAD") → s.r.fp = some u → (rest s.ext).length < W.fuel → (rest s.ext).length < n → s.buf = v ++ r → Inside W rest s d after →
    ∃ s', intoLoop W n v.length r.length v.length s = (.ok ((v ++ d.take r.length).length : Int), s') ∧ On W u rest s' (d.drop r.length) after ∧ s'.buf = v ++ d.take r.length ++ r.drop (d.take r.length).length
  | 0, _, _, _, _, _, _, _, _, hn, _, _ => by omega
  | n + 1, v, r, s, d, h1, h2, hu, hf, hn, hb, hi => by
    unfold intoLoop; dsimp only
    rcases left_ev S hs.1 hs.2 hu hf hi with ⟨c, x, w, d', e, e1, hc, hw, hl, hx, he, rfl⟩ | ⟨rfl, e, e1, hw⟩
    · rw [ev_bind (ev_part _ e1)]; dsimp only
      have hc' : 0 < c.length := List.length_pos_iff.2 hc
      by_cases ha : r.length ≤ c.length
      · rw [if_pos (by omega)]
        obtain ⟨e2, g1, g2⟩ := into_ev S (s := { s with r := { s.r with chunkLeft := some (c.length : Int) }, ext := e }) (c := c.take r.length) (w := c.drop r.length ++ (x ++ w)) (v := v) (r := r) (off := v.length) (len := r.length) hu (by rw [List.length_take]; omega)
          (by rw [List.length_take]; omega) rfl hb (by show rest e = _; rw [hw, ← List.append_assoc (c.take _), List.take_append_drop])
        rw [ev_bind (ev_part _ g1)]
        have ht : (c ++ d').take r.length = c.take r.length := List.take_append_of_le_length ha
        have hd : (c ++ d').drop r.length = c.drop r.length ++ d' := List.drop_append_of_le_length ha
        have hk : (c.take r.length).length = r.length := by rw [List.length_take]; omega
        rw [ht, hd]
        refine ⟨{ s with r := { s.r with chunkLeft := some ((c.length : Int) - (c.take r.length).length) }, buf := v ++ c.take r.length ++ r.drop (c.take r.length).length, ext := e2 }, ?_, ⟨h1, h2, .inl ⟨hu, ?_, .inr ⟨c.drop r.length, x, w, d', ?_, g2, hx, he, rfl⟩⟩⟩, rfl⟩
        · show ((.ok ((v.length : Int) + (c.take r.length).length), _) : Out (Exc U) (RS ω U) Int) = _
          rw [List.length_append]; rfl
        · show (rest e2).length < _; rw [g2]; rw [hw] at hl; simp at hl ⊢; omega
        · rw [List.length_drop]; show some _ = some _; congr 1; omega
      · rw [if_neg (by omega), if_pos (by omega : (0 : Int) ≤ c.length)]
        obtain ⟨e2, g1, g2⟩ := into_ev S (s := { s with r := { s.r with chunkLeft := some (c.length : Int) }, ext := e }) (c := c) (w := x ++ w) (v := v) (r := r) (off := v.length) (len := (c.length : Int).toNat) hu (by omega) (by omega) rfl hb hw
        rw [ev_bind (ev_part _ g1)]
        have l2 : (rest e2).length < (rest e).length := by rw [g2, hw]; simp; omega
        obtain ⟨s', g3, g4, g5⟩ := intoLoop_ev S hs after n (v ++ c) (r.drop c.length) { s with r := { s.r with chunkLeft := some 0 }, buf := v ++ c ++ r.drop c.length, ext := e2 } d' h1 h2 hu (by show (rest e2).length < _; omega) (by show (rest e2).length < _; omega) rfl
          (.inr ⟨[], x, w, d', rfl, by simpa using g2, hx, he, rfl⟩)
        have ht : (c ++ d').take r.length = c ++ d'.take (r.drop c.length).length := by rw [List.take_append, List.take_of_length_le (by omega), List.length_drop]
        have hd : (c ++ d').drop r.length = d'.drop (r.drop c.length).length := by rw [List.drop_append, List.drop_of_length_le (by omega), List.length_drop]; rfl
        rw [ht, hd]
        refine ⟨s', ?_, g4, ?_⟩
        · have a1 : v.length + min (c.length : Int).toNat r.length = (v ++ c).length := by simp; omega
          have a2 : r.length - (c.length : Int).toNat = (r.drop c.length).length := by rw [List.length_drop]; omega
          have a3 : (v.length : Int) + c.length = ((v ++ c).length : Nat) := by simp
          rw [bind_run]; dsimp only [setR, setH]; rw [a1, a2, a3, g3, List.append_assoc]
        · rw [g5]; simp only [List.append_assoc, List.drop_drop, List.length_append]
    · rw [ev_bind (ev_part _ e1)]
      refine ⟨{ s with r := { s.r with chunkLeft := none, fp := none }, ext := e }, ?_, ⟨h1, h2, .inr ⟨rfl, by simp, hw⟩⟩, ?_⟩
      · simp [pure_run]
      · simpa using hb
/-- `readinto(b)` takes as many bytes as `b` has room for, and puts them at its start; the rest of `b` stays. -/
theorem readinto_law (S : Stream W u rest) (hs : Sane W) {s : RS ω U} {d after : Bytes} (h : On W u rest s d after) :
    ∃ s', readinto W s = (.ok ((d.take s.buf.length).length : Int), s') ∧ On W u rest s' (d.drop s.buf.length) after ∧ s'.buf = d.take s.buf.length ++ s.buf.drop (d.take s.buf.length).length := by
  obtain ⟨h1, h2, ⟨hu, hf, hi⟩ | ⟨hu, rfl, hr⟩⟩ := h
  · obtain ⟨s', g1, g2, g3⟩ := intoLoop_ev S hs after W.fuel [] s.buf s d h1 h2 hu hf hf rfl hi
    refine ⟨s', ?_, g2, g3⟩
    have hh : isHead s.r = false := by unfold isHead; simpa using h2
    unfold readinto; rw [bind_run]; dsimp only [getH]
    rw [if_neg (by simp [hu]), if_neg (by simp [hh]), if_pos (by simp [h1])]
    unfold intoChunked known; rw [bind_run, bind_run]; dsimp only [getH]; rw [if_neg (by simp [h1]), pure_run]
    exact g1
  · refine ⟨s, ?_, ⟨h1, h2, .inr ⟨hu, by simp, hr⟩⟩, by simp⟩
    unfold readinto; rw [bind_run]; dsimp only [getH]; rw [if_pos hu, pure_run]; simp

/-! ### Lines -/

theorem upto_none {l : Bytes} (h : 10 ∉ l) (w : Bytes) : upto (l ++ w) = l ++ upto w := by
  induction l with
  | nil => rfl
  | cons c l ih => simp only [List.cons_append, upto]; rw [if_neg (fun e => h (by simp [e])), ih (fun e => h (by simp [e]))]
/-- The next line of `d`, but not more than `limit` bytes if that is not negative. -/
def lineN (limit : Int) (d : Bytes) : Bytes := if limit < 0 then upto d else (upto d).take limit.toNat
def restN (limit : Int) (d : Bytes) : Bytes := d.drop (lineN limit d).length
theorem upto_prefix : ∀ d : Bytes, upto d ++ d.drop (upto d).length = d
  | [] => rfl
  | c :: l => by
    unfold upto; split
    · rename_i h; subst h; simp
    · simp [upto_prefix l]
theorem take_drop_len (x t : Bytes) (k : Nat) : x.take k ++ (x ++ t).drop (x.take k).length = x ++ t := by
  rw [List.drop_append_of_le_length (by rw [List.length_take]; omega), ← List.append_assoc]
  congr 1
  rw [List.length_take]
  rcases Nat.le_total k x.length with h | h
  · rw [Nat.min_eq_left h, List.take_append_drop]
  · rw [Nat.min_eq_right h, List.take_of_length_le h, List.drop_length, List.append_nil]
theorem lineN_restN (limit : Int) (d : Bytes) : lineN limit d ++ restN limit d = d := by
  have h := upto_prefix d
  unfold restN lineN; split
  · exact h
  · have := take_drop_len (upto d) (d.drop (upto d).length) limit.toNat
    rwa [h] at this
theorem last_upto {l : Bytes} (h : 10 ∈ l) : (upto l).getLast? = some 10 := by
  induction l with
  | nil => simp at h
  | cons c l ih =>
    unfold upto; split
    · simp
    · rename_i hc
      have := ih (by rcases List.mem_cons.1 h with e | e; exact absurd e.symm hc; exact e)
      cases g : upto l with
      | nil => rw [g] at this; simp at this
      | cons a m => rw [g] at this; simpa using this
theorem ahead_eq (p : Bytes) (l : Int) : ahead p l = (upto (if l < 0 then p else p.take l.toNat)).length := by
  unfold ahead; dsimp only
  generalize (if l < 0 then p else p.take l.toNat) = q
  induction q with
  | nil => rfl
  | cons c q ih =>
    unfold upto
    by_cases h : c = 10
    · subst h; simp
    · rw [if_neg h, List.takeWhile_cons_of_pos (by simpa using h)]
      simp only [List.length_cons, List.mem_cons, show ¬ (10 = c) from fun e => h e.symm, false_or] at ih ⊢
      omega
theorem upto_self {l : Bytes} (h : 10 ∉ l) : upto l = l := by simpa [upto] using upto_none h []
theorem upto_in {l : Bytes} (h : 10 ∈ l) (w : Bytes) : upto (l ++ w) = upto l := by
  induction l with
  | nil => simp at h
  | cons c l ih =>
    simp only [List.cons_append, upto]; split
    · rfl
    · rename_i hc
      rw [ih (by rcases List.mem_cons.1 h with e | e; exact absurd e.symm hc; exact e)]
theorem upto_length (l : Bytes) : (upto l).length ≤ l.length := by have := congrArg List.length (upto_prefix l); simp at this; omega
theorem baseLine_ev (S : Stream W u rest) (hs : Sane W) (after : Bytes) (limit : Int) : ∀ (n : Nat) (b : Bytes) (s : RS ω U) (d : Bytes), On W u rest s d after → d.length < n → (0 ≤ limit → (b.length : Int) ≤ limit) →
    ∃ s', baseReadline W limit n b s = (.ok (b ++ lineN (if limit < 0 then -1 else limit - b.length) d), s') ∧ On W u rest s' (restN (if limit < 0 then -1 else limit - b.length) d) after ∧ s'.buf = s.buf
  | 0, _, _, _, _, hn, _ => by omega
  | n + 1, b, s, d, h, hn, hl => by
    unfold baseReadline
    by_cases h0 : 0 ≤ limit ∧ limit ≤ b.length
    · have e : (if limit < 0 then -1 else limit - b.length) = 0 := by rw [if_neg (by omega)]; have := hl h0.1; omega
      rw [if_pos h0, e]
      refine ⟨s, by simp [pure_run, lineN], by simpa [restN, lineN] using h, rfl⟩
    · rw [if_neg h0]
      obtain ⟨l, hl1⟩ : ∃ l, l = (if limit < 0 then -1 else limit - b.length) := ⟨_, rfl⟩
      rw [← hl1]
      have hl0 : l < 0 ∨ 0 < l := by rw [hl1]; split <;> omega
      obtain ⟨p, q, s1, g1, g2, g3, g4, g5⟩ := peek_law S hs h 1
      rw [ev_bind g1]
      by_cases hp : p = []
      · have hd := g4 hp; subst hd
        obtain ⟨s2, k1, k2, k3, _⟩ := read_law S hs g3 (some 1)
        rw [if_pos hp, ev_bind k1, if_pos (by simp [takeN])]
        refine ⟨s2, ?_, ?_, k3.trans g5⟩
        · unfold lineN; simp [upto, pure_run]
        · unfold restN; simpa [dropN] using k2
      · obtain ⟨P, hP⟩ : ∃ P, P = (if l < 0 then p else p.take l.toNat) := ⟨_, rfl⟩
        have hP0 : P ≠ [] := by
          rw [hP]; split
          · exact hp
          · intro x
            have a1 := congrArg List.length x
            have a2 := List.length_pos_iff.2 hp
            rw [List.length_take, List.length_nil] at a1; omega
        have hPl : 0 ≤ l → (P.length : Int) ≤ l := by intro x; rw [hP, if_neg (by omega), List.length_take]; omega
        obtain ⟨t, ht⟩ : ∃ t, d = P ++ t := by
          rw [g2, hP]; split
          · exact ⟨q, rfl⟩
          · exact ⟨p.drop l.toNat ++ q, by rw [← List.append_assoc, List.take_append_drop]⟩
        obtain ⟨s2, k1, k2, k3, _⟩ := read_law S hs g3 (some ((ahead p l : Nat) : Int))
        rw [if_neg hp, ev_bind k1]
        have ha : ahead p l = (upto P).length := by rw [ahead_eq, hP]
        have hk : ¬ (((upto P).length : Nat) : Int) < 0 := by omega
        rw [ha] at k2 ⊢
        simp only [takeN, dropN, if_neg hk, Int.toNat_natCast] at k2 ⊢
        have ht1 : d.take (upto P).length = upto P := by
          have : P = upto P ++ P.drop (upto P).length := (upto_prefix P).symm
          rw [ht, List.take_append_of_le_length (upto_length P)]
          conv => lhs; arg 2; rw [this]
          rw [List.take_left]
        rw [ht1]
        by_cases hx : 10 ∈ P
        · have hu : upto P ≠ [] := by intro x; have := last_upto hx; rw [x] at this; simp at this
          rw [if_neg hu, if_pos (last_upto hx)]
          have e : lineN l d = upto P := by
            unfold lineN; rw [ht, upto_in hx]; split
            · rfl
            · exact List.take_of_length_le (by have := upto_length P; have := hPl (by omega); omega)
          refine ⟨s2, by rw [e]; rfl, ?_, k3.trans g5⟩
          unfold restN; rw [e]; exact k2
        · have hu : upto P = P := upto_self hx
          rw [hu] at k2 ⊢
          have hlast : P.getLast? ≠ some 10 := fun x => hx (List.mem_of_getLast? x)
          rw [if_neg hP0, if_neg hlast]
          have hd : d.drop P.length = t := by rw [ht, List.drop_left]
          rw [hd] at k2
          have hP1 : 0 < P.length := List.length_pos_iff.2 hP0
          obtain ⟨s3, m1, m2, m3⟩ := baseLine_ev S hs after limit n (b ++ P) s2 t k2 (by rw [ht] at hn; simp at hn; omega) (by
            intro x; have : l = limit - b.length := by rw [hl1, if_neg (by omega)]
            have := hPl (by omega); rw [List.length_append]; omega)
          have e : lineN l d = P ++ lineN (if limit < 0 then -1 else limit - (b ++ P).length) t := by
            unfold lineN; rw [ht, upto_none hx]
            by_cases x : limit < 0
            · rw [if_pos (by rw [hl1, if_pos x]; omega), if_pos (by rw [if_pos x]; omega)]
            · have y : l = limit - b.length := by rw [hl1, if_neg x]
              have z := hPl (by omega)
              rw [if_neg (by omega), if_neg (by rw [if_neg x, List.length_append]; omega), List.take_append, List.take_of_length_le (by omega), if_neg x]
              congr 2; rw [List.length_append]; omega
          refine ⟨s3, ?_, ?_, m3.trans (k3.trans g5)⟩
          · show _ = _; rw [e, ← List.append_assoc]; exact m1
          · have : restN l d = restN (if limit < 0 then -1 else limit - (b ++ P).length) t := by
              unfold restN; rw [e, ht, List.length_append, List.drop_length_add_append]
            rw [this]; exact m2
/-- `readline(limit)` gives the next line of the body, wherever the chunks end. -/
theorem readline_law (S : Stream W u rest) (hs : Sane W) {s : RS ω U} {d after : Bytes} (h : On W u rest s d after) (hf : d.length < W.fuel) (limit : Int) :
    ∃ s', readlineR W limit s = (.ok (lineN limit d), s') ∧ On W u rest s' (restN limit d) after ∧ s'.buf = s.buf := by
  obtain ⟨h1, h2, h3⟩ := h
  have hh : isHead s.r = false := by unfold isHead; simpa using h2
  rcases h3 with ⟨hu, h3⟩ | ⟨hu, rfl, hr⟩
  · obtain ⟨s', g1, g2, g3⟩ := baseLine_ev S hs after limit W.fuel [] s d ⟨h1, h2, .inl ⟨hu, h3⟩⟩ hf (by simp)
    have e (x : Bytes) : lineN (if limit < 0 then -1 else limit - (([] : Bytes).length : Int)) x = lineN limit x := by
      unfold lineN; by_cases y : limit < 0
      · rw [if_pos (by rw [if_pos y]; omega), if_pos y]
      · simp [y]
    refine ⟨s', ?_, ?_, g3⟩
    · unfold readlineR; rw [bind_run]; dsimp only [getH]; rw [if_neg (by simp [hu, hh]), if_pos h1, g1, e]; rfl
    · unfold restN at g2 ⊢; rw [e] at g2; exact g2
  · refine ⟨s, ?_, ?_, rfl⟩
    · unfold readlineR; rw [bind_run]; dsimp only [getH]; rw [if_pos (.inl hu), pure_run]; simp [lineN, upto]
    · unfold restN; exact ⟨h1, h2, .inr ⟨hu, by simp, hr⟩⟩

/-! ### Any order of calls -/

/-- A call of a caller; `readinto` with a new buffer of `n` bytes, of which the caller takes as many as it is told. -/
inductive Reading where
  | read (n : Option Int) | read1 (n : Int) | readinto (n : Nat) | readline (n : Int) | peek (n : Int)
/-- The bytes that the caller has after the call; `peek` takes none. -/
def Reading.run (W : World ω U) : Reading → M ω U Bytes
  | .read n => readR W n
  | .read1 n => read1R W n
  | .readinto n => do
    setH fun s => { s with buf := List.replicate n 0 }
    let k ← HttpMod.readinto W
    return (← getH).buf.take k.toNat
  | .readline n => readlineR W n
  | .peek n => do let _ ← peekR W n; pure []
/-- Whether a call asks for no byte. -/
def Reading.asksNone : Reading → Prop
  | .read n => n = some 0 | .read1 n | .readline n => n = 0 | .readinto n => n = 0 | .peek _ => True
theorem run_law (S : Stream W u rest) (hs : Sane W) {s : RS ω U} {d after : Bytes} (h : On W u rest s d after) (hf : d.length < W.fuel) (c : Reading) :
    ∃ p d' s', c.run W s = (.ok p, s') ∧ d = p ++ d' ∧ On W u rest s' d' after ∧ (p = [] → c.asksNone ∨ d = []) := by
  cases c with
  | read n =>
    obtain ⟨s', g1, g2, _, _⟩ := read_law S hs h n
    refine ⟨_, _, s', g1, (takeN_dropN n d).symm, g2, fun x => ?_⟩
    unfold takeN at x; cases n with
    | none => exact .inr x
    | some n =>
      dsimp only at x; split at x
      · exact .inr x
      · rcases List.take_eq_nil_iff.1 x with y | y
        · left; show some n = some 0; congr 1; omega
        · exact .inr y
  | read1 n =>
    obtain ⟨p, d', s', g1, g2, g3, _, g4, _⟩ := read1_law S hs h n
    exact ⟨p, d', s', g1, g2, g3, g4⟩
  | readline n =>
    obtain ⟨s', g1, g2, _⟩ := readline_law S hs h hf n
    refine ⟨_, _, s', g1, (lineN_restN n d).symm, g2, fun x => ?_⟩
    have nz : upto d = [] → d = [] := by cases d with | nil => exact fun _ => rfl | cons c d => intro y; unfold upto at y; split at y <;> simp at y
    unfold lineN at x; split at x
    · exact .inr (nz x)
    · rcases List.take_eq_nil_iff.1 x with y | y
      · left; show n = 0; omega
      · exact .inr (nz y)
  | peek n =>
    obtain ⟨p, q, s', g1, _, g3, _⟩ := peek_law S hs h n
    refine ⟨[], d, s', ?_, rfl, g3, fun _ => .inl trivial⟩
    unfold Reading.run; dsimp only; rw [ev_bind g1]; rfl
  | readinto n =>
    obtain ⟨s', g1, g2, g3⟩ := readinto_law S hs (s := { s with buf := List.replicate n 0 }) (d := d) (after := after) h
    simp only [List.length_replicate] at g1 g2 g3
    refine ⟨d.take n, d.drop n, s', ?_, (List.take_append_drop n d).symm, g2, fun x => ?_⟩
    · unfold Reading.run; dsimp only; rw [bind_run]; dsimp only [setH]; rw [ev_bind g1, bind_run]; dsimp only [getH]; rw [pure_run, g3, Int.toNat_natCast, List.take_left]
    · rcases List.take_eq_nil_iff.1 x with y | y
      · exact .inl y
      · exact .inr y
def runAll (W : World ω U) : List Reading → M ω U (List Bytes) := mapX (Reading.run W)
/-- Every list of calls goes well; what they give, one after the other, and what is still to come, are the body. -/
theorem runAll_law (S : Stream W u rest) (hs : Sane W) (after : Bytes) : ∀ (cs : List Reading) (s : RS ω U) (d : Bytes), On W u rest s d after → d.length < W.fuel → ∃ ps d' s', runAll W cs s = (.ok ps, s') ∧ d = ps.flatten ++ d' ∧ On W u rest s' d' after
  | [], s, d, h, _ => ⟨[], d, s, rfl, rfl, h⟩
  | c :: cs, s, d, h, hf => by
    obtain ⟨p, d1, s1, g1, g2, g3, _⟩ := run_law S hs h hf c
    obtain ⟨ps, d2, s2, k1, k2, k3⟩ := runAll_law S hs after cs s1 d1 g3 (by have := congrArg List.length g2; simp at this; omega)
    refine ⟨p :: ps, d2, s2, ?_, by rw [g2, k2]; simp, k3⟩
    have k1' : mapX (Reading.run W) cs s1 = (.ok ps, s2) := k1
    unfold runAll mapX; rw [ev_bind g1, ev_bind k1']; rfl
end

end PyLean.CoreLibs.HttpMod
