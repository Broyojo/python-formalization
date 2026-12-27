import PyLean.CoreLibs.HttpMod.BodyLaws

/-! The law about chunked bodies in its final form, and the laws about bodies with a length. -/

namespace PyLean.CoreLibs.HttpMod

open PyLean PyLean.CoreLibs.Cli
set_option linter.unusedSectionVars false

/-- A response after `begin`, with a chunked body, in front of `d` in chunks and then `after`. -/
def Fresh {ω U : Type} (W : World ω U) (u : U) (rest : ω → Bytes) (s : RS ω U) (d after : Bytes) : Prop :=
  s.r.fp = some u ∧ s.r.chunked = some true ∧ s.r.chunkLeft = none ∧ s.r.method ≠ some (cs "HEAD") ∧ Enc W.maxLine (trailers W s.r) (rest s.ext) d after ∧ (rest s.ext).length < W.fuel
/-- The bytes of a chunked body do not depend on how it is cut, nor on how it is read: after any calls of `read`, `read1`, `readinto`, `readline` and `peek`, with any numbers, and a last `read()`, the caller has the body; the file is closed, and nothing after the body has been read.
And no call gives less than one byte before the end of the body, unless it asks for none. -/
def ChunkedLaw : Prop := ∀ (ω U : Type) (W : World ω U) (u : U) (rest : ω → Bytes), Stream W u rest → Sane W → ∀ (s : RS ω U) (d after : Bytes), Fresh W u rest s d after → ∀ calls : List Reading,
  (∃ ps s', runAll W (calls ++ [.read none]) s = (.ok ps, s') ∧ ps.flatten = d ∧ s'.r.fp = none ∧ rest s'.ext = after) ∧
  ∃ ps d' s', runAll W calls s = (.ok ps, s') ∧ d = ps.flatten ++ d' ∧ ∀ c : Reading, ∃ p s2, c.run W s' = (.ok p, s2) ∧ p <+: d' ∧ (p = [] → c.asksNone ∨ d' = [])

theorem enc_len {m h : Nat} {w d after : Bytes} (e : Enc m h w d after) : d.length ≤ w.length := by
  induction e with
  | last => simp
  | chunk => simp only [List.length_append]; omega
theorem runAll_append {ω U : Type} (W : World ω U) (c : Reading) : ∀ (cs : List Reading) (s s1 s2 : RS ω U) (ps : List Bytes) (p : Bytes), runAll W cs s = (.ok ps, s1) → c.run W s1 = (.ok p, s2) → runAll W (cs ++ [c]) s = (.ok (ps ++ [p]), s2)
  | [], s, s1, s2, ps, p, h1, h2 => by
    cases h1
    show (_ >>= _ : M ω U (List Bytes)) _ = _
    rw [ev_bind h2]; rfl
  | c' :: cs, s, s1, s2, ps, p, h1, h2 => by
    have h1 : (Reading.run W c' >>= fun b => runAll W cs >>= fun bs => pure (b :: bs)) s = (.ok ps, s1) := h1
    rw [bind_run] at h1
    rcases g : Reading.run W c' s with ⟨_ | b, s3⟩
    · rw [g] at h1; cases h1
    · rw [g] at h1; dsimp only at h1; rw [bind_run] at h1
      rcases g2 : runAll W cs s3 with ⟨_ | bs, s4⟩
      · rw [g2] at h1; cases h1
      · rw [g2] at h1; cases h1
        have := runAll_append W c cs s3 s1 s2 bs p g2 h2
        show (Reading.run W c' >>= fun b => runAll W (cs ++ [c]) >>= fun bs => pure (b :: bs)) s = _
        rw [ev_bind g, ev_bind this]; rfl
theorem chunkedLaw : ChunkedLaw := by
  intro ω U W u rest S hs s d after ⟨h1, h2, h3, h4, h5, h6⟩ calls
  have on : On W u rest s d after := ⟨h2, h4, .inl ⟨h1, h6, .inl ⟨h3, h5⟩⟩⟩
  have hf : d.length < W.fuel := Nat.lt_of_le_of_lt (enc_len h5) h6
  obtain ⟨ps, d', s1, g1, g2, g3⟩ := runAll_law S hs after calls s d on hf
  constructor
  · obtain ⟨s2, k1, k2, _, k4⟩ := read_law S hs g3 none
    refine ⟨ps ++ [d'], s2, runAll_append W _ calls s s1 s2 ps d' g1 k1, by rw [g2]; simp, k4 rfl, ?_⟩
    rcases k2.2.2 with ⟨x, _⟩ | ⟨_, _, x⟩
    · rw [k4 rfl] at x; cases x
    · exact x
  · refine ⟨ps, d', s1, g1, g2, fun c => ?_⟩
    obtain ⟨p, d2, s2, k1, k2, _, k4⟩ := run_law S hs g3 (by have := congrArg List.length g2; simp at this; omega) c
    exact ⟨p, s2, k1, ⟨d2, k2.symm⟩, k4⟩

/-! ### A body with a length -/

section
variable {ω U : Type} {W : World ω U} {u : U} {rest : ω → Bytes}

/-- `l` bytes of the body are still to come, and the stream is `w`; the file is closed only if one of them is over. -/
def Left (u : U) (rest : ω → Bytes) (s : RS ω U) (l : Nat) (w : Bytes) : Prop :=
  s.r.chunked = some false ∧ s.r.method ≠ some (cs "HEAD") ∧ s.r.length = some (l : Int) ∧ rest s.ext = w ∧ (s.r.fp = some u ∨ (s.r.fp = none ∧ (l = 0 ∨ w = [])))
/-- A call of a caller that takes bytes, but not all that are left. -/
def Reading.part : Reading → Prop
  | .read n => ∃ a, n = some a ∧ 0 ≤ a
  | .peek _ => False
  | _ => True
theorem account_ev (S : Stream W u rest) {s : RS ω U} {l : Nat} {p : Bytes} {asked : Bool} (hu : s.r.fp = some u) (hl : s.r.length = some (l : Int)) (hp : p.length ≤ l) (ha : asked = true → p = [] → rest s.ext = []) (hc : s.r.chunked = some false) (hm : s.r.method ≠ some (cs "HEAD")) :
    ∃ s', account W asked (p.length : Int) s = (.ok (), s') ∧ Left u rest s' (l - p.length) (rest s.ext) ∧ s'.buf = s.buf := by
  unfold account; rw [bind_run]; dsimp only [getH]
  by_cases h : (p.length : Int) = 0 ∧ asked = true
  · obtain ⟨e, g1, g2⟩ := close_ev S hu
    have hp0 : p = [] := List.length_eq_zero_iff.1 (by omega)
    rw [if_pos h, g1]
    exact ⟨_, rfl, ⟨hc, hm, by rw [hp0]; exact hl, g2, .inr ⟨rfl, .inr (ha h.2 hp0)⟩⟩, rfl⟩
  · rw [if_neg h, hl]; dsimp only; rw [bind_run]; dsimp only [setR, setH]
    have e0 : ((l : Int) - p.length) = ((l - p.length : Nat) : Int) := by omega
    by_cases h2 : (l : Int) - p.length = 0
    · obtain ⟨e, g1, g2⟩ := close_ev S (s := { s with r := { s.r with length := some ((l : Int) - p.length) } }) hu
      rw [if_pos h2, g1]
      exact ⟨_, rfl, ⟨hc, hm, congrArg some e0, g2, .inr ⟨rfl, .inl (by omega)⟩⟩, rfl⟩
    · rw [if_neg h2]
      exact ⟨_, rfl, ⟨hc, hm, congrArg some e0, rfl, .inl hu⟩, rfl⟩
/-- A call takes at most what is left of the body, and the stream moves on by what it gives. -/
theorem part_law (S : Stream W u rest) {s : RS ω U} {l : Nat} {w : Bytes} (h : Left u rest s l w) (c : Reading) (hc : c.part) :
    ∃ p w' s', c.run W s = (.ok p, s') ∧ w = p ++ w' ∧ p.length ≤ l ∧ Left u rest s' (l - p.length) w' := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hh : isHead s.r = false := by unfold isHead; simpa using h2
  have cl : s.r.fp = none → ∃ p w' s', c.run W s = (.ok p, s') ∧ w = p ++ w' ∧ p.length ≤ l ∧ Left u rest s' (l - p.length) w' := by
    intro hu
    have h6 : l = 0 ∨ w = [] := by rcases h5 with x | x; rw [hu] at x; cases x; exact x.2
    cases c with
    | peek n => exact hc.elim
    | read n => exact ⟨[], w, s, by show readR W n s = _; unfold readR; rw [bind_run]; dsimp only [getH]; rw [if_pos hu]; rfl, rfl, by simp, h1, h2, h3, h4, .inr ⟨hu, h6⟩⟩
    | read1 n => exact ⟨[], w, s, by show read1R W n s = _; unfold read1R; rw [bind_run]; dsimp only [getH]; rw [if_pos (.inl hu)]; rfl, rfl, by simp, h1, h2, h3, h4, .inr ⟨hu, h6⟩⟩
    | readline n => exact ⟨[], w, s, by show readlineR W n s = _; unfold readlineR; rw [bind_run]; dsimp only [getH]; rw [if_pos (.inl hu)]; rfl, rfl, by simp, h1, h2, h3, h4, .inr ⟨hu, h6⟩⟩
    | readinto n =>
      refine ⟨[], w, { s with buf := List.replicate n 0 }, ?_, rfl, by simp, h1, h2, h3, h4, .inr ⟨hu, h6⟩⟩
      have : HttpMod.readinto W { s with buf := List.replicate n 0 } = (.ok 0, { s with buf := List.replicate n 0 }) := by unfold HttpMod.readinto; rw [bind_run]; dsimp only [getH]; rw [if_pos hu]; rfl
      unfold Reading.run; dsimp only; rw [bind_run]; dsimp only [setH]; rw [ev_bind this]; rfl
  rcases h5 with hu | ⟨hu, h5⟩
  rotate_left
  · exact cl hu
  cases c with
  | peek n => exact hc.elim
  | read n =>
    obtain ⟨a, rfl, ha⟩ := hc
    obtain ⟨k, hk, hkl⟩ : ∃ k : Nat, clip false s.r.length a = k ∧ k ≤ l := by
      rw [h3]; unfold clip; dsimp only
      by_cases x : a > l
      · exact ⟨l, by rw [if_pos (.inr x)], Nat.le_refl _⟩
      · exact ⟨a.toNat, by rw [if_neg (by simp; omega)]; omega, by omega⟩
    obtain ⟨e, g1, g2⟩ := S.read k s.ext
    rw [h4] at g1 g2
    obtain ⟨s', k1, k2, _⟩ := account_ev S (s := { s with ext := e }) (l := l) (p := w.take k) (asked := decide ((k : Int) ≠ 0)) hu h3 (by rw [List.length_take]; omega)
      (by intro x y; show rest e = []; rw [g2]; rcases List.take_eq_nil_iff.1 y with z | z; simp [z] at x; simp [z]) h1 h2
    refine ⟨w.take k, w.drop k, s', ?_, (List.take_append_drop k w).symm, by rw [List.length_take]; omega, by rw [show rest ({ s with ext := e } : RS ω U).ext = w.drop k from g2] at k2; exact k2⟩
    show readR W (some a) s = _
    unfold readR; rw [bind_run]; dsimp only [getH]
    rw [if_neg (by simp [hu]), if_neg (by simp [hh]), if_neg (by simp [h1])]
    have : (some a).filter (fun a => decide (0 ≤ a)) = some a := by simp [Option.filter, ha]
    rw [this]; dsimp only; rw [hk, ev_bind (ev_fp hu g1), ev_bind k1]; rfl
  | read1 n =>
    obtain ⟨k, hk, hkl⟩ : ∃ k : Nat, clip true s.r.length n = k ∧ k ≤ l := by
      rw [h3]; unfold clip; dsimp only
      by_cases x : n < 0 ∨ n > l
      · exact ⟨l, by rw [if_pos (by simpa using x)], Nat.le_refl _⟩
      · exact ⟨n.toNat, by rw [if_neg (by simpa using x)]; omega, by omega⟩
    obtain ⟨p, e, g1, g2, g3, g4⟩ := S.read1 k s.ext
    rw [h4] at g3 g4
    obtain ⟨s', k1, k2, _⟩ := account_ev S (s := { s with ext := e }) (l := l) (p := p) (asked := decide ((k : Int) ≠ 0)) hu h3 (by omega)
      (by intro x y; show rest e = []; rcases g4 y with z | z; simp [z] at x; rw [z, y] at g3; simpa using g3.symm) h1 h2
    refine ⟨p, rest e, s', ?_, g3, by omega, k2⟩
    show read1R W n s = _
    unfold read1R; rw [bind_run]; dsimp only [getH]
    rw [if_neg (by simp [hu, hh]), if_neg (by simp [h1])]
    rw [hk, ev_bind (ev_fp hu g1), ev_bind k1]; rfl
  | readline n =>
    obtain ⟨k, hk, hkl⟩ : ∃ k : Nat, clip true s.r.length n = k ∧ k ≤ l := by
      rw [h3]; unfold clip; dsimp only
      by_cases x : n < 0 ∨ n > l
      · exact ⟨l, by rw [if_pos (by simpa using x)], Nat.le_refl _⟩
      · exact ⟨n.toNat, by rw [if_neg (by simpa using x)]; omega, by omega⟩
    obtain ⟨e, g1, g2⟩ := S.readline k s.ext
    rw [h4] at g1 g2
    have hw : (upto w).take k ++ w.drop ((upto w).take k).length = w := by
      have := take_drop_len (upto w) (w.drop (upto w).length) k; rwa [upto_prefix] at this
    obtain ⟨s', k1, k2, _⟩ := account_ev S (s := { s with ext := e }) (l := l) (p := (upto w).take k) (asked := decide ((k : Int) ≠ 0)) hu h3 (by rw [List.length_take]; omega)
      (by
        intro x y; show rest e = []
        rw [g2]
        rcases List.take_eq_nil_iff.1 y with z | z
        · simp [z] at x
        · cases w with
          | nil => simp
          | cons c w => unfold upto at z; split at z <;> simp at z) h1 h2
    refine ⟨(upto w).take k, _, s', ?_, hw.symm, by rw [List.length_take]; omega, by rw [show rest ({ s with ext := e } : RS ω U).ext = _ from g2] at k2; exact k2⟩
    show readlineR W n s = _
    unfold readlineR; rw [bind_run]; dsimp only [getH]
    rw [if_neg (by simp [hu, hh]), if_neg (by simp [h1])]
    rw [hk, ev_bind (ev_fp hu g1), ev_bind k1]; rfl
  | readinto n =>
    obtain ⟨k, hk, hkl⟩ : ∃ k : Nat, (if ((List.replicate n 0).length : Int) > (l : Int) then (upTo (l : Int) (List.replicate n 0)).length else (List.replicate n 0).length) = k ∧ k ≤ l ∧ k ≤ n := by
      refine ⟨_, rfl, ?_⟩; unfold upTo; split <;> simp at * <;> omega
    obtain ⟨e, g1, g2⟩ := S.readinto k s.ext
    rw [h4] at g1 g2
    let s0 : RS ω U := { s with buf := List.replicate n 0 }
    have i1 : intoAt W 0 k s0 = (.ok ((w.take k).length : Int), { s0 with buf := w.take k ++ (List.replicate n 0).drop (w.take k).length, ext := e }) := by
      unfold intoAt; rw [ev_bind (ev_fp (s := s0) (f := fun u => W.readinto u k) hu g1)]
      show ((.ok ((w.take k).length : Int), _) : Out (Exc U) (RS ω U) Int) = _
      congr 1
      simp [s0, List.take_take]
    obtain ⟨s', k1, k2, k3⟩ := account_ev S (s := { s0 with buf := w.take k ++ (List.replicate n 0).drop (w.take k).length, ext := e }) (l := l) (p := w.take k) (asked := decide (k ≠ 0)) hu h3 (by rw [List.length_take]; omega)
      (by intro x y; show rest e = []; rw [g2]; rcases List.take_eq_nil_iff.1 y with z | z; simp [z] at x; simp [z]) h1 h2
    refine ⟨w.take k, w.drop k, s', ?_, (List.take_append_drop k w).symm, by rw [List.length_take]; omega, by rw [show rest ({ s0 with buf := w.take k ++ (List.replicate n 0).drop (w.take k).length, ext := e } : RS ω U).ext = w.drop k from g2] at k2; exact k2⟩
    have i2 : HttpMod.readinto W s0 = (.ok ((w.take k).length : Int), s') := by
      unfold HttpMod.readinto; rw [bind_run]; dsimp only [getH]
      rw [if_neg (by simp [s0, hu]), if_neg (by simp [s0, hh]), if_neg (by simp [s0, h1])]
      rw [show s0.r.length = some (l : Int) from h3]; dsimp only; simp only [show (if (s0.buf.length : Int) > (l : Int) then (upTo (l : Int) s0.buf).length else s0.buf.length) = k from hk]; rw [ev_bind i1, ev_bind k1]; rfl
    unfold Reading.run; dsimp only; rw [bind_run]; dsimp only [setH]
    rw [ev_bind i2, bind_run]; dsimp only [getH]; rw [pure_run, k3, Int.toNat_natCast]
    simp
theorem fpShort_ev (S : Stream W u rest) {s : RS ω U} {w : Bytes} {n : Int} {k : Nat} (hu : s.r.fp = some u) (hn : n = k) (h : rest s.ext = w) :
    ∃ e, onFp "read" (fun u => W.read u (some n)) s = (.ok (w.take k), { s with ext := e }) ∧ rest e = w.drop k := by
  subst hn; subst h
  obtain ⟨e, h1, h2⟩ := S.read k s.ext
  exact ⟨e, ev_fp hu h1, h2⟩
theorem loop_short (S : Stream W u rest) (amt : Nat) : ∀ (n : Nat) (data : Bytes) (s : RS ω U) (w : Bytes), s.r.fp = some u → 0 < data.length → data.length + w.length < amt → amt - data.length ≤ n → rest s.ext = w →
    ∃ e, safeLoop W amt n data data.length s = (.error (.incomplete (data ++ w) (some ((amt - (data.length + w.length) : Nat) : Int))), { s with ext := e }) ∧ rest e = []
  | 0, data, s, w, _, _, ha, hn, _ => by omega
  | n + 1, data, s, w, hu, hd, ha, hn, h => by
    obtain ⟨k, hk⟩ : ∃ k, k = min data.length (amt - data.length) := ⟨_, rfl⟩
    obtain ⟨e, h1, h2⟩ := fpShort_ev S (s := s) (w := w) (n := min (data.length : Int) (amt - data.length)) (k := k) hu (by omega) h
    unfold safeLoop; dsimp only; rw [ev_bind h1, if_neg (by simp only [List.length_append, List.length_take]; omega)]
    by_cases g : w.length < k
    · rw [if_pos (by simp only [List.length_append, List.length_take]; omega)]
      refine ⟨e, ?_, by rw [h2]; exact List.drop_of_length_le (by omega)⟩
      rw [List.take_of_length_le (by omega : w.length ≤ k)]
      show ((.error _, _) : Out (Exc U) (RS ω U) Bytes) = _
      congr 4; rw [List.length_append]; omega
    · rw [if_neg (by simp only [List.length_append, List.length_take]; omega)]
      obtain ⟨e', h3, h4⟩ := loop_short S amt n (data ++ w.take k) { s with ext := e } (w.drop k) hu (by simp only [List.length_append]; omega) (by simp only [List.length_append, List.length_take, List.length_drop]; omega) (by simp only [List.length_append, List.length_take]; omega) h2
      refine ⟨e', ?_, h4⟩
      have : (data.length : Int) + min (data.length : Int) (amt - data.length) = ((data ++ w.take k).length : Nat) := by simp only [List.length_append, List.length_take]; omega
      rw [this, h3, List.append_assoc, List.take_append_drop]
      congr 5; simp only [List.length_append, List.length_take, List.length_drop]; omega
theorem safe_short (S : Stream W u rest) (hb : 0 < W.minBuf) {s : RS ω U} {w : Bytes} {n : Nat} (hu : s.r.fp = some u) (hn : w.length < n) (hf : n < W.fuel) (h : rest s.ext = w) :
    ∃ e, safeRead W n s = (.error (.incomplete w (some ((n - w.length : Nat) : Int))), { s with ext := e }) ∧ rest e = [] := by
  obtain ⟨k, hk⟩ : ∃ k, k = min n W.minBuf := ⟨_, rfl⟩
  obtain ⟨e, h1, h2⟩ := fpShort_ev S (s := s) (w := w) (n := min (n : Int) W.minBuf) (k := k) hu (by omega) h
  unfold safeRead; rw [ev_bind h1, if_neg (by rw [List.length_take]; omega)]
  by_cases g : w.length < k
  · rw [if_pos (by rw [List.length_take]; omega)]
    refine ⟨e, ?_, by rw [h2]; exact List.drop_of_length_le (by omega)⟩
    rw [List.take_of_length_le (by omega : w.length ≤ k)]
    show ((.error _, _) : Out (Exc U) (RS ω U) Bytes) = _
    congr 4; omega
  · rw [if_neg (by rw [List.length_take]; omega)]
    obtain ⟨e', h3, h4⟩ := loop_short S n W.fuel (w.take k) { s with ext := e } (w.drop k) hu (by rw [List.length_take]; omega) (by simp only [List.length_take, List.length_drop]; omega) (by omega) h2
    refine ⟨e', ?_, h4⟩
    have : min (n : Int) W.minBuf = ((w.take k).length : Nat) := by rw [List.length_take]; omega
    rw [this, h3, List.take_append_drop]
    congr 5; simp only [List.length_take, List.length_drop]; omega
/-- `read()`: the whole rest of the body, if the stream has it, and not one byte more; else an IncompleteRead with what there was and the number of bytes that are missing. The file is closed in both cases. -/
theorem rest_law (S : Stream W u rest) (hs : 0 < W.minBuf) {s : RS ω U} {l : Nat} {w : Bytes} (h : Left u rest s l w) (hu : s.r.fp = some u) (hf : l < W.fuel) :
    ∃ s', (readR W none s = if l ≤ w.length then (.ok (w.take l), s') else (.error (.incomplete w (some ((l - w.length : Nat) : Int))), s')) ∧ s'.r.fp = none ∧ rest s'.ext = w.drop l := by
  obtain ⟨h1, h2, h3, h4, _⟩ := h
  have hh : isHead s.r = false := by unfold isHead; simpa using h2
  unfold readR; rw [bind_run]; dsimp only [getH]
  rw [if_neg (by simp [hu]), if_neg (by simp [hh]), if_neg (by simp [h1])]
  rw [show (none : Option Int).filter (fun a => decide (0 ≤ a)) = none from rfl, h3]; dsimp only
  by_cases g : l ≤ w.length
  · obtain ⟨e, g1, g2⟩ := safe_ev S hs (s := s) (c := w.take l) (w := w.drop l) (n := l) hu (by rw [List.length_take]; omega) (by rw [List.length_take]; omega) (by rw [h4, List.take_append_drop])
    obtain ⟨e', g3, g4⟩ := close_ev S (s := { s with r := { s.r with length := some 0 }, ext := e }) hu
    rw [ev_bind (ev_try g1)]
    refine ⟨{ s with r := { s.r with length := some 0, fp := none }, ext := e' }, ?_, rfl, g4.trans g2⟩
    rw [if_pos g]
    show (closeConn W >>= fun _ => pure (w.take l)) { s with r := { s.r with length := some 0 }, ext := e } = _
    rw [ev_bind g3]; rfl
  · obtain ⟨e, g1, g2⟩ := safe_short S hs (s := s) (w := w) (n := l) hu (by omega) hf h4
    obtain ⟨e', g3, g4⟩ := close_ev S (s := { s with ext := e }) hu
    refine ⟨{ s with r := { s.r with fp := none }, ext := e' }, ?_, rfl, by rw [show rest e' = rest e from g4, g2, List.drop_of_length_le (by omega)]⟩
    have : tryX (safeRead W l) (fun e => if isExc W e "IncompleteRead" then some (do closeConn W; raise e) else none) s = (.error (.incomplete w (some ((l - w.length : Nat) : Int))), { s with r := { s.r with fp := none }, ext := e' }) := by
      unfold tryX; rw [g1]; dsimp only
      rw [if_pos (by simp [isExc])]; dsimp only; rw [bind_run, g3]; rfl
    rw [if_neg g, bind_run, this]
/-- Bodies with a length. After any calls of `read(n)`, `read1`, `readinto` and `readline`: what they gave is the beginning of the stream, not more than the length, and only that has left the stream. A last `read()` completes the body, or raises an IncompleteRead with the bytes that there were after those calls and the number that is missing, and closes the file. -/
def LengthLaw : Prop := ∀ (ω U : Type) (W : World ω U) (u : U) (rest : ω → Bytes), Stream W u rest → 0 < W.minBuf → ∀ (s : RS ω U) (l : Nat), s.r.fp = some u → s.r.chunked = some false → s.r.method ≠ some (cs "HEAD") → s.r.length = some (l : Int) → l < W.fuel →
  ∀ calls : List Reading, (∀ c ∈ calls, c.part) → ∃ ps s', runAll W calls s = (.ok ps, s') ∧ rest s.ext = ps.flatten ++ rest s'.ext ∧ ps.flatten.length ≤ l ∧
    (s'.r.fp = none → ps.flatten = (rest s.ext).take l) ∧
    (s'.r.fp ≠ none → ∃ s2, s2.r.fp = none ∧ rest s2.ext = (rest s.ext).drop l ∧ readR W none s' = if l ≤ (rest s.ext).length then (.ok (((rest s.ext).take l).drop ps.flatten.length), s2)
      else (.error (.incomplete ((rest s.ext).drop ps.flatten.length) (some ((l - (rest s.ext).length : Nat) : Int))), s2))
theorem parts_law (S : Stream W u rest) : ∀ (cs : List Reading) (s : RS ω U) (l : Nat) (w : Bytes), Left u rest s l w → (∀ c ∈ cs, c.part) → ∃ ps w' s', runAll W cs s = (.ok ps, s') ∧ w = ps.flatten ++ w' ∧ ps.flatten.length ≤ l ∧ Left u rest s' (l - ps.flatten.length) w'
  | [], s, l, w, h, _ => ⟨[], w, s, rfl, rfl, by simp, h⟩
  | c :: cs, s, l, w, h, hc => by
    obtain ⟨p, w1, s1, g1, g2, g3, g4⟩ := part_law S h c (hc c (by simp))
    obtain ⟨ps, w2, s2, k1, k2, k3, k4⟩ := parts_law S cs s1 _ w1 g4 fun c' h' => hc c' (by simp [h'])
    have k1' : mapX (Reading.run W) cs s1 = (.ok ps, s2) := k1
    refine ⟨p :: ps, w2, s2, ?_, by rw [g2, k2]; simp, by simp only [List.flatten_cons, List.length_append]; omega, ?_⟩
    · unfold runAll mapX; rw [ev_bind g1, ev_bind k1']; rfl
    · rw [List.flatten_cons, List.length_append, ← Nat.sub_sub]; exact k4
end
theorem lengthLaw : LengthLaw := by
  intro ω U W u rest S hs s l hu h1 h2 h3 hf calls hc
  obtain ⟨ps, w, s', g1, g2, g3, g4⟩ := parts_law S calls s l _ ⟨h1, h2, h3, rfl, .inl hu⟩ hc
  have hw : rest s'.ext = w := g4.2.2.2.1
  have hd : (rest s.ext).drop ps.flatten.length = w := by rw [g2, List.drop_left]
  have hlen := congrArg List.length g2; rw [List.length_append] at hlen
  refine ⟨ps, s', g1, by rw [hw]; exact g2, g3, fun hn => ?_, fun hn => ?_⟩
  · rcases g4.2.2.2.2 with x | ⟨_, x | x⟩
    · rw [hn] at x; cases x
    · rw [g2, show l = ps.flatten.length by omega, List.take_left]
    · rw [g2, x, List.append_nil, List.take_of_length_le g3]
  · have hu' : s'.r.fp = some u := by rcases g4.2.2.2.2 with x | x; exact x; exact absurd x.1 hn
    obtain ⟨s2, k1, k2, k3⟩ := rest_law S hs g4 hu' (by omega)
    refine ⟨s2, k2, by rw [k3, ← hd, List.drop_drop]; congr 1; omega, ?_⟩
    rw [k1, hd]
    by_cases x : l ≤ (rest s.ext).length
    · rw [if_pos x, if_pos (by omega), List.drop_take, hd]
    · rw [if_neg x, if_neg (by omega)]; congr 5; omega

end PyLean.CoreLibs.HttpMod
