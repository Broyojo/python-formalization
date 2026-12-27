import PyLean.TextLibs.Wv.WriteSpec

/-! A plain file in memory, and what `Wave_write` leaves in it. -/

namespace PyLean.TextLibs.Wv

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Tb

/-- The bytes and the place -/
structure Mem where
  data : B
  pos : Nat
  deriving DecidableEq
def noSeek : PyExc := .named "OSError" "Illegal seek"
/-- A file whose steps do all that is asked, as `io.BytesIO`. If `can` is false, `tell` and `seek` raise OSError, as for a pipe. -/
def mem (can : Bool) : Fl Mem where
  read n s := let d := if n < 0 then s.data.drop s.pos else (s.data.drop s.pos).take n.toNat; (.ok d, { s with pos := s.pos + d.length })
  tell s := if can = true then (.ok s.pos, s) else (.error noSeek, s)
  seek p w s := if can = true then
      let q := (if w = 1 then (s.pos : Int) else if w = 2 then s.data.length else 0) + p.getD (-1 - s.data.length - s.pos)
      if q < 0 then (.error (.valueError "negative seek value"), s) else (.ok (), { s with pos := q.toNat })
    else (.error noSeek, s)
  isOS e := e.className == "OSError"
  isAttr e := e.className == "AttributeError"
  isStruct e := e.className == "error"
  isEOF e := e.className == "EOFError"
  os_os := by decide
  eof_eof := by decide
  openF _ := pure ()
  write b s := (.ok b.length, { data := s.data.take s.pos ++ List.replicate (s.pos - s.data.length) 0 ++ b ++ s.data.drop (s.pos + b.length), pos := s.pos + b.length })
  flush := pure ()
  close := pure ()
  truth := pure true
  hasMode := pure false
  mode := pure none

/-- The bytes of a header: the format, channels, rate and bytes of a sample; `n` frames in the chunk `fact`, which is there for floats; `size` bytes of audio -/
def headBytes (f c r k n size : Nat) : B :=
  cs "RIFF" ++ le 4 ((if f = 3 then 48 else 36) + size + size % 2) ++ cs "WAVE" ++ cs "fmt " ++ le 4 16 ++ le 2 f ++ le 2 c ++ le 4 r ++ le 4 (c * r * k) ++ le 2 (c * k) ++ le 2 (k * 8) ++
  (if f = 3 then cs "fact" ++ le 4 4 ++ le 4 n else []) ++ cs "data" ++ le 4 size
/-- The file for some audio: the header with its true size and number of whole frames, the audio, and a byte 0 if its size is odd -/
def wavBytes (f c r k : Nat) (d : B) : B := headBytes f c r k (d.length / (c * k)) d.length ++ d ++ if d.length % 2 = 1 then [0] else []
/-- Parameters that `Wave_write` takes, and whose numbers fit into the header -/
structure Good (f c r k : Nat) : Prop where
  form : f = 1 ∧ 1 ≤ k ∧ k ≤ 4 ∨ f = 3 ∧ (k = 4 ∨ k = 8)
  chan : 1 ≤ c
  frame : c * k < 2 ^ 16
  rate : 1 ≤ r
  bytes : c * r * k < 2 ^ 32
/-- A size of the audio that fits with the header into 32 bits -/
def Fits (f size : Nat) : Prop := (if f = 3 then 48 else 36) + size + size % 2 < 2 ^ 32

section
variable {α β γ : Type} {U C : Type}
theorem sub_ok {m : M U α} {c : C} {u v : U} {a : α} {R : Res (C × U) β} {k : α → U → Prop} (h : m u = (.ok a, v)) : Sub m c u R k ↔ k a v := by unfold Sub; rw [h]; simp
theorem sub_err {m : M U α} {c : C} {u v : U} {e : PyExc} {R : Res (C × U) β} {k : α → U → Prop} (h : m u = (.error e, v)) : Sub m c u R k ↔ R = (.error e, c, v) := by unfold Sub; rw [h]; simp
end

theorem fldL (n : Nat) (i : Int) (e : i = n) (h : n < 2 ^ 32) : (Fld.L i).pack = .ok (le 4 n) := by subst e; unfold Fld.pack; dsimp only; rw [if_pos (by omega)]; simp
theorem fldH (n : Nat) (i : Int) (e : i = n) (h : n < 2 ^ 16) : (Fld.H i).pack = .ok (le 2 n) := by subst e; unfold Fld.pack; dsimp only; rw [if_pos (by omega)]; simp
theorem pack_cons {f : Fld} {l : List Fld} {a b : B} (h : f.pack = .ok a) (h' : pack l = .ok b) : pack (f :: l) = .ok (a ++ b) := by
  rw [pack, h, h']; rfl
theorem pack_one {f : Fld} {a : B} (h : f.pack = .ok a) : pack [f] = .ok a := by rw [pack_cons h rfl, List.append_nil]

/-- The file at its end -/
def atEnd (d : B) : Mem := ⟨d, d.length⟩
theorem write_end (can : Bool) (d b : B) : (mem can).write b (atEnd d) = (.ok (b.length : Int), atEnd (d ++ b)) := by simp [mem, atEnd]
/-- Bytes in the middle are replaced -/
theorem write_mid (can : Bool) (a x b y : B) (h : x.length = y.length) : (mem can).write y ⟨a ++ x ++ b, a.length⟩ = (.ok (y.length : Int), ⟨a ++ y ++ b, a.length + y.length⟩) := by
  simp only [mem, Prod.mk.injEq, true_and, Mem.mk.injEq, and_true]
  have h1 : (a ++ x ++ b).take a.length = a := by simp [List.append_assoc]
  have h2 : (a ++ x ++ b).drop (a.length + y.length) = b := by rw [← h, ← List.length_append, List.drop_left]
  have h3 : a.length - (a ++ x ++ b).length = 0 := by simp only [List.length_append]; omega
  rw [h1, h2, h3]; simp
theorem puts_end {β : Type} (can : Bool) (w : Wr) (d : B) (l : List Fld) (b : B) (h : pack l = .ok b) (R : Res (Wr × Mem) β) (k : Wr × Mem → Prop) : Puts (mem can) l (w, atEnd d) R k ↔ k (w, atEnd (d ++ b)) := by
  unfold Puts; rw [h]; exact sub_ok (write_end can d b)
theorem place_end {β : Type} (can : Bool) (w : Wr) (d : B) (R : Res (Wr × Mem) β) (k : Option Int → Mem → Prop) : Place (mem can) (w, atEnd d) R k ↔ k (if can = true then some (d.length : Int) else none) (atEnd d) := by
  unfold Place
  cases can with
  | true => rw [show (mem true).tell (atEnd d) = (.ok (d.length : Int), atEnd d) from rfl, tries_ok]; rfl
  | false => rw [show (mem false).tell (atEnd d) = (.error noSeek, atEnd d) from rfl, tries_error, if_pos (Or.inr (by decide))]; rfl

/-- What `Wave_write` is after the header: `size` is in the header, `n` frames in `fact`; `L` bytes of audio are counted, and `d` is what follows the header. `pre` is what was in the file before. -/
structure Open (can : Bool) (f c r k : Nat) (pre : B) (n size : Nat) (L : Nat) (d : B) (s : Wr × Mem) : Prop where
  header : s.1.header = true
  gone : s.1.gone = false
  format : s.1.format = f
  nch : s.1.nch = c
  width : s.1.width = k
  dataW : s.1.dataW = L
  dataL : s.1.dataL = size
  file : s.2 = atEnd (pre ++ headBytes f c r k n size ++ d)
  form : can = true → s.1.formPos = some ((pre.length : Int) + 4)
  fact : s.1.factPos = if f = 3 ∧ can = true then some ((pre.length : Int) + 44) else none
  data : can = true → s.1.dataPos = some ((pre.length : Int) + if f = 3 then 52 else 40)
  frames : n = size / (c * k)
/-- What it is before the header -/
structure Fresh (f c r k n0 : Nat) (pre : B) (s : Wr × Mem) : Prop where
  header : s.1.header = false
  gone : s.1.gone = false
  format : s.1.format = f
  nch : s.1.nch = c
  width : s.1.width = k
  rate : s.1.rate = r
  nframes : s.1.nframes = n0
  dataW : s.1.dataW = 0
  factPos : s.1.factPos = none
  file : s.2 = atEnd pre
/-- The number of frames that the first header has -/
def firstN (n0 fs init : Nat) : Nat := if n0 = 0 then init / fs else n0
theorem header_run (can : Bool) (f c r k n0 init : Nat) (g : Good f c r k) (pre : B) (s : Wr × Mem) (h : Fresh f c r k n0 pre s) (hf : Fits f (firstN n0 (c * k) init * (c * k))) :
    ∃ s', writeHeader (mem can) init s = (.ok (), s') ∧ Open can f c r k pre (firstN n0 (c * k) init) (firstN n0 (c * k) init * (c * k)) 0 [] s' ∧ s'.1.opened = s.1.opened ∧ s'.1.written = s.1.written ∧
      s'.1.comptype = s.1.comptype ∧ s'.1.compname = s.1.compname := by
  obtain ⟨w, m⟩ := s
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h8', h9⟩ := h
  dsimp only at h1 h2 h3 h4 h5 h6 h7 h8 h8' h9
  subst h9
  have hck : c * k ≠ 0 := by
    have := g.chan; have := g.form
    exact Nat.mul_ne_zero (by omega) (by omega)
  have hck' : (c : Int) * k ≠ 0 := by exact_mod_cast hck
  generalize hN : firstN n0 (c * k) init = N at hf ⊢
  have hNi : (if w.nframes = 0 then (init : Int).fdiv (w.nch * w.width) else w.nframes) = N := by
    rw [h7, h4, h5, ← hN]; unfold firstN
    by_cases hz : n0 = 0
    · simp only [hz, if_true]; rw [← Int.natCast_mul, Int.fdiv_eq_ediv_of_nonneg _ (by omega)]; rfl
    · rw [if_neg (by omega), if_neg hz]
  have hs : (N : Int) * w.nch * w.width = ((N * (c * k) : Nat) : Int) := by rw [h4, h5]; push_cast; rw [Int.mul_assoc]
  have hk : k * 8 < 2 ^ 16 := by have := g.form; omega
  have hcc : c < 2 ^ 16 := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right c (by have := g.form; omega)) g.frame
  have hrr : r < 2 ^ 32 := by
    refine Nat.lt_of_le_of_lt ?_ g.bytes
    rw [Nat.mul_assoc, Nat.mul_comm r k, ← Nat.mul_assoc]; exact Nat.le_mul_of_pos_left r (by omega)
  have size := hf; unfold Fits at size
  generalize hD : N * (c * k) = D at *
  have hp : ∀ (o : Int) (V : Nat), o = V → V < 2 ^ 32 → pack [.L o, .S (cs "WAVE"), .S (cs "fmt "), .L 16, .H w.format, .H w.nch, .L w.rate, .L (w.nch * w.rate * w.width), .H (w.nch * w.width), .H (w.width * 8)] =
      .ok (le 4 V ++ (cs "WAVE" ++ (cs "fmt " ++ (le 4 16 ++ (le 2 f ++ (le 2 c ++ (le 4 r ++ (le 4 (c * r * k) ++ (le 2 (c * k) ++ le 2 (k * 8)))))))))) := fun o V eo hV =>
    pack_cons (fldL V _ eo hV) (pack_cons rfl (pack_cons rfl (pack_cons (fldL 16 _ rfl (by decide)) (pack_cons (fldH f _ h3 (by have := g.form; omega)) (pack_cons (fldH c _ h4 hcc)
      (pack_cons (fldL r _ h6 hrr) (pack_cons (fldL (c * r * k) _ (by rw [h4, h5, h6]; push_cast; rfl) g.bytes) (pack_cons (fldH (c * k) _ (by rw [h4, h5]; push_cast; rfl) g.frame) (pack_one (fldH (k * 8) _ (by rw [h5]; push_cast; rfl) hk))))))))))
  let w' : Wr := { w with
    nframes := N
    dataL := D
    header := true
    formPos := if can = true then some ((pre ++ cs "RIFF").length : Int) else none
    factPos := if f = 3 ∧ can = true then some ((pre.length : Int) + 44) else none
    dataPos := if can = true then some ((pre.length : Int) + if f = 3 then 52 else 40) else w.dataPos }
  have run : HeaderSteps (mem can) init (w, atEnd pre) (.ok (), w', atEnd (pre ++ headBytes f c r k N D)) := by
    unfold HeaderSteps HeaderThen
    simp only [h1, h2, Bool.false_eq_true, if_false]
    rw [sub_ok (write_end _ _ _)]
    rw [if_neg (by rw [h4, h5]; exact fun h => hck' h.2)]
    simp only [hNi, hs]
    rw [place_end]
    by_cases h33 : f = 3
    · have hdec : decide (w.format = 3) = true := by rw [h3, h33]; rfl
      have hN2 : N < 2 ^ 32 := by
        have : N ≤ D := by rw [← hD]; exact Nat.le_mul_of_pos_right N (by omega)
        omega
      rw [if_pos h33] at size
      simp only [hdec, if_true]
      rw [puts_end _ _ _ _ _ (hp _ (48 + D + D % 2) (by push_cast; omega) (by omega))]
      dsimp only
      rw [sub_ok (write_end _ _ _), puts_end _ _ _ _ _ (show pack [.L 4] = .ok (le 4 4) from pack_one (fldL 4 _ rfl (by decide)))]
      dsimp only
      rw [place_end, puts_end _ _ _ _ _ (pack_one (fldL N _ rfl hN2))]
      dsimp only
      rw [sub_ok (write_end _ _ _)]
      cases can with
      | true =>
        simp only [if_true, Option.isSome_some]
        rw [sub_ok (show (mem true).tell (atEnd _) = (.ok _, atEnd _) from rfl)]
        rw [puts_end _ _ _ _ _ (pack_one (fldL D _ rfl (by omega)))]
        simp [Ret, w', h33, headBytes, le_length, cs, List.append_assoc, atEnd, h2, h8']
        try omega
      | false =>
        simp only [Bool.false_eq_true, if_false, Option.isSome_none]
        rw [puts_end _ _ _ _ _ (pack_one (fldL D _ rfl (by omega)))]
        simp [Ret, w', h33, headBytes, le_length, cs, List.append_assoc, atEnd, h2, h8']
    · have hdec : decide (w.format = 3) = false := by rw [h3]; simp; omega
      rw [if_neg h33] at size
      simp only [hdec, Bool.false_eq_true, if_false]
      rw [puts_end _ _ _ _ _ (hp _ (36 + D + D % 2) (by push_cast; omega) (by omega))]
      dsimp only
      rw [sub_ok (write_end _ _ _)]
      cases can with
      | true =>
        simp only [if_true, Option.isSome_some]
        rw [sub_ok (show (mem true).tell (atEnd _) = (.ok _, atEnd _) from rfl)]
        rw [puts_end _ _ _ _ _ (pack_one (fldL D _ rfl (by omega)))]
        simp [Ret, w', h33, headBytes, le_length, cs, List.append_assoc, atEnd, h2, h8']
        try omega
      | false =>
        simp only [Bool.false_eq_true, if_false, Option.isSome_none]
        rw [puts_end _ _ _ _ _ (pack_one (fldL D _ rfl (by omega)))]
        simp [Ret, w', h33, headBytes, le_length, cs, List.append_assoc, atEnd, h2, h8']
  refine ⟨_, ((writeHeader_only (mem can) init (w, atEnd pre) _).1 run).symm, ⟨rfl, h2, h3, h4, h5, h8, rfl, by simp, ?_, rfl, ?_, ?_⟩, rfl, rfl, rfl, rfl⟩
  · intro h; subst h; simp [w', cs]
  · intro h; subst h; simp [w']
  · rw [← hD]; exact (Nat.mul_div_cancel N (by omega)).symm

theorem Good.pos {f c r k : Nat} (g : Good f c r k) : c * k ≠ 0 := by
  have := g.chan; have := g.form
  exact Nat.mul_ne_zero (by omega) (by omega)
theorem head_length (f c r k n size : Nat) : (headBytes f c r k n size).length = if f = 3 then 56 else 44 := by
  unfold headBytes; split <;> simp [le_length, cs]
/-- One write of audio behind the header -/
theorem raw_run (can : Bool) {f c r k n size : Nat} (g : Good f c r k) {pre d : B} {L : Nat} {s : Wr × Mem} (h : Open can f c r k pre n size L d s) (b : B) :
    ∃ s', writeRaw false (mem can) (.bytes b) s = (.ok (), s') ∧ Open can f c r k pre n size (L + b.length) (d ++ b) s' ∧ s'.1.opened = s.1.opened ∧ s'.1.written = s.1.written + (b.length / (c * k) : Nat) := by
  obtain ⟨w, m⟩ := s
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h
  dsimp only at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  subst h8
  have hck := g.pos
  have hw : w.width * w.nch = ((c * k : Nat) : Int) := by rw [h4, h5]; push_cast; rw [Int.mul_comm]
  have run : RawSteps false (mem can) (.bytes b) (w, atEnd (pre ++ headBytes f c r k n size ++ d)) (.ok (), { w with dataW := w.dataW + b.length, written := w.written + (b.length / (c * k) : Nat) }, atEnd (pre ++ headBytes f c r k n size ++ d ++ b)) := by
    unfold RawSteps RawThen EnsureThen
    rw [sub_ok (show (Data.bytes b : Data Mem).get _ = (.ok b, _) from rfl)]
    simp only [h1, if_true, Bool.false_eq_true, and_false, if_false, h2]
    rw [if_neg (by rw [hw]; exact_mod_cast hck), sub_ok (write_end _ _ _), hw, Int.fdiv_eq_ediv_of_nonneg _ (by omega)]
    exact rfl
  refine ⟨_, ((writeRaw_only false (mem can) _ _ _).1 run).symm, ⟨h1, h2, h3, h4, h5, ?_, h7, by simp, h9, h10, h11, h12⟩, rfl, rfl⟩
  simp only [h6]; push_cast; rfl
/-- What a write in the middle does, for a file with a place in it -/
theorem puts_mid {β : Type} (w : Wr) (a x b y : B) (l : List Fld) (h : pack l = .ok y) (hx : x.length = y.length) (d d' : B) (hd : d = a ++ x ++ b) (hd' : d' = a ++ y ++ b) (p : Nat) (hp : p = a.length) (R : Res (Wr × Mem) β) (k : Wr × Mem → Prop) :
    Puts (mem true) l (w, ⟨d, p⟩) R k ↔ k (w, ⟨d', p + y.length⟩) := by
  subst hp hd hd'; unfold Puts; rw [h]; exact sub_ok (write_mid true a x b y hx)
theorem seek_to {β : Type} {C : Type} (c : C) (d : B) (q p : Nat) (i : Int) (hi : i = p) (R : Res (C × Mem) β) (k : Unit → Mem → Prop) : Sub ((mem true).seek (some i) 0) c ⟨d, q⟩ R k ↔ k () ⟨d, p⟩ := by
  subst hi; refine sub_ok ?_
  simp [mem]
/-- The header is corrected. -/
theorem patch_run {f c r k n size : Nat} (g : Good f c r k) {pre d : B} {L : Nat} {s : Wr × Mem} (h : Open true f c r k pre n size L d s) (hf : Fits f L) :
    ∃ s', patchHeader (mem true) s = (.ok (), s') ∧ Open true f c r k pre (L / (c * k)) L L d s' ∧ s'.1.opened = s.1.opened ∧ s'.1.written = s.1.written := by
  obtain ⟨w, m⟩ := s
  have h' := h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h
  dsimp only at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  subst h8
  have h9 := h9 rfl; have h11 := h11 rfl
  have hck := g.pos
  have hw : w.nch * w.width = ((c * k : Nat) : Int) := by rw [h4, h5]; push_cast; rfl
  by_cases he : L = size
  · refine ⟨_, ((patchHeader_only (mem true) () _ (.ok (), w, atEnd (pre ++ headBytes f c r k n size ++ d))).1 ?_).symm, ?_, rfl, rfl⟩
    · unfold PatchSteps PatchThen
      simp only [h1, Bool.true_eq_false, if_false]
      rw [if_pos (by rw [h6, h7, he])]; exact rfl
    · subst he; rw [← h12]; exact h'
  · have big := hf; unfold Fits at big
    let A : B := cs "WAVE" ++ cs "fmt " ++ le 4 16 ++ le 2 f ++ le 2 c ++ le 4 r ++ le 4 (c * r * k) ++ le 2 (c * k) ++ le 2 (k * 8)
    have hA : A.length = 28 := by simp [A, le_length, cs]
    refine ⟨({ w with dataL := w.dataW }, atEnd (pre ++ headBytes f c r k (L / (c * k)) L ++ d)), ((patchHeader_only (mem true) () _ _).1 ?_).symm, ⟨h1, h2, h3, h4, h5, h6, h6, rfl, fun _ => h9, h10, fun _ => h11, rfl⟩, rfl, rfl⟩
    unfold PatchSteps PatchThen
    simp only [h1, Bool.true_eq_false, if_false, h2, Bool.false_eq_true]
    rw [if_neg (by rw [h6, h7]; omega)]
    rw [sub_ok (show (mem true).tell (atEnd _) = (.ok _, atEnd _) from rfl)]
    simp only [h9, h10, h11, and_true]
    unfold atEnd
    rw [seek_to _ _ _ (pre.length + 4) _ (by push_cast; rfl)]
    have lenH : ∀ N D, (pre ++ headBytes f c r k N D ++ d).length = (pre ++ headBytes f c r k n size ++ d).length := by intro N D; simp [head_length]
    by_cases h33 : f = 3
    · have h33' : w.format = 3 := by rw [h3, h33]; rfl
      have hq : L / (c * k) < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
      have hh : ∀ N D, headBytes f c r k N D = cs "RIFF" ++ le 4 (48 + D + D % 2) ++ A ++ cs "fact" ++ le 4 4 ++ le 4 N ++ cs "data" ++ le 4 D := by intro N D; simp [headBytes, h33, A]
      simp only [h33, if_true, h33'] at big ⊢
      rw [puts_mid _ (pre ++ cs "RIFF") (le 4 (48 + size + size % 2)) (A ++ cs "fact" ++ le 4 4 ++ le 4 n ++ cs "data" ++ le 4 size ++ d) _ _ (pack_one (fldL (48 + L + L % 2) _ (by rw [h6]; push_cast; rfl) (by omega))) (by simp [le_length])
        _ _ (by rw [← h33, hh]; simp) rfl _ (by simp [cs])]
      dsimp only
      rw [seek_to _ _ _ (pre.length + 44) _ (by push_cast; rfl), if_neg (by rw [hw]; exact_mod_cast hck)]
      rw [puts_mid _ (pre ++ cs "RIFF" ++ le 4 (48 + L + L % 2) ++ A ++ cs "fact" ++ le 4 4) (le 4 n) (cs "data" ++ le 4 size ++ d) _ _ (pack_one (fldL (L / (c * k)) _ (by rw [h6, hw, Int.fdiv_eq_ediv_of_nonneg _ (by omega)]; rfl) hq)) (by simp [le_length])
        _ _ (by simp) rfl _ (by simp [cs, le_length, hA])]
      dsimp only
      rw [seek_to _ _ _ (pre.length + 52) _ (by push_cast; rfl)]
      rw [puts_mid _ (pre ++ cs "RIFF" ++ le 4 (48 + L + L % 2) ++ A ++ cs "fact" ++ le 4 4 ++ le 4 (L / (c * k)) ++ cs "data") (le 4 size) d _ _ (pack_one (fldL L _ h6 (by omega))) (by simp [le_length])
        _ (pre ++ headBytes f c r k (L / (c * k)) L ++ d) (by simp) (by rw [hh]; simp) _ (by simp [cs, le_length, hA])]
      dsimp only
      rw [seek_to _ _ _ (pre ++ headBytes f c r k (L / (c * k)) L ++ d).length _ (by rw [lenH, h33])]
      simp only [h33]; exact rfl
    · have h33' : ¬w.format = 3 := by rw [h3]; exact_mod_cast h33
      have hh : ∀ N D, headBytes f c r k N D = cs "RIFF" ++ le 4 (36 + D + D % 2) ++ A ++ cs "data" ++ le 4 D := by intro N D; simp [headBytes, h33, A]
      simp only [h33, if_false, h33'] at big ⊢
      rw [puts_mid _ (pre ++ cs "RIFF") (le 4 (36 + size + size % 2)) (A ++ cs "data" ++ le 4 size ++ d) _ _ (pack_one (fldL (36 + L + L % 2) _ (by rw [h6]; push_cast; rfl) (by omega))) (by simp [le_length])
        _ _ (by rw [hh]; simp) rfl _ (by simp [cs])]
      dsimp only
      rw [seek_to _ _ _ (pre.length + 40) _ (by push_cast; rfl)]
      rw [puts_mid _ (pre ++ cs "RIFF" ++ le 4 (36 + L + L % 2) ++ A ++ cs "data") (le 4 size) d _ _ (pack_one (fldL L _ h6 (by omega))) (by simp [le_length])
        _ (pre ++ headBytes f c r k (L / (c * k)) L ++ d) (by simp) (by rw [hh]; simp) _ (by simp [cs, le_length, hA])]
      dsimp only
      rw [seek_to _ _ _ (pre ++ headBytes f c r k (L / (c * k)) L ++ d).length _ (by rw [lenH (L / (c * k))])]
      exact rfl

/-! ### All calls -/

/-- What `writeframes` (true) or `writeframesraw` (false) does with some bytes -/
def wr1 (can : Bool) (x : Bool × B) : M (Wr × Mem) Unit := if x.1 = true then writeframes false (mem can) (.bytes x.2) else writeRaw false (mem can) (.bytes x.2)
def wrAll (can : Bool) : List (Bool × B) → M (Wr × Mem) Unit
  | [] => return ()
  | x :: r => do wr1 can x; wrAll can r
/-- `with wave.open(f, 'wb') as w: w.setparams(...)`, the writes, and `close` by the end of the block, for a file that is open -/
def session (can : Bool) (p : PArg) (l : List (Bool × B)) : M Mem Unit := do
  let w ← writeNew (mem can) false
  let _ ← within w (do setparams p; let _ ← writeEnter; finallyX (wrAll can l) (writeExit (mem can)))
def audio (l : List (Bool × B)) : B := (l.map (·.2)).flatten
theorem Fits.mono {f a b : Nat} (h : Fits f b) (hab : a ≤ b) : Fits f a := by
  unfold Fits at *
  by_cases h3 : f = 3
  · rw [if_pos h3] at *; omega
  · rw [if_neg h3] at *; omega
/-- `writeframes` leaves a header with the true size. -/
theorem frames_run {f c r k n size : Nat} (g : Good f c r k) {pre d : B} {s : Wr × Mem} (h : Open true f c r k pre n size d.length d s) (b : B) (hf : Fits f (d ++ b).length) :
    ∃ s', writeframes false (mem true) (.bytes b) s = (.ok (), s') ∧ Open true f c r k pre ((d ++ b).length / (c * k)) (d ++ b).length (d ++ b).length (d ++ b) s' ∧ s'.1.opened = s.1.opened := by
  obtain ⟨s1, h1, o1, op1, _⟩ := raw_run true g h b
  rw [← List.length_append] at o1
  by_cases he : s1.1.dataL = s1.1.dataW
  · refine ⟨s1, ?_, ?_, op1⟩
    · unfold writeframes; rw [bind_run, h1]; simp [bind_run, self_, he, pure_run]
    · have : size = (d ++ b).length := by have := o1.dataL; have := o1.dataW; omega
      have hn := o1.frames
      rw [hn, this] at o1; exact o1
  · obtain ⟨s2, h2, o2, op2, _⟩ := patch_run g o1 hf
    refine ⟨s2, ?_, o2, op2.trans op1⟩
    unfold writeframes; rw [bind_run, h1]; simp [bind_run, self_, he, h2]
theorem all_run {f c r k : Nat} (g : Good f c r k) {pre : B} : ∀ (l : List (Bool × B)) (n size : Nat) (d : B) (s : Wr × Mem), Open true f c r k pre n size d.length d s → s.1.opened = false → Fits f (d ++ audio l).length →
    ∃ n' size' s', wrAll true l s = (.ok (), s') ∧ Open true f c r k pre n' size' (d ++ audio l).length (d ++ audio l) s' ∧ s'.1.opened = false
  | [], n, size, d, s, h, hp, _ => ⟨n, size, s, rfl, by simpa [audio] using h, hp⟩
  | (x, b) :: l, n, size, d, s, h, hp, hf => by
    have e : d ++ audio ((x, b) :: l) = d ++ b ++ audio l := by simp [audio]
    rw [e] at hf ⊢
    cases x with
    | true =>
      obtain ⟨s1, h1, o1, p1⟩ := frames_run g h b (hf.mono (by simp))
      obtain ⟨n', size', s', h2, o2, p2⟩ := all_run g l _ _ _ s1 o1 (p1.trans hp) hf
      exact ⟨n', size', s', by rw [wrAll, bind_run]; simp only [wr1, if_true, h1, h2], o2, p2⟩
    | false =>
      obtain ⟨s1, h1, o1, p1, _⟩ := raw_run true g h b
      rw [← List.length_append] at o1
      obtain ⟨n', size', s', h2, o2, p2⟩ := all_run g l _ _ _ s1 o1 (p1.trans hp) hf
      exact ⟨n', size', s', by rw [wrAll, bind_run]; simp only [wr1, Bool.false_eq_true, if_false, h1, h2], o2, p2⟩
/-- `writeframesraw` only, for a file with or without a place -/
theorem raws_run (can : Bool) {f c r k n size : Nat} (g : Good f c r k) {pre : B} : ∀ (l : List (Bool × B)) (d : B) (s : Wr × Mem), (∀ x ∈ l, x.1 = false) → Open can f c r k pre n size d.length d s → s.1.opened = false →
    ∃ s', wrAll can l s = (.ok (), s') ∧ Open can f c r k pre n size (d ++ audio l).length (d ++ audio l) s' ∧ s'.1.opened = false
  | [], d, s, _, h, hp => ⟨s, rfl, by simpa [audio] using h, hp⟩
  | (x, b) :: l, d, s, hx, h, hp => by
    have hx0 : x = false := hx (x, b) (by simp)
    subst hx0
    obtain ⟨s1, h1, o1, p1, _⟩ := raw_run can g h b
    rw [← List.length_append] at o1
    obtain ⟨s', h2, o2, p2⟩ := raws_run can g l _ s1 (fun y hy => hx y (by simp [hy])) o1 (p1.trans hp)
    refine ⟨s', ?_, by simpa [audio] using o2, p2⟩
    rw [wrAll, bind_run]; simp only [wr1, Bool.false_eq_true, if_false, h1, h2]
theorem self_run {U C : Type} (s : C × U) : (self_ : M (C × U) C) s = (.ok s.1, s) := rfl
/-- `close`: the padding, the header, `flush` -/
theorem close_run (can : Bool) {f c r k n size : Nat} (g : Good f c r k) {pre d : B} {s : Wr × Mem} (h : Open can f c r k pre n size d.length d s) (hp : s.1.opened = false) (hf : Fits f d.length) (hc : can = true ∨ size = d.length) :
    ∃ s', writeExit (mem can) s = (.ok (), s') ∧ s'.2 = atEnd (pre ++ wavBytes f c r k d) := by
  have pad : ∃ s1 : Wr × Mem, (if s.1.dataW % 2 = 1 then put (mem can) [0] s else (.ok (), s)) = (.ok (), s1) ∧ Open can f c r k pre n size d.length (d ++ if d.length % 2 = 1 then [0] else []) s1 ∧ s1.1.opened = false := by
    obtain ⟨w, m⟩ := s
    have hw := h.dataW; have hm := h.file
    dsimp only at hw hm hp ⊢
    subst hm
    by_cases ho : d.length % 2 = 1
    · refine ⟨(w, atEnd (pre ++ headBytes f c r k n size ++ d ++ [0])), ?_, ?_, hp⟩
      · rw [if_pos (by omega)]; unfold put; rw [bind_run]; unfold low; rw [write_end]; rfl
      · rw [if_pos ho]; exact { h with file := by simp }
    · refine ⟨(w, atEnd (pre ++ headBytes f c r k n size ++ d)), ?_, ?_, hp⟩
      · rw [if_neg (by omega)]
      · rw [if_neg ho]; exact { h with file := by simp }
  obtain ⟨s1, h1, o1, p1⟩ := pad
  have fix : ∃ s2 : Wr × Mem, (if s1.1.dataL ≠ s1.1.dataW then patchHeader (mem can) s1 else (.ok (), s1)) = (.ok (), s2) ∧ s2.2 = atEnd (pre ++ wavBytes f c r k d) ∧ s2.1.opened = false := by
    have hw := o1.dataW; have hl := o1.dataL
    by_cases he : size = d.length
    · refine ⟨s1, if_neg (by omega), ?_, p1⟩
      rw [o1.file, o1.frames, he]; simp [wavBytes]
    · rcases hc with rfl | hc
      · obtain ⟨s2, h2, o2, p2, _⟩ := patch_run g o1 hf
        refine ⟨s2, by rw [if_pos (by omega), h2], ?_, p2.trans p1⟩
        rw [o2.file]; simp [wavBytes]
      · exact absurd hc he
  obtain ⟨s2, h2, o2, p2⟩ := fix
  have body : closeBody (mem can) s = (.ok (), s2) := by
    unfold closeBody
    simp only [bind_run, self_run, h.gone, if_true]
    rw [show low (mem can).truth s = (.ok true, s) from rfl]
    have he : ensureHeader (mem can) 0 s = (.ok (), s) := by unfold ensureHeader; simp [bind_run, self_run, h.header, pure_run]
    simp only [if_true, bind_run, he, self_run]
    by_cases ho : s.1.dataW % 2 = 1
    · rw [if_pos ho] at h1; simp only [if_pos ho, bind_run, h1, self_run]
      by_cases hd : s1.1.dataL ≠ s1.1.dataW
      · rw [if_pos hd] at h2; simp only [if_pos hd, bind_run, h2]; rfl
      · rw [if_neg hd] at h2; simp only [if_neg hd]; cases h2; rfl
    · rw [if_neg ho] at h1; cases h1; simp only [if_neg ho, bind_run, self_run]
      by_cases hd : s.1.dataL ≠ s.1.dataW
      · rw [if_pos hd] at h2; simp only [if_pos hd, bind_run, h2]; rfl
      · rw [if_neg hd] at h2; simp only [if_neg hd]; cases h2; rfl
  refine ⟨({ s2.1 with gone := true }, s2.2), ?_, o2⟩
  show finallyX (closeBody (mem can)) _ s = _
  unfold finallyX; rw [body]; simp [bind_run, set_, self_run, p2, pure_run]
/-- For a file without a place, `close` raises the OSError of `tell` if the size in the header is not that of the audio. -/
theorem close_bad {f c r k n size : Nat} {pre d : B} {s : Wr × Mem} (h : Open false f c r k pre n size d.length d s) (hp : s.1.opened = false) (hc : size ≠ d.length) :
    ∃ s', writeExit (mem false) s = (.error noSeek, s') ∧ s'.2 = atEnd (pre ++ headBytes f c r k n size ++ d ++ if d.length % 2 = 1 then [0] else []) := by
  obtain ⟨w, m⟩ := s
  have hw := h.dataW; have hm := h.file; have hl := h.dataL; have hg := h.gone; have hh := h.header
  dsimp only at hw hm hp hl hg hh
  subst hm
  have patch : ∀ d', patchHeader (mem false) (w, atEnd d') = (.error noSeek, w, atEnd d') := by
    intro d'
    refine ((patchHeader_only (mem false) () _ _).1 ?_).symm
    unfold PatchSteps PatchThen
    simp only [hh, hg, Bool.true_eq_false, Bool.false_eq_true, if_false]
    rw [if_neg (by omega)]
    exact (sub_err (show (mem false).tell (atEnd d') = (.error noSeek, atEnd d') from rfl)).2 rfl
  have body : closeBody (mem false) (w, atEnd (pre ++ headBytes f c r k n size ++ d)) = (.error noSeek, w, atEnd (pre ++ headBytes f c r k n size ++ d ++ if d.length % 2 = 1 then [0] else [])) := by
    unfold closeBody
    simp only [bind_run, self_run, hg, if_true]
    rw [show ∀ s : Wr × Mem, low (mem false).truth s = (.ok true, s) from fun _ => rfl]
    have he : ∀ m, ensureHeader (mem false) 0 (w, m) = (.ok (), w, m) := by intro m; unfold ensureHeader; simp [bind_run, self_run, hh, pure_run]
    simp only [if_true, bind_run, he, self_run]
    by_cases ho : d.length % 2 = 1
    · have hx : put (mem false) [0] (w, atEnd (pre ++ headBytes f c r k n size ++ d)) = (.ok (), w, atEnd (pre ++ headBytes f c r k n size ++ d ++ [0])) := by unfold put; rw [bind_run]; unfold low; rw [write_end]; rfl
      rw [if_pos (show w.dataW % 2 = 1 by omega), if_pos ho]
      simp only [bind_run, hx, self_run]
      rw [if_pos (show w.dataL ≠ w.dataW by omega)]; simp only [bind_run, patch]
    · rw [if_neg (show ¬w.dataW % 2 = 1 by omega), if_neg ho]
      simp only [bind_run, self_run]
      rw [if_pos (show w.dataL ≠ w.dataW by omega)]; simp only [bind_run, patch, List.append_nil]
  refine ⟨({ w with gone := true }, _), ?_, rfl⟩
  show finallyX (closeBody (mem false)) _ _ = _
  unfold finallyX; rw [body]; simp [bind_run, set_, self_run, hp, pure_run, atEnd]
/-- The size that the first header has: of the frames that were set, or of the whole frames in the first write -/
def firstLen : List (Bool × B) → Nat
  | [] => 0
  | x :: _ => x.2.length
def firstSize (n0 fs : Nat) (l : List (Bool × B)) : Nat := firstN n0 fs (firstLen l) * fs
/-- The parameters as `setparams` takes them -/
def par (f c r k n0 : Nat) (name : T) : PArg := .seven ⟨c, k, r, n0, cs "NONE", name⟩ f
theorem par_run (can : Bool) {f c r k : Nat} (g : Good f c r k) (n0 : Nat) (name : T) (pre : B) :
    ∃ s, setparams (par f c r k n0 name) (({} : Wr), atEnd pre) = (.ok (), s) ∧ Fresh f c r k n0 pre s ∧ s.1.opened = false := by
  refine ⟨_, ((setparams_only _ _ (.ok (), { ({} : Wr) with nch := c, format := f, width := k, rate := r, nframes := n0, comptype := some (cs "NONE"), compname := some name }, atEnd pre)).1 ?_).symm, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
  have hc := g.chan; have hf := g.form; have hr := g.rate
  refine ⟨fun h => absurd rfl h, fun _ => ?_⟩
  unfold par ParamsRule; dsimp only
  rw [if_neg (by omega), if_neg (by simp; omega), if_neg (by simp), if_neg, if_neg (by omega), if_neg (by simp)]
  · exact rfl
  · by_cases h3 : f = 3
    · subst h3; simp; omega
    · rw [if_neg (by omega)]; simp; omega
theorem ensure_first (can : Bool) {f c r k n0 : Nat} (g : Good f c r k) {pre : B} {s : Wr × Mem} (h : Fresh f c r k n0 pre s) (init : Nat) : ensureHeader (mem can) init s = writeHeader (mem can) init s := by
  have hc := g.chan; have hf := g.form; have hr := g.rate
  unfold ensureHeader
  simp only [bind_run, self_run, h.header, if_true]
  rw [if_neg (by rw [h.nch]; omega), if_neg (by rw [h.width]; omega), if_neg (by rw [h.rate]; omega)]
theorem ensure_open (can : Bool) {f c r k n size L : Nat} {pre d : B} {s : Wr × Mem} (h : Open can f c r k pre n size L d s) (i : Int) : ensureHeader (mem can) i s = (.ok (), s) := by
  unfold ensureHeader; simp [bind_run, self_run, h.header, pure_run]
/-- The first call makes the header, and is then as the same call after it. -/
theorem first_raw (can : Bool) {f c r k n0 : Nat} (g : Good f c r k) {pre : B} {s s1 : Wr × Mem} (h : Fresh f c r k n0 pre s) (b : B) {n size : Nat} (h1 : writeHeader (mem can) b.length s = (.ok (), s1)) (o1 : Open can f c r k pre n size 0 [] s1) :
    writeRaw false (mem can) (.bytes b) s = writeRaw false (mem can) (.bytes b) s1 := by
  unfold writeRaw
  have hd : ∀ s : Wr × Mem, low (Data.bytes b : Data Mem).get s = (.ok b, s) := fun _ => rfl
  rw [bind_run, hd]; dsimp only
  rw [bind_run, ensure_first can g h, h1]; dsimp only
  symm
  rw [bind_run, hd]; dsimp only
  rw [bind_run, ensure_open can o1]
theorem first_wr (can : Bool) {f c r k n0 : Nat} (g : Good f c r k) {pre : B} {s s1 : Wr × Mem} (h : Fresh f c r k n0 pre s) (x : Bool × B) {n size : Nat} (h1 : writeHeader (mem can) x.2.length s = (.ok (), s1)) (o1 : Open can f c r k pre n size 0 [] s1) :
    wr1 can x s = wr1 can x s1 := by
  unfold wr1; split
  · unfold writeframes; rw [bind_run, bind_run, first_raw can g h x.2 h1 o1]
  · exact first_raw can g h x.2 h1 o1
theorem first_close (can : Bool) {f c r k n0 : Nat} (g : Good f c r k) {pre : B} {s s1 : Wr × Mem} (h : Fresh f c r k n0 pre s) {n size : Nat} (h1 : writeHeader (mem can) 0 s = (.ok (), s1)) (o1 : Open can f c r k pre n size 0 [] s1) :
    writeExit (mem can) s = writeExit (mem can) s1 := by
  have : closeBody (mem can) s = closeBody (mem can) s1 := by
    unfold closeBody
    simp only [bind_run, self_run, h.gone, o1.gone, if_true]
    rw [show ∀ s : Wr × Mem, low (mem can).truth s = (.ok true, s) from fun _ => rfl, show ∀ s : Wr × Mem, low (mem can).truth s = (.ok true, s) from fun _ => rfl]
    simp only [if_true, bind_run]
    have e := ensure_first can g h 0
    rw [show ((0 : Nat) : Int) = 0 from rfl] at e
    rw [e, h1, ensure_open can o1]
  show finallyX (closeBody (mem can)) _ s = finallyX (closeBody (mem can)) _ s1
  unfold finallyX; rw [this]
/-- What `with wave.open(f, 'wb') as w` leaves behind what was in the file: the header with the true size and number of frames, the audio, and the padding. For any number of writes with `writeframes` or
`writeframesraw`, and whatever number of frames was set, if the file can seek; if it cannot, for writes with `writeframesraw`, or for one write, if the first header already has the true size. If it has not, OSError
of `tell` comes out at the end, and the file has the first header. -/
def WriteLaw : Prop := ∀ (can : Bool) (f c r k n0 : Nat) (name : T) (pre : B) (l : List (Bool × B)), Good f c r k → Fits f (audio l).length → Fits f (firstSize n0 (c * k) l) →
  (can = true ∨ ((∀ x ∈ l, x.1 = false) ∨ l.length = 1) ∧ firstSize n0 (c * k) l = (audio l).length → session can (par f c r k n0 name) l (atEnd pre) = (.ok (), atEnd (pre ++ wavBytes f c r k (audio l)))) ∧
  (can = false → (∀ x ∈ l, x.1 = false) → firstSize n0 (c * k) l ≠ (audio l).length → session can (par f c r k n0 name) l (atEnd pre) =
    (.error noSeek, atEnd (pre ++ headBytes f c r k (firstSize n0 (c * k) l / (c * k)) (firstSize n0 (c * k) l) ++ audio l ++ if (audio l).length % 2 = 1 then [0] else [])))
theorem session_run (can : Bool) (p : PArg) (l : List (Bool × B)) (m : Mem) (s1 s2 : Wr × Mem) (h1 : setparams p (({} : Wr), m) = (.ok (), s1)) (h2 : wrAll can l s1 = (.ok (), s2)) :
    session can p l m = ((writeExit (mem can) s2).1, (writeExit (mem can) s2).2.2) := by
  have hn : writeNew (mem can) false m = (.ok {}, m) := rfl
  unfold session
  rw [bind_run, hn]; dsimp only
  rw [bind_run]; unfold within
  rw [bind_run, h1]; dsimp only
  rw [bind_run, show ∀ s : Wr × Mem, (writeEnter : M (Wr × Mem) Wr) s = (.ok s.1, s) from fun _ => rfl]; dsimp only
  unfold finallyX; rw [h2]; dsimp only
  rcases writeExit (mem can) s2 with ⟨e | a, w, u⟩ <;> rfl
theorem write_law : WriteLaw := by
  intro can f c r k n0 name pre l g hf h0
  obtain ⟨s, h1, fr, op⟩ := par_run can g n0 name pre
  obtain ⟨s1, hh, o1, op1, _⟩ := header_run can f c r k n0 (firstLen l) g pre s fr h0
  have op1 := op1.trans op
  change Open can f c r k pre _ (firstSize n0 (c * k) l) 0 [] s1 at o1
  have hfr := o1.frames
  generalize firstN n0 (c * k) (firstLen l) = N0 at o1 hfr
  subst hfr
  -- the writes, from the state after the header
  have first : ∀ s2, l ≠ [] → wrAll can l s1 = (.ok (), s2) → wrAll can l s = (.ok (), s2) := by
    intro s2 hl h2
    cases l with
    | nil => exact absurd rfl hl
    | cons x l =>
      rw [wrAll, bind_run] at h2 ⊢
      rw [first_wr can g fr x hh o1]; exact h2
  have fin : ∀ s2, wrAll can l s1 = (.ok (), s2) → session can (par f c r k n0 name) l (atEnd pre) = ((writeExit (mem can) s2).1, (writeExit (mem can) s2).2.2) := by
    intro s2 h2
    by_cases hl : l = []
    · subst hl
      have : s2 = s1 := by simp only [wrAll, pure_run, Prod.mk.injEq] at h2; exact h2.2.symm
      subst this
      rw [session_run can _ [] _ s s h1 rfl, first_close can g fr hh o1]
    · exact session_run can _ l _ s s2 h1 (first s2 hl h2)
  refine ⟨fun hc => ?_, fun hcan hr hs => ?_⟩
  · have mid : ∃ n' size' s2, wrAll can l s1 = (.ok (), s2) ∧ Open can f c r k pre n' size' (audio l).length (audio l) s2 ∧ s2.1.opened = false ∧ (can = true ∨ size' = (audio l).length) := by
      by_cases hr : ∀ x ∈ l, x.1 = false
      · obtain ⟨s2, h2, o2, p2⟩ := raws_run can g l [] s1 hr o1 op1
        rw [List.nil_append] at o2
        exact ⟨_, _, s2, h2, o2, p2, hc.imp id (·.2)⟩
      · rcases hc with rfl | ⟨hl | hl, hs⟩
        · obtain ⟨n', size', s2, h2, o2, p2⟩ := all_run g l _ _ [] s1 o1 op1 (by simpa using hf)
          rw [List.nil_append] at o2
          exact ⟨n', size', s2, h2, o2, p2, .inl rfl⟩
        · exact absurd hl hr
        · obtain ⟨x, rfl⟩ := List.length_eq_one_iff.1 hl
          obtain ⟨s2, h2, o2, p2, _⟩ := raw_run can g o1 x.2
          have hx : x.1 = true := by simpa using hr
          have ha : audio [x] = x.2 := by simp [audio]
          rw [ha] at hs ⊢
          refine ⟨_, _, s2, ?_, by simpa using o2, p2.trans op1, .inr hs⟩
          rw [wrAll, bind_run]; unfold wr1; rw [if_pos hx]; unfold writeframes
          rw [bind_run, h2]; dsimp only
          have e : s2.1.dataL = s2.1.dataW := by
            have h1 := o2.dataW; have h3 := o2.dataL
            rw [h1, h3, hs]; simp
          simp [bind_run, self_run, e, pure_run, wrAll]
    obtain ⟨n', size', s2, h2, o2, p2, hc'⟩ := mid
    obtain ⟨s3, h3, e3⟩ := close_run can g o2 p2 hf hc'
    rw [fin s2 h2, h3]; dsimp only; rw [e3]
  · subst hcan
    obtain ⟨s2, h2, o2, p2⟩ := raws_run false g l [] s1 hr o1 op1
    rw [List.nil_append] at o2
    obtain ⟨s3, h3, e3⟩ := close_bad o2 p2 hs
    rw [fin s2 h2, h3]; dsimp only; rw [e3]
end PyLean.TextLibs.Wv
