import PyLean.CoreLibs.HttpMod.TextRows

/-!
A chunked body, however it is cut and by whichever methods it is read, gives the same bytes. The body is described by the grammar of RFC 9112, section 7.1, without
the model: lines with a size, that many bytes, two bytes, and at the end a line with 0, trailer lines and an empty line. The file is any file that does what
`io.BufferedReader` promises over a stream: `read1` and `peek` may give less than is asked for.
-/

namespace PyLean.CoreLibs.HttpMod

open PyLean PyLean.CoreLibs.Cli
set_option linter.unusedSectionVars false

/-- The bytes up to and with the first line feed, or all. -/
def upto : Bytes → Bytes
  | [] => []
  | c :: l => if c = 10 then [10] else c :: upto l

/-- `u` is a file whose bytes still to come are `rest`. -/
structure Stream {ω U : Type} (W : World ω U) (u : U) (rest : ω → Bytes) : Prop where
  readline : ∀ (n : Nat) (e : ω), ∃ e', W.readline u n e = (.ok ((upto (rest e)).take n), e') ∧ rest e' = (rest e).drop ((upto (rest e)).take n).length
  read : ∀ (n : Nat) (e : ω), ∃ e', W.read u (some n) e = (.ok ((rest e).take n), e') ∧ rest e' = (rest e).drop n
  readAll : ∀ e : ω, ∃ e', W.read u none e = (.ok (rest e), e') ∧ rest e' = []
  read1 : ∀ (n : Nat) (e : ω), ∃ p e', W.read1 u n e = (.ok p, e') ∧ p.length ≤ n ∧ rest e = p ++ rest e' ∧ (p = [] → n = 0 ∨ rest e = [])
  peek : ∀ (n : Int) (e : ω), ∃ p q e', W.peek u n e = (.ok p, e') ∧ rest e' = rest e ∧ rest e = p ++ q ∧ (p = [] → rest e = [])
  readinto : ∀ (n : Nat) (e : ω), ∃ e', W.readinto u n e = (.ok ((rest e).take n, ((rest e).take n).length), e') ∧ rest e' = (rest e).drop n
  close : ∀ e : ω, ∃ e', W.close u e = (.ok (), e') ∧ rest e' = rest e

/-- A line that is not too long. -/
def IsLine (m : Nat) (l : Bytes) : Prop := (∃ x, l = x ++ [10] ∧ 10 ∉ x) ∧ l.length ≤ m
/-- The size in the first line of a chunk: a number to the base 16 before a ';'. -/
def sizeOf (l : Bytes) : Option Int := intOf 16 (l.takeWhile (· ≠ 59))
/-- `Enc w d after`: the stream `w` is the body `d` in chunks, and `after` follows it. `m` is the longest line and `h` the number of trailer lines that are allowed. -/
inductive Enc (m h : Nat) : Bytes → Bytes → Bytes → Prop
  | last (l : Bytes) (ts : List Bytes) (after : Bytes) : IsLine m l → sizeOf l = some 0 → (∀ t ∈ ts, IsLine m t ∧ blank t = false) → ts.length ≤ h → Enc m h (l ++ (ts.flatten ++ ([13, 10] ++ after))) [] after
  | chunk (l c x w d after : Bytes) : IsLine m l → sizeOf l = some c.length → c ≠ [] → x.length = 2 → Enc m h w d after → Enc m h (l ++ (c ++ (x ++ w))) (c ++ d) after

theorem upto_line {x w : Bytes} (h : 10 ∉ x) : upto (x ++ [10] ++ w) = x ++ [10] := by
  induction x with
  | nil => simp [upto]
  | cons c x ih =>
    have h1 : c ≠ 10 := fun e => h (by simp [e])
    have h2 : 10 ∉ x := fun e => h (by simp [e])
    simp only [List.cons_append, upto, if_neg h1]; rw [ih h2]

section
variable {ω U α β : Type} {W : World ω U} {u : U} {rest : ω → Bytes}
theorem ev_bind {E σ : Type} {m : XM E σ α} {f : α → XM E σ β} {s s1 : σ} {a : α} (h : m s = (.ok a, s1)) : (m >>= f) s = f a s1 := by rw [bind_run, h]
theorem ev_fp {name : String} {f : U → Op ω U α} {s : RS ω U} {a : α} {e : ω} (hu : s.r.fp = some u) (h : f u s.ext = (.ok a, e)) : onFp name f s = (.ok a, { s with ext := e }) := by
  unfold onFp; rw [bind_run]; dsimp only [getH]; rw [hu]
  show ((f u s.ext).1, { s with ext := (f u s.ext).2 }) = _
  rw [h]
theorem ev_try {E σ : Type} {m : XM E σ α} {f : E → Option (XM E σ α)} {s s1 : σ} {a : α} (h : m s = (.ok a, s1)) : tryX m f s = (.ok a, s1) := by unfold tryX; rw [h]
theorem line_ev (S : Stream W u rest) {s : RS ω U} {l w : Bytes} (hu : s.r.fp = some u) (hl : IsLine W.maxLine l) (h : rest s.ext = l ++ w) :
    ∃ e, onFp "readline" (fun u => W.readline u (W.maxLine + 1)) s = (.ok l, { s with ext := e }) ∧ rest e = w := by
  obtain ⟨⟨x, rfl, hx⟩, hm⟩ := hl
  obtain ⟨e, h1, h2⟩ := S.readline (W.maxLine + 1) s.ext
  have t : (upto (rest s.ext)).take (W.maxLine + 1) = x ++ [10] := by rw [h, upto_line hx]; exact List.take_of_length_le (by omega)
  rw [t] at h1 h2
  refine ⟨e, ev_fp hu ?_, ?_⟩
  · exact_mod_cast h1
  · rw [h2, h, List.drop_left]
theorem lines_ev (S : Stream W u rest) (max : Int) : ∀ (ts : List Bytes) (n : Nat) (acc : List Bytes) (s : RS ω U) (w : Bytes), s.r.fp = some u → (∀ t ∈ ts, IsLine W.maxLine t ∧ blank t = false) → ts.length ≤ n → rest s.ext = ts.flatten ++ ([13, 10] ++ w) → 2 ≤ W.maxLine →
    ∃ e, linesLoop W (onFp "readline" fun u => W.readline u (W.maxLine + 1)) "trailer" max n acc s = (.ok (acc ++ ts), { s with ext := e }) ∧ rest e = w
  | [], n, acc, s, w, hu, _, _, h, hm => by
    obtain ⟨e, h1, h2⟩ := line_ev S (l := [13, 10]) (w := w) hu ⟨⟨[13], rfl, by decide⟩, hm⟩ (by simpa using h)
    refine ⟨e, ?_, h2⟩
    cases n <;> (unfold linesLoop; rw [ev_bind h1, if_neg (by simpa using hm), if_pos (by decide)]; simp [pure_run])
  | t :: ts, 0, acc, s, w, _, _, hn, _, _ => by simp at hn
  | t :: ts, n + 1, acc, s, w, hu, ht, hn, h, hm => by
    obtain ⟨e, h1, h2⟩ := line_ev S (l := t) (w := ts.flatten ++ ([13, 10] ++ w)) hu (ht t (by simp)).1 (by simpa using h)
    obtain ⟨e', h3, h4⟩ := lines_ev S max ts n (acc ++ [t]) { s with ext := e } w hu (fun t' m => ht t' (by simp [m])) (by simpa using hn) h2 hm
    refine ⟨e', ?_, h4⟩
    have hb : ¬ blank t = true := by simp [(ht t (by simp)).2]
    unfold linesLoop; rw [ev_bind h1, if_neg (by have := (ht t (by simp)).1.2; omega), if_neg hb, h3]; simp
theorem close_ev (S : Stream W u rest) {s : RS ω U} (hu : s.r.fp = some u) : ∃ e, closeConn W s = (.ok (), { s with r := { s.r with fp := none }, ext := e }) ∧ rest e = rest s.ext := by
  obtain ⟨e, h1, h2⟩ := S.close s.ext
  refine ⟨e, ?_, h2⟩
  unfold closeConn; rw [bind_run]; dsimp only [getH]; rw [hu]
  show ((W.close u s.ext).1, ({ s with r := { s.r with fp := none }, ext := (W.close u s.ext).2 } : RS ω U)) = _
  rw [h1]
theorem size_ev (S : Stream W u rest) {s : RS ω U} {l w : Bytes} {n : Int} (hu : s.r.fp = some u) (hl : IsLine W.maxLine l) (hn : sizeOf l = some n) (h : rest s.ext = l ++ w) :
    ∃ e, chunkSize W s = (.ok n, { s with ext := e }) ∧ rest e = w := by
  obtain ⟨e, h1, h2⟩ := line_ev S hu hl h
  refine ⟨e, ?_, h2⟩
  unfold sizeOf at hn
  unfold chunkSize; rw [ev_bind h1, if_neg (by have := hl.2; omega), hn]; rfl
/-- `read` of `n` bytes, that are there. -/
theorem fpRead_ev (S : Stream W u rest) {s : RS ω U} {c w : Bytes} {n : Int} (hu : s.r.fp = some u) (hn : n = c.length) (h : rest s.ext = c ++ w) :
    ∃ e, onFp "read" (fun u => W.read u (some n)) s = (.ok c, { s with ext := e }) ∧ rest e = w := by
  subst hn
  obtain ⟨e, h1, h2⟩ := S.read c.length s.ext
  rw [h, List.take_left] at h1; rw [h, List.drop_left] at h2
  exact ⟨e, ev_fp hu h1, h2⟩
theorem loop_ev (S : Stream W u rest) (amt : Nat) : ∀ (n : Nat) (data c : Bytes) (s : RS ω U) (w : Bytes), s.r.fp = some u → 0 < data.length → data.length + c.length = amt → c ≠ [] → c.length ≤ n → rest s.ext = c ++ w →
    ∃ e, safeLoop W amt n data data.length s = (.ok (data ++ c), { s with ext := e }) ∧ rest e = w
  | 0, data, c, s, w, _, _, _, hc, hn, _ => by simp at hn; exact absurd hn hc
  | n + 1, data, c, s, w, hu, hd, ha, hc, hn, h => by
    have hc' : 0 < c.length := List.length_pos_iff.2 hc
    obtain ⟨k, hk⟩ : ∃ k, k = min data.length (amt - data.length) := ⟨_, rfl⟩
    have kc : k ≤ c.length := by omega
    have e0 : c = c.take k ++ c.drop k := (List.take_append_drop k c).symm
    obtain ⟨e, h1, h2⟩ := fpRead_ev S (s := s) (c := c.take k) (w := c.drop k ++ w) (n := min (data.length : Int) (amt - data.length)) hu (by rw [List.length_take]; omega) (by rw [h, ← List.append_assoc, List.take_append_drop])
    unfold safeLoop; dsimp only; rw [ev_bind h1]
    by_cases g : k = c.length
    · rw [if_pos (by simp only [List.length_append, List.length_take]; omega)]
      refine ⟨e, ?_, by rw [h2, g]; simp⟩
      rw [g]; simp [pure_run]
    · rw [if_neg (by simp only [List.length_append, List.length_take]; omega), if_neg (by simp only [List.length_append, List.length_take]; omega)]
      obtain ⟨e', h3, h4⟩ := loop_ev S amt n (data ++ c.take k) (c.drop k) { s with ext := e } w hu (by simp only [List.length_append]; omega) (by simp only [List.length_append, List.length_take, List.length_drop]; omega)
        (by intro x; have := congrArg List.length x; simp at this; omega) (by rw [List.length_drop]; omega) h2
      refine ⟨e', ?_, h4⟩
      have : (data.length : Int) + min (data.length : Int) (amt - data.length) = ((data ++ c.take k).length : Nat) := by simp only [List.length_append, List.length_take]; omega
      rw [this, h3, List.append_assoc, List.take_append_drop]
theorem safe_ev (S : Stream W u rest) (hb : 0 < W.minBuf) {s : RS ω U} {c w : Bytes} {n : Int} (hu : s.r.fp = some u) (hn : n = c.length) (hf : c.length < W.fuel) (h : rest s.ext = c ++ w) :
    ∃ e, safeRead W n s = (.ok c, { s with ext := e }) ∧ rest e = w := by
  subst hn
  obtain ⟨k, hk⟩ : ∃ k, k = min c.length W.minBuf := ⟨_, rfl⟩
  obtain ⟨e, h1, h2⟩ := fpRead_ev S (s := s) (c := c.take k) (w := c.drop k ++ w) (n := min (c.length : Int) W.minBuf) hu (by rw [List.length_take]; omega) (by rw [h, ← List.append_assoc, List.take_append_drop])
  unfold safeRead; rw [ev_bind h1]
  by_cases g : k = c.length
  · rw [if_pos (by rw [List.length_take]; omega)]
    exact ⟨e, by rw [g]; simp [pure_run], by rw [h2, g]; simp⟩
  · rw [if_neg (by rw [List.length_take]; omega), if_neg (by rw [List.length_take]; omega)]
    obtain ⟨e', h3, h4⟩ := loop_ev S c.length W.fuel (c.take k) (c.drop k) { s with ext := e } w hu (by rw [List.length_take]; omega) (by simp only [List.length_take, List.length_drop]; omega)
      (by intro x; have := congrArg List.length x; simp at this; omega) (by rw [List.length_drop]; omega) h2
    refine ⟨e', ?_, h4⟩
    have : min (c.length : Int) W.minBuf = ((c.take k).length : Nat) := by rw [List.length_take]; omega
    rw [this, h3, List.take_append_drop]

/-! ### Where a response is in its body -/

/-- The number of trailer lines that a response allows. -/
def trailers (W : World ω U) (r : Resp U) : Nat := (r.maxHeaders.getD W.maxHeaders).toNat
/-- In the middle of a chunked body, with `d` still to come: before a line with a size; or in a chunk, or at its end, with `c` of it left. -/
def Inside (W : World ω U) (rest : ω → Bytes) (s : RS ω U) (d after : Bytes) : Prop :=
  (s.r.chunkLeft = none ∧ Enc W.maxLine (trailers W s.r) (rest s.ext) d after) ∨
  ∃ c x w d', s.r.chunkLeft = some (c.length : Int) ∧ rest s.ext = c ++ (x ++ w) ∧ x.length = 2 ∧ Enc W.maxLine (trailers W s.r) w d' after ∧ d = c ++ d'
/-- `d` is still to come, and `after` follows: inside, or at the end, where the file is closed and nothing of `after` has been read. -/
def On (W : World ω U) (u : U) (rest : ω → Bytes) (s : RS ω U) (d after : Bytes) : Prop :=
  s.r.chunked = some true ∧ s.r.method ≠ some (cs "HEAD") ∧ ((s.r.fp = some u ∧ (rest s.ext).length < W.fuel ∧ Inside W rest s d after) ∨ (s.r.fp = none ∧ d = [] ∧ rest s.ext = after))
theorem next_ev (S : Stream W u rest) (hm : 2 ≤ W.maxLine) {s : RS ω U} {d after : Bytes} (hu : s.r.fp = some u) (h : Enc W.maxLine (trailers W s.r) (rest s.ext) d after) :
    (∃ c x w d' e, (tryX (chunkSize W) fun e => if isExc W e "ValueError" then some (incomplete [] none) else none) s = (.ok (c.length : Int), { s with ext := e }) ∧ c ≠ [] ∧ rest e = c ++ (x ++ w) ∧ (rest e).length ≤ (rest s.ext).length ∧ x.length = 2 ∧ Enc W.maxLine (trailers W s.r) w d' after ∧ d = c ++ d') ∨
    (d = [] ∧ ∃ e e', (tryX (chunkSize W) fun e => if isExc W e "ValueError" then some (incomplete [] none) else none) s = (.ok 0, { s with ext := e }) ∧ trailer W { s with ext := e } = (.ok (), { s with ext := e' }) ∧ rest e' = after) := by
  generalize hw : rest s.ext = w0 at h
  cases h with
  | last l ts _ hl h0 ht hn =>
    right; refine ⟨rfl, ?_⟩
    obtain ⟨e, h1, h2⟩ := size_ev S hu hl h0 hw
    obtain ⟨e', h3, h4⟩ := lines_ev S (s.r.maxHeaders.getD W.maxHeaders) ts (trailers W s.r) [] { s with ext := e } after hu ht hn h2 hm
    refine ⟨e, e', ev_try h1, ?_, h4⟩
    unfold trailer; rw [bind_run]; dsimp only [getH]
    show (_ >>= _ : M ω U Unit) _ = _
    unfold trailers at h3; rw [ev_bind h3]; rfl
  | chunk l c x w d' _ hl hs hc hx he =>
    left
    obtain ⟨e, h1, h2⟩ := size_ev S hu hl hs hw
    exact ⟨c, x, w, d', e, ev_try h1, hc, h2, by rw [h2, ← hw, hw]; simp, hx, he, rfl⟩
/-- `_get_chunk_left` gives what is left of a chunk that has something left, or None at the end of the body. -/
theorem left_ev (S : Stream W u rest) (hm : 2 ≤ W.maxLine) (hb : 0 < W.minBuf) {s : RS ω U} {d after : Bytes} (hu : s.r.fp = some u) (hf : (rest s.ext).length < W.fuel) (h : Inside W rest s d after) :
    (∃ c x w d' e, getChunkLeft W s = (.ok (some (c.length : Int)), { s with r := { s.r with chunkLeft := some (c.length : Int) }, ext := e }) ∧ c ≠ [] ∧ rest e = c ++ (x ++ w) ∧ (rest e).length ≤ (rest s.ext).length ∧ x.length = 2 ∧ Enc W.maxLine (trailers W s.r) w d' after ∧ d = c ++ d') ∨
    (d = [] ∧ ∃ e, getChunkLeft W s = (.ok none, { s with r := { s.r with chunkLeft := none, fp := none }, ext := e }) ∧ rest e = after) := by
  -- the part after the end of the last chunk
  have go (s1 : RS ω U) (hu1 : s1.r.fp = some u) (he : Enc W.maxLine (trailers W s1.r) (rest s1.ext) d after) :
      let m : M ω U (Option Int) := (do
        let n ← tryX (chunkSize W) fun e => if isExc W e "ValueError" then some (incomplete [] none) else none
        if n = 0 then do
          trailer W
          closeConn W
          setR fun r => { r with chunkLeft := none }
          pure none
        else do
          setR fun r => { r with chunkLeft := some n }
          pure (some n))
      (∃ c x w d' e, m s1 = (.ok (some (c.length : Int)), { s1 with r := { s1.r with chunkLeft := some (c.length : Int) }, ext := e }) ∧ c ≠ [] ∧ rest e = c ++ (x ++ w) ∧ (rest e).length ≤ (rest s1.ext).length ∧ x.length = 2 ∧ Enc W.maxLine (trailers W s1.r) w d' after ∧ d = c ++ d') ∨
      (d = [] ∧ ∃ e, m s1 = (.ok none, { s1 with r := { s1.r with chunkLeft := none, fp := none }, ext := e }) ∧ rest e = after) := by
    intro m
    rcases next_ev S hm hu1 he with ⟨c, x, w, d', e, h1, h2, h3, h4, h5, h6, h7⟩ | ⟨h0, e, e', h1, h2, h3⟩
    · left; refine ⟨c, x, w, d', e, ?_, h2, h3, h4, h5, h6, h7⟩
      show (_ >>= _ : M ω U _) _ = _
      have : c.length ≠ 0 := fun g => h2 (List.length_eq_zero_iff.1 g)
      rw [ev_bind h1, if_neg (by omega)]; rfl
    · right; refine ⟨h0, ?_⟩
      obtain ⟨e2, h4, h5⟩ := close_ev S (s := { s1 with ext := e' }) hu1
      refine ⟨e2, ?_, by rw [h5]; exact h3⟩
      show (_ >>= _ : M ω U _) _ = _
      rw [ev_bind h1, if_pos rfl, ev_bind h2, ev_bind h4]; rfl
  rcases h with ⟨h0, he⟩ | ⟨c, x, w, d', h0, h1, h2, h3, h4⟩
  · have := go s hu he
    unfold getChunkLeft; rw [bind_run]; dsimp only [getH]; rw [h0]
    simpa only [reduceCtorEq, or_false, ite_true, ite_false, bind_run, pure_run] using this
  · by_cases hc : c = []
    · subst hc
      obtain ⟨e, h5, h6⟩ := safe_ev S hb (s := s) (c := x) (w := w) (n := 2) hu (by simp [h2]) (by rw [h1] at hf; simp at hf; omega) (by simpa using h1)
      have := go { s with ext := e } hu (by show Enc _ _ (rest e) d after; rw [h6, h4]; exact h3)
      have hl : (rest e).length ≤ (rest s.ext).length := by rw [h6, h1]; simp
      unfold getChunkLeft; rw [bind_run]; dsimp only [getH]; rw [h0]
      simp only [List.length_nil, Int.ofNat_zero, Int.natCast_zero, reduceCtorEq, false_or, ite_true]
      rw [bind_run, h5]
      rcases this with ⟨c, x, w, d', e', g1, g2, g3, g4, g5⟩ | ⟨g0, e', g1, g2⟩
      · exact .inl ⟨c, x, w, d', e', g1, g2, g3, Nat.le_trans g4 hl, g5⟩
      · exact .inr ⟨g0, e', g1, g2⟩
    · left; refine ⟨c, x, w, d', s.ext, ?_, hc, h1, Nat.le_refl _, h2, h3, h4⟩
      have : c.length ≠ 0 := fun g => hc (List.length_eq_zero_iff.1 g)
      unfold getChunkLeft; rw [bind_run]; dsimp only [getH]
      rw [if_neg (by rw [h0]; simp [hc]), ← h0]; rfl
end

end PyLean.CoreLibs.HttpMod
