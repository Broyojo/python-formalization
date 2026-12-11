import PyLean.Pickle.UModel

/-!
`_Unframer` over a user file (`Lib/pickle.py:260-326`) and `_Unpickler.load_frame`
(:1369-1373): the exact outcome, file calls and frame state for every file and state.
-/

namespace PyLean.Pickle.U

open PyLean PyLean.Pickle

/-! ## Running `UM` actions -/

theorem run_bind {α β : Type} (m : UM α) (f : α → UM β) (s : US) :
    (m >>= f) s = match m s with
      | .ok a s' => f a s'
      | .error e s' => .error e s' := by
  show EStateM.bind m f s = _
  unfold EStateM.bind
  cases m s <;> rfl
theorem run_get (s : US) : (get : UM US) s = .ok s s := rfl
theorem run_set (s t : US) : (set t : UM PUnit) s = .ok ⟨⟩ t := rfl
theorem run_modify (f : US → US) (s : US) : (modify f : UM PUnit) s = .ok ⟨⟩ (f s) := rfl
theorem run_pure {α : Type} (a : α) (s : US) : (pure a : UM α) s = .ok a s := rfl
theorem run_throw {α : Type} (e : PyExc) (s : US) : (throw e : UM α) s = .error e s := rfl

theorem minReadBufSize_val : minReadBufSize = 1048576 := rfl

/-! ## The chunked read -/

/-- `min(size, 1 MiB · 2^k)`: what `_chunked_file_read` has asked for after `k + 1` calls
when no answer was short. -/
def tot (size k : Nat) : Nat := min size (minReadBufSize * 2 ^ k)

/-- The argument of the `k`-th `file_read` call: 1 MiB (or `size`), then each call asks for
as much as has been read so far, the last one only for what is missing. -/
def req (size : Nat) : Nat → Nat
  | 0 => tot size 0
  | k + 1 => tot size (k + 1) - tot size k

theorem tot_lt_succ {size k : Nat} (h : tot size k < size) : tot size k < tot size (k + 1) := by
  unfold tot at *
  rw [minReadBufSize_val, Nat.pow_succ] at *
  have hp : 0 < 2 ^ k := Nat.two_pow_pos k
  generalize 2 ^ k = x at *
  omega

/-- The calls of `_chunked_file_read(size)` (and of the loop of `load_bytearray8`) as a
sequence: call `k` asks `rd` for `req size k`; the bytes so far are `acc ++ d`; it stops
after a call that ends the request, or after the first answer that leaves the total length
different from `tot size k` (a short or a long read). An exception from `rd` propagates. -/
def growSteps (rd : Nat → UM Bytes) (size k : Nat) (acc : Bytes) (s : US) : EStateM.Result PyExc US Bytes :=
  match rd (req size k) s with
  | .error e s' => .error e s'
  | .ok d s' =>
    if h : tot size k < size ∧ (acc ++ d).length = tot size k then growSteps rd size (k + 1) (acc ++ d) s'
    else .ok (acc ++ d) s'
termination_by size - tot size k
decreasing_by have := tot_lt_succ h.1; omega

/-- `_chunked_file_read` reads with `self.file_read`. -/
abbrev chunkSteps (F : File) : Nat → Nat → Bytes → US → EStateM.Result PyExc US Bytes := growSteps (fileRead F)

theorem req_succ {size k : Nat} (h : tot size k < size) :
    min (tot size k) (size - tot size k) = req size (k + 1) ∧
      tot size k + req size (k + 1) = tot size (k + 1) := by
  show _ = tot size (k + 1) - tot size k ∧ _ + (tot size (k + 1) - tot size k) = _
  unfold tot at *
  rw [minReadBufSize_val, Nat.pow_succ] at *
  have hp : 0 < 2 ^ k := Nat.two_pow_pos k
  generalize 2 ^ k = x at *
  omega

theorem growLoop_eq (rd : Nat → UM Bytes) (size : Nat) :
    ∀ (fuel k : Nat) (b : Bytes) (s : US), size - tot size k ≤ fuel →
      growLoop rd fuel size (tot size k) b s =
        if tot size k < size ∧ b.length = tot size k then growSteps rd size (k + 1) b s else .ok b s := by
  intro fuel
  induction fuel with
  | zero =>
    intro k b s h
    have : ¬ (tot size k < size ∧ b.length = tot size k) := fun hc => by omega
    rw [if_neg this]; rfl
  | succ n ih =>
    intro k b s h
    by_cases hc : tot size k < size ∧ b.length = tot size k
    · rw [if_pos hc]
      obtain ⟨e1, e2⟩ := req_succ hc.1
      have hlt := tot_lt_succ hc.1
      simp only [growLoop, if_pos hc]
      rw [run_bind, e1, e2, growSteps]
      rcases rd (req size (k + 1)) s with ⟨d, s'⟩ | ⟨e, s'⟩
      · simp only
        rw [ih (k + 1) (b ++ d) s' (by omega), dite_eq_ite]
      · rfl
    · rw [if_neg hc]
      simp only [growLoop, if_neg hc]
      rfl

theorem chunkedFileRead_eq (F : File) (size : Nat) (s : US) :
    chunkedFileRead F size s = chunkSteps F size 0 [] s := by
  have h0 : min size minReadBufSize = tot size 0 := by simp [tot]
  unfold chunkedFileRead
  have hr : req size 0 = tot size 0 := rfl
  simp only [chunkSteps]
  rw [run_bind, h0, growSteps, hr]
  rcases h : fileRead F (tot size 0) s with ⟨d, s'⟩ | ⟨e, s'⟩
  · simp only [List.nil_append, dite_eq_ite]
    exact growLoop_eq (fileRead F) size size 0 d s' (by omega)
  · rfl

/-- **`_Unframer._chunked_file_read`** (`Lib/pickle.py:310-317`) for every size, file and
state: it is `chunkSteps`, whose `k`-th call asks for `req size k`; with no short answer
the calls ask for `min(size, 1 MiB)` and then double the total, `tot size k =
min(size, 2^20 · 2^k)`, and their sizes add up to `size`. -/
def ChunkedSpec : Prop :=
  (∀ (F : File) (size : Nat) (s : US), chunkedFileRead F size s = chunkSteps F size 0 [] s) ∧
  (∀ size k : Nat, (List.range (k + 1)).foldl (fun a i => a + req size i) 0 = tot size k) ∧
  (∀ size : Nat, ∃ k, tot size k = size)

theorem req_sum (size : Nat) : ∀ k, (List.range (k + 1)).foldl (fun a i => a + req size i) 0 = tot size k
  | 0 => by simp [req]
  | k + 1 => by
    rw [List.range_succ, List.foldl_append, req_sum size k]
    simp only [List.foldl_cons, List.foldl_nil, req]
    have : tot size k ≤ tot size (k + 1) := by
      unfold tot; rw [Nat.pow_succ, minReadBufSize_val]
      have hp : 0 < 2 ^ k := Nat.two_pow_pos k
      generalize 2 ^ k = x at *
      omega
    omega

theorem chunkedSpec_proven : ChunkedSpec := by
  refine ⟨chunkedFileRead_eq, req_sum, fun size => ⟨size, ?_⟩⟩
  unfold tot
  have : size < 2 ^ size := Nat.lt_two_pow_self
  have : 2 ^ size ≤ minReadBufSize * 2 ^ size := Nat.le_mul_of_pos_left _ (by rw [minReadBufSize_val]; decide)
  omega

/-! ## `read`, `readline`, `readinto`, `load_frame` -/

/-- What `_Unframer.read(n)` does: within a frame, the next `n` bytes of it; an exhausted
frame is dropped and the file asked for `n` (one call, not chunked); a frame with fewer
than `n` bytes left raises; without a frame, the chunked read. -/
def readSpec (F : File) (n : Nat) (s : US) : EStateM.Result PyExc US Bytes :=
  match s.frame with
  | some (f, fp) =>
    if f.drop fp = [] ∧ n ≠ 0 then fileRead F n { s with frame := none }
    else if (f.drop fp).length < n then
      .error (unpicklingError "pickle exhausted before end of frame")
        { s with frame := some (f, fp + (f.drop fp).length) }
    else .ok ((f.drop fp).take n) { s with frame := some (f, fp + n) }
  | none => chunkSteps F n 0 [] s

theorem uRead_eq (F : File) (n : Nat) (s : US) : uRead F n s = readSpec F n s := by
  unfold uRead readSpec
  rw [run_bind, run_get]
  rcases s with ⟨log, frame, buf, lists, sid, mt, memo, fresh, cbl, aid, proto, mods, ec, ir, fx⟩
  cases frame with
  | none => exact chunkedFileRead_eq F n _
  | some fr =>
    obtain ⟨f, fp⟩ := fr
    simp only
    rw [run_bind, run_set]
    simp only
    by_cases h1 : (f.drop fp).take n = [] ∧ n ≠ 0
    · have h1' : f.drop fp = [] ∧ n ≠ 0 := by
        refine ⟨?_, h1.2⟩
        rcases h1 with ⟨ht, hn⟩
        rcases List.take_eq_nil_iff.mp ht with h | h
        · exact absurd h hn
        · exact h
      rw [if_pos h1, if_pos h1', run_bind, run_modify, h1.1]
    · have h1' : ¬ (f.drop fp = [] ∧ n ≠ 0) := by
        intro hc; apply h1; refine ⟨?_, hc.2⟩; rw [hc.1]; simp
      rw [if_neg h1, if_neg h1']
      by_cases h2 : ((f.drop fp).take n).length < n
      · have h2' : (f.drop fp).length < n := by
          rw [List.length_take] at h2; omega
        have ht : (f.drop fp).take n = f.drop fp := List.take_of_length_le (by omega)
        rw [if_pos h2, if_pos h2', run_throw, ht]
      · have h2' : ¬ (f.drop fp).length < n := by
          rw [List.length_take] at h2; omega
        have hl : ((f.drop fp).take n).length = n := by rw [List.length_take]; omega
        rw [if_neg h2, if_neg h2', run_pure, hl]

/-- **`_Unframer.read(n)`** (`Lib/pickle.py:284-295`) with **`_Unframer.__init__`**
(:262-265), for every file, size and state: `readSpec`. Right after `__init__` there is no
frame, so the first read is the chunked read of `file_read`. -/
def ReadSpec : Prop :=
  (∀ (F : File) (n : Nat) (s : US), uRead F n s = readSpec F n s) ∧
  (∀ (F : File) (n : Nat) (s : US), uRead F n (unframerInit s) = chunkSteps F n 0 [] (unframerInit s))

theorem readSpec_proven : ReadSpec :=
  ⟨uRead_eq, fun F n s => by rw [uRead_eq]; rfl⟩

theorem lineOf_nil_iff (r : Bytes) : lineOf r = [] ↔ r = [] := by
  cases r with
  | nil => simp [lineOf]
  | cons c r => simp only [lineOf]; split <;> simp

theorem lineOf_no_nl (r : Bytes) (h : nl ∉ r) : lineOf r = r := by
  induction r with
  | nil => rfl
  | cons c r ih =>
    simp only [List.mem_cons, not_or] at h
    simp only [lineOf, if_neg (Ne.symm h.1), ih h.2]

theorem lineOf_nl (r : Bytes) (h : nl ∈ r) : (lineOf r).getLast? = some nl := by
  induction r with
  | nil => simp at h
  | cons c r ih =>
    simp only [lineOf]
    by_cases hc : c = nl
    · rw [if_pos hc, hc]; rfl
    · rw [if_neg hc]
      have hr : nl ∈ r := by
        rcases List.mem_cons.mp h with h | h
        · exact absurd h.symm hc
        · exact h
      have hne : lineOf r ≠ [] := fun he => by
        rw [(lineOf_nil_iff r).mp he] at hr; simp at hr
      rw [List.getLast?_cons, ih hr]
      cases hl : lineOf r with
      | nil => exact absurd hl hne
      | cons x xs => simp [hl] at ih ⊢

/-- The line `BytesIO.readline()` returns: up to and including the first newline. -/
theorem lineOf_prefix (r : Bytes) : ∃ t, r = lineOf r ++ t ∧ nl ∉ (lineOf r).dropLast := by
  induction r with
  | nil => exact ⟨[], rfl, by simp [lineOf]⟩
  | cons c r ih =>
    obtain ⟨t, ht, hn⟩ := ih
    simp only [lineOf]
    by_cases hc : c = nl
    · rw [if_pos hc]; exact ⟨r, by simp [hc], by simp⟩
    · rw [if_neg hc]
      refine ⟨t, by rw [List.cons_append, ← ht], ?_⟩
      cases hl : lineOf r with
      | nil => simp
      | cons x xs =>
        rw [hl] at hn
        rw [List.dropLast_cons_cons]
        simp only [List.mem_cons, not_or]
        exact ⟨Ne.symm hc, hn⟩

/-- What `_Unframer.readline()` does: within a frame, the rest of the frame up to and
including the first newline (`lineOf`, which `lineOf_prefix` pins); an exhausted frame is
dropped and the file's `readline()` answers; a frame whose rest has no newline is consumed
and raises; without a frame, the file's `readline()` (one call, its answer unchecked). -/
def readlineSpec (F : File) (s : US) : EStateM.Result PyExc US Bytes :=
  match s.frame with
  | some (f, fp) =>
    if f.drop fp = [] then fileReadline F { s with frame := none }
    else if nl ∉ f.drop fp then
      .error (unpicklingError "pickle exhausted before end of frame")
        { s with frame := some (f, fp + (f.drop fp).length) }
    else .ok (lineOf (f.drop fp)) { s with frame := some (f, fp + (lineOf (f.drop fp)).length) }
  | none => fileReadline F s

/-- **`_Unframer.readline()`** (`Lib/pickle.py:297-308`), for every file and state. -/
def ReadlineSpec : Prop :=
  (∀ (F : File) (s : US), uReadline F s = readlineSpec F s) ∧
  (∀ r : Bytes, ∃ t, r = lineOf r ++ t ∧ nl ∉ (lineOf r).dropLast)

theorem readlineSpec_proven : ReadlineSpec := by
  refine ⟨fun F s => ?_, lineOf_prefix⟩
  unfold uReadline readlineSpec
  rw [run_bind, run_get]
  rcases s with ⟨log, frame, buf, lists, sid, mt, memo, fresh, cbl, aid, proto, mods, ec, ir, fx⟩
  cases frame with
  | none => rfl
  | some fr =>
    obtain ⟨f, fp⟩ := fr
    simp only
    rw [run_bind, run_set]
    simp only
    by_cases h1 : f.drop fp = []
    · have : lineOf (f.drop fp) = [] := (lineOf_nil_iff _).mpr h1
      rw [if_pos this, if_pos h1, run_bind, run_modify, this]
    · have hne : lineOf (f.drop fp) ≠ [] := fun he => h1 ((lineOf_nil_iff _).mp he)
      rw [if_neg hne, if_neg h1]
      by_cases h2 : nl ∈ f.drop fp
      · rw [if_neg (by rw [lineOf_nl _ h2]; simp), if_neg (by simpa using h2), run_pure]
      · have hl := lineOf_no_nl _ h2
        have hlast : (f.drop fp).getLast? ≠ some nl := by
          intro he
          exact h2 (List.mem_of_getLast? he)
        rw [hl, if_pos hlast, if_pos h2, run_throw]

/-- What `_Unframer.readinto(buf)` does to `US.buf` (`n = len(buf)`): within a frame, the
next `n` bytes overwrite `buf` and `n` is returned; an exhausted frame is dropped and
`buf[:] = file_read(n)`, returning `n` whatever the file answered; a frame with fewer
than `n` bytes left copies them over the start of `buf` and raises; without a frame,
`buf[:] = file_read(n)` and `n`. -/
def readintoSpec (F : File) (s : US) : EStateM.Result PyExc US Nat :=
  let n := s.buf.length
  match s.frame with
  | some (f, fp) =>
    if f.drop fp = [] ∧ n ≠ 0 then
      match fileRead F n { s with frame := none } with
      | .ok d s' => .ok n { s' with buf := d }
      | .error e s' => .error e s'
    else if (f.drop fp).length < n then
      .error (unpicklingError "pickle exhausted before end of frame")
        { s with frame := some (f, fp + (f.drop fp).length),
                 buf := f.drop fp ++ s.buf.drop (f.drop fp).length }
    else .ok n { s with frame := some (f, fp + n), buf := (f.drop fp).take n }
  | none =>
    match fileRead F n s with
    | .ok d s' => .ok n { s' with buf := d }
    | .error e s' => .error e s'

/-- **`_Unframer.readinto(buf)`** (`Lib/pickle.py:267-282`), for every file, buffer and
state. -/
def ReadintoSpec : Prop := ∀ (F : File) (s : US), uReadinto F s = readintoSpec F s

theorem readintoSpec_proven : ReadintoSpec := by
  intro F s
  rcases s with ⟨log, frame, buf, lists, sid, mt, memo, fresh, cbl, aid, proto, mods, ec, ir, fx⟩
  cases frame with
  | none =>
    simp only [uReadinto, readintoSpec, run_bind, run_get, run_modify, run_pure]
    rcases fileRead F buf.length _ with ⟨d, s'⟩ | ⟨e, s'⟩ <;> rfl
  | some fr =>
    obtain ⟨f, fp⟩ := fr
    by_cases h1 : f.drop fp = [] ∧ buf.length ≠ 0
    · have h1' : ((f.drop fp).take buf.length).length = 0 ∧ buf.length ≠ 0 := by
        rw [h1.1]; simp [h1.2]
      simp only [uReadinto, readintoSpec, run_bind, run_get, run_set, run_modify, run_pure, if_pos h1, if_pos h1']
      rw [h1.1]
      simp only [List.take_nil, List.nil_append, List.drop_zero, List.length_nil, Nat.add_zero]
      rcases fileRead F buf.length _ with ⟨d, s'⟩ | ⟨e, s'⟩ <;> rfl
    · have h1' : ¬ (((f.drop fp).take buf.length).length = 0 ∧ buf.length ≠ 0) := by
        intro hc; apply h1; refine ⟨?_, hc.2⟩
        have := hc.1; rw [List.length_take] at this
        exact List.eq_nil_of_length_eq_zero (by omega)
      by_cases h2 : (f.drop fp).length < buf.length
      · have h2' : ((f.drop fp).take buf.length).length < buf.length := by
          rw [List.length_take]; omega
        have ht : (f.drop fp).take buf.length = f.drop fp := List.take_of_length_le (by omega)
        simp only [uReadinto, readintoSpec, run_bind, run_get, run_set, run_throw, if_neg h1, if_neg h1',
          if_pos h2, if_pos h2']
        rw [ht]
      · have h2' : ¬ ((f.drop fp).take buf.length).length < buf.length := by
          rw [List.length_take]; omega
        have hl : ((f.drop fp).take buf.length).length = buf.length := by rw [List.length_take]; omega
        simp only [uReadinto, readintoSpec, run_bind, run_get, run_set, run_pure, if_neg h1, if_neg h1',
          if_neg h2, if_neg h2']
        rw [hl, List.drop_length, List.append_nil]

/-- What `_Unframer.load_frame(size)` does: a current frame is read to its end, and if
anything was left the call raises; then the chunked read of `size` bytes, `EOFError` if
fewer came back, else the bytes become the new frame (more than `size` stay in it). -/
def afterFrame (F : File) (size : Nat) (s1 : US) : EStateM.Result PyExc US Unit :=
  match chunkSteps F size 0 [] s1 with
  | .error e s2 => .error e s2
  | .ok d s2 => if d.length < size then .error (eofError "") s2 else .ok () { s2 with frame := some (d, 0) }

def startFrameSpec (F : File) (size : Nat) (s : US) : EStateM.Result PyExc US Unit :=
  match s.frame with
  | some (f, fp) =>
    if f.drop fp ≠ [] then
      .error (unpicklingError "beginning of a new frame before end of current frame")
        { s with frame := some (f, fp + (f.drop fp).length) }
    else afterFrame F size { s with frame := some (f, fp + (f.drop fp).length) }
  | none => afterFrame F size s

/-- **`_Unframer.load_frame`** (`Lib/pickle.py:319-326`), for every file, size and state. -/
def StartFrameSpec : Prop := ∀ (F : File) (size : Nat) (s : US), uStartFrame F size s = startFrameSpec F size s

theorem afterFrame_eq (F : File) (size : Nat) (s1 : US) :
    (do
      let data ← chunkedFileRead F size
      if data.length < size then throw (eofError "")
      else modify fun s => { s with frame := some (data, 0) } : UM Unit) s1 = afterFrame F size s1 := by
  rw [run_bind, chunkedFileRead_eq, afterFrame]
  rcases chunkSteps F size 0 [] s1 with ⟨d, s2⟩ | ⟨e, s2⟩
  · simp only
    split
    · rfl
    · rfl
  · rfl

theorem startFrameSpec_proven : StartFrameSpec := by
  intro F size s
  rcases s with ⟨log, frame, buf, lists, sid, mt, memo, fresh, cbl, aid, proto, mods, ec, ir, fx⟩
  cases frame with
  | none =>
    simp only [uStartFrame, startFrameSpec, run_bind, run_get, run_pure]
    exact (run_bind _ _ _).symm.trans (afterFrame_eq F size _)
  | some fr =>
    obtain ⟨f, fp⟩ := fr
    by_cases h : f.drop fp ≠ []
    · simp only [uStartFrame, startFrameSpec, run_bind, run_get, run_set, run_throw, if_pos h]
    · simp only [uStartFrame, startFrameSpec, run_bind, run_get, run_set, run_pure, if_neg h]
      exact (run_bind _ _ _).symm.trans (afterFrame_eq F size _)

/-- **`_Unpickler.load_frame`** (`Lib/pickle.py:1369-1373`): `unpack('<Q', self.read(8))`
(any exception of `read` propagates; an answer of other than 8 bytes is `struct.error`),
then `ValueError` above `sys.maxsize` (reachable: 8 bytes go to `2^64 - 1`), then
`_Unframer.load_frame`. -/
def LoadFrameSpec : Prop :=
  ∀ (F : File) (s : US), uLoadFrame F s =
    match uRead F 8 s with
    | .error e s1 => .error e s1
    | .ok d s1 =>
      if d.length ≠ 8 then .error (structError "unpack requires a buffer of 8 bytes") s1
      else if leNat d > 2 ^ 63 - 1 then .error (.valueError s!"frame size > sys.maxsize: {leNat d}") s1
      else startFrameSpec F (leNat d) s1

theorem loadFrameSpec_proven : LoadFrameSpec := by
  intro F s
  unfold uLoadFrame uUnpack
  rw [run_bind, run_bind]
  cases uRead F 8 s with
  | error e s1 => rfl
  | ok d s1 =>
    simp only
    by_cases h : d.length = 8
    · rw [if_pos h, if_neg (by omega), run_pure]
      simp only
      unfold ssizeMaxN
      split
      · rfl
      · exact startFrameSpec_proven F _ s1
    · rw [if_neg h, if_pos h, run_throw]
      rfl

end PyLean.Pickle.U
