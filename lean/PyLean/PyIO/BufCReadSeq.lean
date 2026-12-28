import PyLean.PyIO.BufCReadMeth

/-! Sequences of reads of a quiet reader (PyIO/BufCRead.lean). -/

namespace PyLean.PyIO

open PyLean

namespace BC2

/-! ### A sequence of reads -/

/-- `[f.read(n) for n in ns]`. -/
def reads (f : Int → BM Val) : List Int → BM (List Val)
  | [] => pure []
  | n :: ns => do
    let v ← f n
    let vs ← reads f ns
    pure (v :: vs)

/-- 1. However the raw stream cuts its bytes into short answers, `None` and retried interrupts, the
results of any reads joined together are the bytes of the stream from where the caller was, none lost
and none twice. 2. An open raw stream that answers in full: `read(n)` is the next `n` bytes, fewer only
at the end. 3. But an exception of the raw stream loses the bytes that the same call had read before:
after it the caller is further on than before the call. -/
def ReadsOf (f : Int → BM Val) : Prop :=
  (∀ (m : Int) (R : CH) (ns : List Int) (s t : BufS) (vs : List Val), Ready m s → s.raw.closed = false →
    (∀ n ∈ ns, 0 ≤ n ∧ n ≤ m ∧ allocBytes n = .ok ()) → reads f ns R s = (t, .ok vs) →
    Ready m t ∧ vs.length = ns.length ∧
      here t = here s + (vs.flatMap Val.bytesOf).length ∧
      vs.flatMap Val.bytesOf = slice s.raw.data (here s) (vs.flatMap Val.bytesOf).length) ∧
  (∀ (m n : Int) (R : CH) (s : BufS), Ready m s → s.raw.closed = false → s.raw.rs = [] → 0 ≤ n → n ≤ m →
    allocBytes n = .ok () →
    ∃ t, Ready m t ∧ f n R s = (t, .ok (.bytes (slice s.raw.data (here s) n.toNat))) ∧
      here t = here s + (slice s.raw.data (here s) n.toNat).length) ∧
  (∃ (m n : Int) (s : BufS), Ready m s ∧ s.raw.closed = false ∧ 0 ≤ n ∧ n ≤ m ∧ here s = 0 ∧
    ∀ R, (match f n R s with | (t, .error _) => some (here t) | _ => none) = some 2)

theorem slice_to_end (x : List Nat) (a n k : Nat) (h : x.length ≤ a + k) (hk : k ≤ n) : slice x a k = slice x a n := by
  simp only [slice]
  rw [List.take_of_length_le (by simp; omega), List.take_of_length_le (by simp; omega)]

/-- `io.BufferedReader(raw, 8)`, whose raw gives two bytes, then an exception. -/
def tornReader : BufS :=
  { raw := { data := [1, 2, 3, 4], pos := 0, rs := [.short 2, .raise "OSError" "x" none osErrorMro], ws := [], ss := [], excMro := [],
             cs := [], qs := [], flushRet := none, canRead := true, canWrite := false, canSeek := true, closed := false, closeFail := none, hooks := [], tick := 0, log := [] },
    ok := true, detached := false, rawNull := false, readable := true, writable := false, locked := false, absPos := 0, hasBuf := true,
    buffer := List.replicate 8 0, pos := 0, rawPos := 0, readEnd := -1, writePos := 0, writeEnd := 0, size := 8, rawExc := none,
    crashed := false, lockGen := 0, bufGen := 0, mask := 7, blocked := false, corrupt := false, allocLimit := 1000 }

/-- `tornReader` in its second raw read, with the lock held. -/
def tornIn (r : Raw) (p e a : Int) (b : List Nat) : BufS :=
  { tornReader with raw := r, locked := true, pos := p, readEnd := e, rawPos := e, absPos := a, buffer := b }

def tornRaw (p : Nat) (rs : List RStep) (k : Nat) (l : List RCall) : Raw :=
  { tornReader.raw with pos := p, rs := rs, tick := k, log := l }

theorem torn_fill1 (R : CH) (l : List RCall) :
    fillBuffer R (tornIn (tornRaw 0 [.short 2, .raise "OSError" "x" none osErrorMro] 1 l) 0 0 0 (List.replicate 8 0)) =
      (tornIn (tornRaw 2 [.raise "OSError" "x" none osErrorMro] 2 (l ++ [.readinto 8])) 0 2 2 [1, 2, 0, 0, 0, 0, 0, 0], .ok 2) := by
  rfl

theorem torn_fill2 (R : CH) (l : List RCall) (b : List Nat) :
    fillBuffer R (tornIn (tornRaw 2 [.raise "OSError" "x" none osErrorMro] 2 l) 2 2 2 b) =
      (tornIn (tornRaw 2 [] 3 (l ++ [.readinto 6])) 2 2 2 b, .error (.named "OSError" (errMsg "x" none))) := by
  rfl

/-- A pass of the refill loop whose answer is not enough. -/
theorem fill_pass (fuel : Nat) (rem r : Int) (out : List Nat) (R : CH) (s t : BufS) (h0 : 0 < rem) (h1 : s.readEnd < s.size)
    (hf : fillBuffer R s = (t, .ok r)) (hr : 0 < r) (hl : r < rem) (hb : t.hasBuf = true) :
    genericFill (fuel + 1) rem out R s =
      genericFill fuel (rem - r) (out ++ slice t.buffer t.pos.toNat r.toNat) R { t with pos := t.pos + r } := by
  conv => lhs; unfold genericFill
  simp only [bind_def, get_apply]
  rw [if_pos ⟨h0, h1⟩]
  have hbp : bufPtr t t.pos = none := by simp [bufPtr, hb]
  have hm : min r rem = r := by omega
  simp only [bind_def, hf]
  rw [if_neg (by omega)]
  simp only [bufCopy, bind_def, get_apply, hbp, nullAccess_none, mod, hm]
  rw [if_neg (by omega)]

theorem fill_fail (fuel : Nat) (rem : Int) (out : List Nat) (R : CH) (s t : BufS) (e : PyExc) (h0 : 0 < rem)
    (h1 : s.readEnd < s.size) (hf : fillBuffer R s = (t, .error e)) :
    genericFill (fuel + 1) rem out R s = (t, .error e) := by
  unfold genericFill
  simp only [bind_def, get_apply]
  rw [if_pos ⟨h0, h1⟩]
  simp only [bind_def, hf]

theorem torn_loop (R : CH) (l : List RCall) (fuel : Nat) :
    genericFill (fuel + 2) 4 [] R (tornIn (tornRaw 0 [.short 2, .raise "OSError" "x" none osErrorMro] 1 l) 0 0 0 (List.replicate 8 0)) =
      (tornIn (tornRaw 2 [] 3 (l ++ [.readinto 8] ++ [.readinto 6])) 2 2 2 [1, 2, 0, 0, 0, 0, 0, 0], .error (.named "OSError" (errMsg "x" none))) := by
  rw [fill_pass (fuel + 1) 4 2 [] R _ _ (by omega) (show (0 : Int) < 8 by omega) (torn_fill1 R l) (by omega) (by omega) rfl]
  exact fill_fail fuel _ _ R _ _ _ (by omega) (show (2 : Int) < 8 by omega) (torn_fill2 R (l ++ [.readinto 8]) _)

theorem no_blocks (fuel : Nat) (rem : Int) (out : List Nat) (R : CH) (s : BufS) (h0 : 0 < rem)
    (h : minusLastBlock s rem R s = (s, .ok 0)) : genericBlocks (fuel + 1) rem out R s = (s, .ok (rem, out, none)) := by
  unfold genericBlocks
  simp only [h0, gt_iff_lt, if_true, bind_def, get_apply, h, pure_apply]

theorem tail_run (rem : Int) (out : List Nat) (R : CH) (s : BufS) (h0 : 0 < rem)
    (h : minusLastBlock { s with readEnd := -1 } rem R { s with readEnd := -1 } = ({ s with readEnd := -1 }, .ok 0)) :
    genericTail rem out R s = genericFill (fuelOf { s with pos := 0, rawPos := 0, readEnd := 0 } + rem.toNat) rem out R
      { s with pos := 0, rawPos := 0, readEnd := 0 } := by
  unfold genericTail
  simp only [bind_def, get_apply, resetRead, mod]
  obtain ⟨g, hg⟩ : ∃ g, fuelOf { s with readEnd := -1 } + rem.toNat = g + 1 :=
    ⟨fuelOf { s with readEnd := -1 } + rem.toNat - 1, by omega⟩
  rw [hg, no_blocks g rem out R _ h0 h]
  rfl

theorem torn_tail (R : CH) :
    genericTail 4 [] R (tornIn (tornRaw 0 [.short 2, .raise "OSError" "x" none osErrorMro] 1 [.closed]) 0 (-1) 0 (List.replicate 8 0)) =
      (tornIn (tornRaw 2 [] 3 ([.closed] ++ [.readinto 8] ++ [.readinto 6])) 2 2 2 [1, 2, 0, 0, 0, 0, 0, 0], .error (.named "OSError" (errMsg "x" none))) := by
  rw [tail_run 4 [] R _ (by omega) rfl]
  exact torn_loop R [.closed] _

theorem torn_read (R : CH) :
    (match read 4 R tornReader with | (t, .error _) => some (here t) | _ => none) = some 2 := by
  have h0 := checkClosed_plain "read of closed file" R tornReader rfl rfl rfl rfl rfl
  rw [if_neg (by decide)] at h0
  have h1 : read 4 R tornReader = locked (readGeneric 4) R { tornReader with raw := (tornReader.raw.enter .closed).1 } :=
    ((read_spec.2.2.1 4 (by decide) R tornReader).2.2 rfl _ h0).trans (by show readRest 4 R _ = _; unfold readRest; rw [if_neg (by decide), if_neg (by decide)])
  have h2 : readGeneric 4 R { { tornReader with raw := (tornReader.raw.enter .closed).1 } with locked := true } =
      (tornIn (tornRaw 2 [] 3 ([.closed] ++ [.readinto 8] ++ [.readinto 6])) 2 2 2 [1, 2, 0, 0, 0, 0, 0, 0], .error (.named "OSError" (errMsg "x" none))) := by
    rw [generic_run 4 R _ rfl (by decide) (by decide) (by decide)]
    have h3 : ahead { { tornReader with raw := (tornReader.raw.enter .closed).1 } with locked := true } = 0 := by decide
    have h4 : aheadBytes { { tornReader with raw := (tornReader.raw.enter .closed).1 } with locked := true } = [] := by decide
    rw [h3, h4]
    exact torn_tail R
  rw [h1, locked_free _ R _ _ _ rfl h2 rfl rfl]
  exact congrArg some (by decide)

theorem reads_spec : ReadsOf read := by
  refine ⟨?_, ?_, ?_⟩
  · intro m R ns
    induction ns with
    | nil =>
      intro s t vs y hc _ h
      injection h with h1 h2; injection h2 with h2; subst h1; subst h2
      exact ⟨y, rfl, by simp, by simp [slice]⟩
    | cons n ns ih =>
      intro s t vs y hc hns h
      obtain ⟨h0, hm, ha⟩ := hns n (by simp)
      obtain ⟨u, ku, yu, hh⟩ := read_spec.2.2.2.2 m n R s y h0 hm (.inl ha) (.inl hc)
      unfold reads at h
      obtain ⟨s1, v, h1, h⟩ := bind_ok h
      obtain ⟨s2, ws, h2, h⟩ := bind_ok h
      injection h with h3 h4; injection h4 with h4; subst h3; subst h4
      rcases hh with ⟨v', e0, g, -⟩ | ⟨e, e0, -⟩
      · rw [e0] at h1
        injection h1 with h5 h6; injection h6 with h6; subst h5; subst h6
        obtain ⟨y2, l2, p2, b2⟩ := ih u s2 ws yu (ku.raw.closed.trans hc) (fun k hk => hns k (by simp [hk])) h2
        rw [ku.raw.data] at b2
        have hg : here u = here s + v'.bytesOf.length ∧ v'.bytesOf = slice s.raw.data (here s) v'.bytesOf.length := by
          rcases g with ⟨d, rfl, g1, g2, -⟩ | ⟨rfl, g1, -⟩
          · exact ⟨g2, g1⟩
          · exact ⟨by simpa [Val.bytesOf, Val.none] using g1, by simp [Val.bytesOf, Val.none, slice]⟩
        rw [hg.1] at p2 b2
        refine ⟨y2, by simp [l2], by simp only [List.flatMap_cons, List.length_append]; omega, ?_⟩
        simp only [List.flatMap_cons, List.length_append]
        rw [← slice_append, ← hg.2, ← b2]
      · rw [e0] at h1; injection h1 with _ h6; cases h6
  · intro m n R s y hc hrs h0 hm ha
    obtain ⟨u, ku, yu, hh⟩ := read_spec.2.2.2.2 m n R s y h0 hm (.inl ha) (.inl hc)
    have nodry : ∀ p, Dry s.raw p → s.raw.data.length ≤ p := by
      intro p h; rcases h with h | h | h
      · rw [hrs] at h; cases h
      · rw [hrs] at h; cases h
      · exact h
    rcases hh with ⟨v, e0, g, hd⟩ | ⟨e, -, he⟩
    · rcases g with ⟨d, rfl, g1, g2, g3⟩ | ⟨-, -, -, g⟩
      · have hd' : d = slice s.raw.data (here s) n.toNat := by
          by_cases hx : (d.length : Int) < n
          · have := nodry _ (hd hx)
            rw [← slice_to_end s.raw.data (here s) n.toNat d.length this (by omega)]; exact g1
          · have : d.length = n.toNat := by omega
            rw [← this]; exact g1
        exact ⟨u, yu, by rw [e0, hd'], by rw [g2, ← hd']⟩
      · rw [hrs] at g; cases g
    · exfalso
      rcases he with ⟨h, -⟩ | ⟨_, _, _, _, h, -⟩ | ⟨-, h | ⟨_, h, -⟩⟩ | ⟨_, _, h, -⟩
      · rw [hc] at h; cases h
      all_goals (rw [hrs] at h; cases h)
  · refine ⟨8, 4, tornReader, ⟨rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, by decide, by decide, by decide, .inr (by decide), ?_, rfl⟩, .inl rfl⟩,
      rfl, by decide, by decide, by decide, torn_read⟩
    intro x hx
    simp only [tornReader, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> trivial

end BC2

end PyLean.PyIO
