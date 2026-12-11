import PyLean.PyIO.FileIOSpec

/-!
`FileIO.readall` (`Lib/_pyio.py:1707-1751`) and `FileIO.read` (:1685-1705), end to end.
-/

namespace PyLean.PyIO.FIO

open PyLean

set_option linter.unusedSimpArgs false

/-- The buffer size of :1720-1735, with the `os.lseek` call it makes: `DEFAULT_BUFFER_SIZE`
when `_stat_atopen` is `None` or its size is not positive; otherwise `st_size + 1`, and
for a file above 64 KiB `st_size - pos + 1` when `os.lseek(fd, 0, SEEK_CUR)` answers a
position `pos <= st_size`; an `OSError` from it keeps `st_size + 1`, any other exception
propagates. -/
def bufsizeSpec (env : Env) (fd : Int) : Option Stat → List Ev × R Int
  | none => ([], .ok 131072)
  | some st =>
    if st.size ≤ 0 then ([], .ok 131072)
    else if st.size ≤ 65536 then ([], .ok (st.size + 1))
    else
      ([.lseek fd (.int 0) (.int 1)],
        match env.lseek fd (.int 0) (.int 1) with
        | .ok pos => .ok (if pos ≤ st.size then st.size - pos + 1 else st.size + 1)
        | .error e => match e.kind with
          | .other => .error e
          | _ => .ok (st.size + 1))

/-- `readall()`, for every state, every `os.lseek` and every sequence of `os.readinto`
answers (`ans`, the bytes each call stores; past its end `os.readinto` stores nothing,
end of file):
* closed raises the closed `ValueError`, then not readable
  `UnsupportedOperation('File not open for reading')`, then a missing `_stat_atopen`
  `AttributeError`, with no call;
* the buffer size is `bufsizeSpec` (its `os.lseek` exception, other than `OSError`,
  propagates);
* the loop (`readLoop`) calls `os.readinto` on the unfilled tail of the buffer until a
  call stores nothing or raises; a `BlockingIOError` answers `None` when nothing was read
  and the bytes read so far otherwise; any other exception propagates; at end of file the
  bytes read are answered;
* the `AssertionError` of :1748-1749 never fires (the equation has no such branch: the
  loop keeps `bytes_read < len(result)`), and every view passed to `os.readinto` has
  length at least 1;
* (the design note of :1723-1726) for a file whose `st_size` is the length `n > 0` of
  its remaining contents `D` (position 0 for a file above 64 KiB), an `os.readinto` that
  stores `D` at once makes exactly two calls, with views `n + 1` and `1`, and answers
  `D`. -/
def ReadallSpec : Prop :=
  (∀ (env : Env) (s : FS) (ans : List (R (List Nat))),
    readall env s ans =
      if s.closed then ([], .error ⟨"ValueError", "I/O operation on closed file.", .other⟩)
      else if ¬ s.readable then
        ([], .error ⟨"UnsupportedOperation", "File not open for reading", .os none⟩)
      else match s.stat with
        | none => ([], .error ⟨"AttributeError", "'FileIO' object has no attribute '_stat_atopen'", .other⟩)
        | some st =>
          match bufsizeSpec env s.fd st with
          | (l, .error e) => (l, .error e)
          | (l, .ok bs) =>
            match readLoop s.fd ans [] bs with
            | (l2, acc, _, none) => (l ++ l2, .ok (.val acc))
            | (l2, acc, _, some e) => match e.kind with
              | .blocking _ => (l ++ l2, .ok (if acc = [] then .none else .val acc))
              | _ => (l ++ l2, .error e)) ∧
  (∀ (env : Env) (s : FS) (ans : List (R (List Nat))) fd n,
    Ev.readinto fd n ∈ (readall env s ans).1 → 1 ≤ n) ∧
  (∀ (env : Env) (s : FS) (st : Stat) (D : List Nat),
    s.closed = false → s.readable = true → s.stat = some (some st) → st.size = D.length →
    0 < D.length → (65536 < D.length → env.lseek s.fd (.int 0) (.int 1) = .ok 0) →
    readall env s [.ok D] =
      ((if 65536 < D.length then [Ev.lseek s.fd (.int 0) (.int 1)] else []) ++
        [.readinto s.fd (D.length + 1), .readinto s.fd 1], .ok (.val D)))

/-- The loop keeps `bytes_read < len(result)`: every view is non-empty and the loop
ends with room left. -/
theorem readLoop_inv (fd : Int) (ans : List (R (List Nat))) (acc : List Nat) (len : Int)
    (h : (acc.length : Int) < len) :
    let r := readLoop fd ans acc len
    ((r.2.1.length : Int) < r.2.2.1) ∧ (∀ n, Ev.readinto fd n ∈ r.1 → 1 ≤ n) ∧
    (∀ fd' n, Ev.readinto fd' n ∈ r.1 → fd' = fd) ∧ (∀ ev ∈ r.1, ∃ n, ev = Ev.readinto fd n) := by
  induction ans generalizing acc len with
  | nil =>
    simp only [readLoop]
    refine ⟨h, ?_, ?_, ?_⟩
    · intro n hn; simp at hn; omega
    · intro fd' n hn; simp at hn; exact hn.1
    · intro ev hev; simp at hev; exact ⟨_, hev⟩
  | cons a rest ih =>
    simp only [readLoop]
    cases a with
    | error e =>
      refine ⟨h, ?_, ?_, ?_⟩
      · intro n hn; simp at hn; omega
      · intro fd' n hn; simp at hn; exact hn.1
      · intro ev hev; simp at hev; exact ⟨_, hev⟩
    | ok d =>
      simp only []
      by_cases hd : (d.take (len - acc.length).toNat).length = 0
      · simp only [hd, ite_true]
        refine ⟨h, ?_, ?_, ?_⟩
        · intro n hn; simp at hn; omega
        · intro fd' n hn; simp at hn; exact hn.1
        · intro ev hev; simp at hev; exact ⟨_, hev⟩
      · simp only [hd, ite_false]
        have hlen : ((acc ++ d.take (len - acc.length).toNat).length : Int) ≤ len := by
          simp only [List.length_append, List.length_take]
          omega
        have hnext : ((acc ++ d.take (len - acc.length).toNat).length : Int) <
            (if ((acc ++ d.take (len - acc.length).toNat).length : Int) ≥ len
             then newBuffersize (acc ++ d.take (len - acc.length).toNat).length else len) := by
          split
          · have := newBuffersizeSpec_proven (acc ++ d.take (len - acc.length).toNat).length (by omega)
            rw [this]; omega
          · omega
        obtain ⟨h1, h2, h3, h4⟩ := ih _ _ hnext
        refine ⟨h1, ?_, ?_, ?_⟩
        · intro n hn
          simp only [List.mem_cons] at hn
          rcases hn with hn | hn
          · simp at hn; omega
          · exact h2 n hn
        · intro fd' n hn
          simp only [List.mem_cons] at hn
          rcases hn with hn | hn
          · simp at hn; exact hn.1
          · exact h3 fd' n hn
        · intro ev hev
          simp only [List.mem_cons] at hev
          rcases hev with hev | hev
          · exact ⟨_, hev⟩
          · exact h4 ev hev

theorem bufsize_eq (env : Env) (fd : Int) (st : Option Stat) :
    allocSize env fd st = bufsizeSpec env fd st := by
  cases st with
  | none => rfl
  | some st =>
    simp only [allocSize, bufsizeSpec, ioDefaultBufferSize]
    by_cases h0 : st.size ≤ 0
    · simp [h0]
    · simp only [h0, ite_false]
      by_cases h1 : st.size ≤ 65536
      · have : ¬ st.size > 65536 := by omega
        simp [h1, this]
      · have : st.size > 65536 := by omega
        simp only [h1, this, ite_false, ite_true]
        cases env.lseek fd (.int 0) (.int 1) with
        | ok p => simp [ge_iff_le]
        | error e => rcases e with ⟨c, m, k⟩; cases k <;> rfl

theorem bufsize_pos (env : Env) (fd : Int) (st : Option Stat) (bs : Int)
    (h : (bufsizeSpec env fd st).2 = .ok bs) : 0 < bs := by
  cases st with
  | none => simp [bufsizeSpec] at h; omega
  | some st =>
    simp only [bufsizeSpec] at h
    split at h
    · simp at h; omega
    · split at h
      · simp at h; omega
      · split at h
        · simp at h; split at h <;> omega
        · split at h
          · simp at h
          · simp at h; omega

theorem readall_eq (env : Env) (s : FS) (ans : List (R (List Nat))) :
    readall env s ans =
      if s.closed then ([], .error ⟨"ValueError", "I/O operation on closed file.", .other⟩)
      else if ¬ s.readable then
        ([], .error ⟨"UnsupportedOperation", "File not open for reading", .os none⟩)
      else match s.stat with
        | none => ([], .error ⟨"AttributeError", "'FileIO' object has no attribute '_stat_atopen'", .other⟩)
        | some st =>
          match bufsizeSpec env s.fd st with
          | (l, .error e) => (l, .error e)
          | (l, .ok bs) =>
            match readLoop s.fd ans [] bs with
            | (l2, acc, _, none) => (l ++ l2, .ok (.val acc))
            | (l2, acc, _, some e) => match e.kind with
              | .blocking _ => (l ++ l2, .ok (if acc = [] then .none else .val acc))
              | _ => (l ++ l2, .error e) := by
  unfold readall checkClosed checkReadable closedErr vErr unsupErr statMissing attrErr
  cases s.closed
  · cases s.readable
    · rfl
    · simp only [Bool.false_eq_true, ite_false, Bool.not_true, not_true_eq_false]
      cases hst : s.stat with
      | none => rfl
      | some st =>
        simp only []
        rw [bufsize_eq env s.fd st]
        rcases hb : bufsizeSpec env s.fd st with ⟨l, e | bs⟩
        · rfl
        · simp only []
          have hpos := bufsize_pos env s.fd st bs (by rw [hb])
          have hinv := (readLoop_inv s.fd ans [] bs (by simpa using hpos)).1
          rcases hr : readLoop s.fd ans [] bs with ⟨l2, acc, len, stop⟩
          rw [hr] at hinv
          simp only [] at hinv
          have hlt : ¬ len - (acc.length : Int) < 1 := by omega
          cases stop with
          | none => simp [hlt]
          | some e =>
            rcases e with ⟨c, m, k⟩
            cases k <;> simp [OErr.isBlocking, hlt] <;> cases acc <;> simp
  · rfl

theorem readallSpec_proven : ReadallSpec := by
  refine ⟨readall_eq, ?_, ?_⟩
  · intro env s ans fd n h
    rw [readall_eq] at h
    split at h
    · simp at h
    split at h
    · simp at h
    split at h
    · simp at h
    rename_i st _
    split at h
    · rename_i l e hb
      have : ∀ ev ∈ l, ∃ p w, ev = Ev.lseek s.fd p w := by
        have hl : l = (bufsizeSpec env s.fd st).1 := by rw [hb]
        subst hl
        cases st with
        | none => simp [bufsizeSpec]
        | some st =>
          simp only [bufsizeSpec]
          split
          · simp
          · split
            · simp
            · intro ev hev; simp at hev; exact ⟨_, _, hev⟩
      obtain ⟨p, w, hpw⟩ := this _ h
      cases hpw
    · rename_i l bs hb
      have hl : ∀ ev ∈ l, ∃ p w, ev = Ev.lseek s.fd p w := by
        have hl : l = (bufsizeSpec env s.fd st).1 := by rw [hb]
        subst hl
        cases st with
        | none => simp [bufsizeSpec]
        | some st =>
          simp only [bufsizeSpec]
          split
          · simp
          · split
            · simp
            · intro ev hev; simp at hev; exact ⟨_, _, hev⟩
      have hpos := bufsize_pos env s.fd st bs (by rw [hb])
      have hinv := readLoop_inv s.fd ans [] bs (by simpa using hpos)
      rcases hr : readLoop s.fd ans [] bs with ⟨l2, acc, len, stop⟩
      rw [hr] at hinv h
      simp only [] at hinv h
      have key : Ev.readinto fd n ∈ l ++ l2 := by
        revert h; split <;> (try split) <;> simp_all
      rcases List.mem_append.mp key with hk | hk
      · obtain ⟨p, w, hpw⟩ := hl _ hk
        cases hpw
      · have := hinv.2.2.1 fd n hk
        subst this
        exact hinv.2.1 n hk
  · intro env s st D hc hr hst hsz hpos hls
    rw [readall_eq]
    simp only [hc, hr, hst, Bool.false_eq_true, ite_false, not_true_eq_false]
    have hbs : bufsizeSpec env s.fd (some st) =
        ((if 65536 < D.length then [Ev.lseek s.fd (.int 0) (.int 1)] else []), .ok (D.length + 1)) := by
      simp only [bufsizeSpec, hsz]
      have h0 : ¬ (D.length : Int) ≤ 0 := by omega
      simp only [h0, ite_false]
      by_cases hb : 65536 < D.length
      · have h1 : ¬ (D.length : Int) ≤ 65536 := by omega
        simp only [h1, ite_false, hls hb, hb, ite_true]
        simp
      · have h1 : (D.length : Int) ≤ 65536 := by omega
        simp [h1, hb]
    rw [hbs]
    simp only []
    have hne : D ≠ [] := by intro h; subst h; simp at hpos
    have ht : (D.take (((D.length : Int) + 1 - (([] : List Nat).length : Int)).toNat)) = D := by
      apply List.take_of_length_le; simp
    simp only [readLoop, ht]
    have hl0 : ¬ D.length = 0 := by omega
    have hge : ¬ ((([] : List Nat) ++ D).length : Int) ≥ (D.length : Int) + 1 := by simp; omega
    simp only [hl0, ite_false, List.nil_append, hge]
    simp only [List.nil_append, ge_iff_le] at hge
    simp [hge]
    omega

end PyLean.PyIO.FIO
