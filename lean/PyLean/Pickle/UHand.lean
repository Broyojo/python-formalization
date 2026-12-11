import PyLean.Pickle.UFrame

/-!
Opcode handlers of `_Unpickler` (`Lib/pickle.py`, 3.15.2) over a user file and user
callbacks: for every file, callback and state, the exact outcome, in terms of what
`_Unframer.read`/`readline` (`UFrame.lean`) and the callbacks answer.
-/

namespace PyLean.Pickle.U

open PyLean PyLean.Pickle

/-! ## What the reads leave alone -/

/-- `t` differs from `s` at most in the file log and the frame. -/
def Same (s t : US) : Prop := { t with log := s.log, frame := s.frame } = s

def RSame {α : Type} (s : US) : EStateM.Result PyExc US α → Prop
  | .ok _ t => Same s t
  | .error _ t => Same s t

theorem Same.refl (s : US) : Same s s := rfl

theorem Same.trans {s t u : US} (h1 : Same s t) (h2 : Same t u) : Same s u := by
  unfold Same at *
  rw [← h1]
  conv => rhs; rw [← h2]

theorem Same.lists {s t : US} (h : Same s t) : t.lists = s.lists := by rw [← h]
theorem Same.sid {s t : US} (h : Same s t) : t.sid = s.sid := by rw [← h]
theorem Same.aid {s t : US} (h : Same s t) : t.aid = s.aid := by rw [← h]
theorem Same.memo {s t : US} (h : Same s t) : t.memo = s.memo := by rw [← h]
theorem Same.fresh {s t : US} (h : Same s t) : t.fresh = s.fresh := by rw [← h]
theorem Same.buf {s t : US} (h : Same s t) : t.buf = s.buf := by rw [← h]

theorem RSame.pre {α : Type} {s s' : US} {r : EStateM.Result PyExc US α} (h : Same s s') (hr : RSame s' r) :
    RSame s r := by
  cases r <;> exact Same.trans h hr

theorem fileRead_same (F : File) (n : Nat) (s : US) : RSame s (fileRead F n s) := by
  unfold fileRead; split <;> exact Same.refl _

theorem fileReadline_same (F : File) (s : US) : RSame s (fileReadline F s) := by
  unfold fileReadline; split <;> exact Same.refl _

theorem growSteps_same (rd : Nat → UM Bytes) (hrd : ∀ n s, RSame s (rd n s)) (size : Nat) :
    ∀ (m k : Nat) (acc : Bytes) (s : US), size - tot size k = m → RSame s (growSteps rd size k acc s) := by
  intro m
  induction m using Nat.strongRecOn with
  | _ m ih =>
    intro k acc s hm
    rw [growSteps]
    have h1 := hrd (req size k) s
    rcases hr : rd (req size k) s with ⟨d, s'⟩ | ⟨e, s'⟩
    · rw [hr] at h1
      simp only
      split
      · rename_i h
        have := tot_lt_succ h.1
        have h2 := ih (size - tot size (k + 1)) (by omega) (k + 1) (acc ++ d) s' rfl
        revert h2
        rcases growSteps rd size (k + 1) (acc ++ d) s' with ⟨x, t⟩ | ⟨x, t⟩ <;> exact fun h2 => Same.trans h1 h2
      · exact h1
    · rw [hr] at h1; exact h1

theorem uRead_same (F : File) (n : Nat) (s : US) : RSame s (uRead F n s) := by
  rw [uRead_eq, readSpec]
  rcases s with ⟨log, frame, buf, lists, sid, mt, memo, fresh, cbl, aid, proto, mods, ec, ir, fx⟩
  cases frame with
  | none => exact growSteps_same _ (fileRead_same F) n _ 0 [] _ rfl
  | some fr =>
    obtain ⟨f, fp⟩ := fr
    simp only
    split
    · exact RSame.pre (by rfl) (fileRead_same F n _)
    · split <;> exact Same.refl _

theorem uReadline_same (F : File) (s : US) : RSame s (uReadline F s) := by
  rw [readlineSpec_proven.1, readlineSpec]
  rcases s with ⟨log, frame, buf, lists, sid, mt, memo, fresh, cbl, aid, proto, mods, ec, ir, fx⟩
  cases frame with
  | none => exact fileReadline_same F _
  | some fr =>
    obtain ⟨f, fp⟩ := fr
    simp only
    split
    · exact RSame.pre (by rfl) (fileReadline_same F _)
    · split <;> exact Same.refl _

theorem ok_same {α : Type} {m : US → EStateM.Result PyExc US α} {s t : US} {a : α}
    (hs : RSame s (m s)) (h : m s = .ok a t) : Same s t := by rw [h] at hs; exact hs

theorem err_same {α : Type} {m : US → EStateM.Result PyExc US α} {s t : US} {e : PyExc}
    (hs : RSame s (m s)) (h : m s = .error e t) : Same s t := by rw [h] at hs; exact hs

/-! ## Lists by identity -/

theorem lookup_setList_self (i : Nat) (l : List UV) :
    ∀ (ls : List (Nat × List UV)) (x : List UV), ls.lookup i = some x → (setList i l ls).lookup i = some l
  | [], _, h => by simp at h
  | (j, y) :: r, x, h => by
    by_cases hj : j = i
    · subst hj; simp [setList, List.lookup]
    · have hji : (i == j) = false := by simp; omega
      simp only [List.lookup, hji] at h
      simp only [setList, List.map, if_neg hj, List.lookup, hji]
      exact lookup_setList_self i l r x h

theorem list_setList_self {s : US} {v : UV} {r : List UV} (h : s.list s.sid = v :: r) (l : List UV) :
    ((setList s.sid l s.lists).lookup s.sid).getD [] = l := by
  unfold US.list at h
  cases hl : s.lists.lookup s.sid with
  | none => rw [hl] at h; simp at h
  | some x => rw [lookup_setList_self _ _ _ x hl]; rfl

/-- `s` with `v` appended to the list `self.append` is bound to in `s`, the rest from `t`. -/
def pushed (s : US) (v : UV) (t : US) : US := { t with lists := setList s.aid (v :: s.list s.aid) s.lists }

theorem push_after {s t : US} (h : Same s t) (v : UV) : push v t = .ok () (pushed s v t) := by
  simp only [push, pushTo, run_bind, run_get, run_modify, pushed, US.list, h.lists, h.aid]

/-! ## Read helpers -/

/-- **`self.read(1)[0]`**: the first byte, `IndexError` on an empty answer. -/
def read1Spec (F : File) (s : US) : EStateM.Result PyExc US Nat :=
  match uRead F 1 s with
  | .error e s1 => .error e s1
  | .ok [] s1 => .error (.indexError "index out of range") s1
  | .ok (b :: _) s1 => .ok b.toNat s1

theorem uRead1_eq (F : File) (s : US) : uRead1 F s = read1Spec F s := by
  unfold uRead1 read1Spec
  rw [run_bind]
  rcases uRead F 1 s with ⟨d, s1⟩ | ⟨e, s1⟩
  · cases d <;> rfl
  · rfl

/-- `struct.unpack` of a `k`-byte format over `self.read(k)`. -/
def unpackSpec (F : File) (k : Nat) (s : US) : EStateM.Result PyExc US Bytes :=
  match uRead F k s with
  | .error e s1 => .error e s1
  | .ok d s1 => if d.length = k then .ok d s1 else .error (structError s!"unpack requires a buffer of {k} bytes") s1

theorem uUnpack_eq (F : File) (k : Nat) (s : US) : uUnpack F k s = unpackSpec F k s := by
  unfold uUnpack unpackSpec
  rw [run_bind]
  rcases uRead F k s with ⟨d, s1⟩ | ⟨e, s1⟩
  · simp only; split <;> rfl
  · rfl

theorem leNat_lt_pow (b : Bytes) : leNat b < 256 ^ b.length := by
  induction b with
  | nil => simp [leNat]
  | cons x r ih =>
    simp only [leNat, List.length_cons, Nat.pow_succ]
    have := x.toNat_lt
    have h1 : 256 * (leNat r + 1) ≤ 256 * 256 ^ r.length := Nat.mul_le_mul_left 256 ih
    have h2 : 256 ^ r.length * 256 = 256 * 256 ^ r.length := Nat.mul_comm _ _
    omega

/-! ## Counted bytes and floats -/

/-- **`load_binbytes`** (`Lib/pickle.py:1483-1488`): `unpack('<I', self.read(4))`, then
`self.read(n)` pushed as it came back, however short (a short answer is not checked here;
the next opcode read sees the end). The `> maxsize` test cannot fire for 4 bytes. Every
exception of the reads propagates with the file log and frame it left. -/
def LoadBinbytesSpec : Prop :=
  ∀ (F : File) (s : US), uLoadBinbytes F s =
    match uRead F 4 s with
    | .error e s1 => .error e s1
    | .ok d s1 =>
      if d.length ≠ 4 then .error (structError "unpack requires a buffer of 4 bytes") s1
      else match uRead F (leNat d) s1 with
        | .error e s2 => .error e s2
        | .ok p s2 => .ok () (pushed s (.bytes p) s2)

theorem loadBinbytesSpec_proven : LoadBinbytesSpec := by
  intro F s
  unfold uLoadBinbytes
  rw [run_bind, uUnpack_eq, unpackSpec]
  have hs1 := uRead_same F 4 s
  rcases h1 : uRead F 4 s with ⟨d, s1⟩ | ⟨e, s1⟩
  · have hS1 := ok_same hs1 h1
    simp only
    by_cases hl : d.length = 4
    · have hlt := leNat_lt_pow d
      rw [hl] at hlt
      rw [if_pos hl, if_neg (by simpa using hl)]
      simp only
      rw [if_neg (by unfold ssizeMaxN; omega), run_bind]
      have hs2 := uRead_same F (leNat d) s1
      rcases h2 : uRead F (leNat d) s1 with ⟨p, s2⟩ | ⟨e, s2⟩
      · exact push_after (hS1.trans (ok_same hs2 h2)) _
      · rfl
    · rw [if_neg hl, if_pos (by simpa using hl)]; rfl
  · rfl

/-- **`load_short_binbytes`** (`Lib/pickle.py:1558-1560`): `self.read(1)[0]`, then
`self.read(n)` pushed as it came back. -/
def LoadShortBinbytesSpec : Prop :=
  ∀ (F : File) (s : US), uLoadShortBinbytes F s =
    match uRead F 1 s with
    | .error e s1 => .error e s1
    | .ok [] s1 => .error (.indexError "index out of range") s1
    | .ok (b :: _) s1 =>
      match uRead F b.toNat s1 with
      | .error e s2 => .error e s2
      | .ok p s2 => .ok () (pushed s (.bytes p) s2)

theorem loadShortBinbytesSpec_proven : LoadShortBinbytesSpec := by
  intro F s
  unfold uLoadShortBinbytes
  rw [run_bind, uRead1_eq, read1Spec]
  have hs1 := uRead_same F 1 s
  rcases h1 : uRead F 1 s with ⟨d, s1⟩ | ⟨e, s1⟩
  · have hS1 := ok_same hs1 h1
    cases d with
    | nil => rfl
    | cons b r =>
      simp only
      rw [run_bind]
      have hs2 := uRead_same F b.toNat s1
      rcases h2 : uRead F b.toNat s1 with ⟨p, s2⟩ | ⟨e, s2⟩
      · exact push_after (hS1.trans (ok_same hs2 h2)) _
      · rfl
  · rfl

/-- **`load_binbytes8`** (`Lib/pickle.py:1511-1516`): `unpack('<Q', self.read(8))`; above
`sys.maxsize` (any 8 bytes with the top bit set) `UnpicklingError`; else `self.read(n)`
pushed as it came back. -/
def LoadBinbytes8Spec : Prop :=
  ∀ (F : File) (s : US), uLoadBinbytes8 F s =
    match uRead F 8 s with
    | .error e s1 => .error e s1
    | .ok d s1 =>
      if d.length ≠ 8 then .error (structError "unpack requires a buffer of 8 bytes") s1
      else if leNat d > 9223372036854775807 then
        .error (unpicklingError "BINBYTES8 exceeds system's maximum size of 9223372036854775807 bytes") s1
      else match uRead F (leNat d) s1 with
        | .error e s2 => .error e s2
        | .ok p s2 => .ok () (pushed s (.bytes p) s2)

theorem loadBinbytes8Spec_proven : LoadBinbytes8Spec := by
  intro F s
  unfold uLoadBinbytes8
  rw [run_bind, uUnpack_eq, unpackSpec]
  have hs1 := uRead_same F 8 s
  rcases h1 : uRead F 8 s with ⟨d, s1⟩ | ⟨e, s1⟩
  · have hS1 := ok_same hs1 h1
    simp only
    by_cases hl : d.length = 8
    · rw [if_pos hl, if_neg (by simpa using hl)]
      simp only
      by_cases hm : leNat d > 9223372036854775807
      · rw [if_pos (by unfold ssizeMaxN; omega), if_pos hm]; rfl
      · rw [if_neg (by unfold ssizeMaxN; omega), if_neg hm, run_bind]
        have hs2 := uRead_same F (leNat d) s1
        rcases h2 : uRead F (leNat d) s1 with ⟨p, s2⟩ | ⟨e, s2⟩
        · exact push_after (hS1.trans (ok_same hs2 h2)) _
        · rfl
    · rw [if_neg hl, if_pos (by simpa using hl)]; rfl
  · rfl

/-- **`load_binfloat`** (`Lib/pickle.py:1451-1452`): `unpack('>d', self.read(8))[0]`, the
float whose binary64 bits are the 8 bytes read big-endian (NaN payloads kept). -/
def LoadBinfloatSpec : Prop :=
  ∀ (F : File) (s : US), uLoadBinfloat F s =
    match uRead F 8 s with
    | .error e s1 => .error e s1
    | .ok d s1 =>
      if d.length ≠ 8 then .error (structError "unpack requires a buffer of 8 bytes") s1
      else .ok () (pushed s (.float (leNat d.reverse)) s1)

theorem loadBinfloatSpec_proven : LoadBinfloatSpec := by
  intro F s
  unfold uLoadBinfloat
  rw [run_bind, uUnpack_eq, unpackSpec]
  have hs1 := uRead_same F 8 s
  rcases h1 : uRead F 8 s with ⟨d, s1⟩ | ⟨e, s1⟩
  · have hS1 := ok_same hs1 h1
    simp only
    by_cases hl : d.length = 8
    · rw [if_pos hl, if_neg (by simpa using hl)]
      exact push_after hS1 _
    · rw [if_neg hl, if_pos (by simpa using hl)]; rfl
  · rfl

/-! ## Memo -/

theorem beq_int_false {a b : Int} (h : ¬ a = b) : (a == b) = false := by simp [h]

theorem lookup_map_set (i j : Int) (v : UV) : ∀ m : List (Int × UV),
    (m.map (fun p => if p.1 == i then (i, v) else p)).lookup j =
      if j = i then (if m.any (·.1 == i) then some v else none) else m.lookup j
  | [] => by simp
  | (k, w) :: r => by
    have ih := lookup_map_set i j v r
    simp only [List.map_cons, List.any_cons]
    by_cases hk : k = i
    · subst hk
      simp only [beq_self_eq_true, if_true, Bool.true_or, List.lookup_cons]
      by_cases hj : j = k
      · subst hj; simp
      · rw [beq_int_false hj, if_neg hj, ih, if_neg hj]
    · simp only [beq_int_false hk, Bool.false_or, List.lookup_cons]
      by_cases hj : j = k
      · subst hj; simp [hk]
      · simp only [if_false, Bool.false_eq_true]
        rw [List.lookup_cons, beq_int_false hj, ih]

theorem lookup_append_single (i j : Int) (v : UV) : ∀ m : List (Int × UV),
    (m ++ [(i, v)]).lookup j = match m.lookup j with
      | some w => some w
      | none => if j = i then some v else none
  | [] => by
    by_cases hj : j = i
    · subst hj; simp
    · simp [List.lookup_cons, beq_int_false hj, hj]
  | (k, w) :: r => by
    have ih := lookup_append_single i j v r
    simp only [List.cons_append, List.lookup_cons]
    by_cases hjk : j = k
    · subst hjk; simp
    · rw [beq_int_false hjk, ih]

theorem lookup_none_of_not_any (i : Int) : ∀ m : List (Int × UV),
    ¬ (m.any (·.1 == i)) = true → m.lookup i = none
  | [] => fun _ => rfl
  | (k, w) :: r => fun h => by
    have ih := lookup_none_of_not_any i r
    simp only [List.any_cons, Bool.or_eq_true, not_or] at h
    have hk : ¬ i = k := fun e => h.1 (by simp [e])
    rw [List.lookup_cons, beq_int_false hk]
    exact ih h.2

/-- `memoSet` is a dict store: the key gets the value and every other key keeps its own. -/
theorem memoSet_lookup (i j : Int) (v : UV) (m : List (Int × UV)) :
    (memoSet i v m).lookup j = if j = i then some v else m.lookup j := by
  unfold memoSet
  split
  · rename_i hany
    rw [lookup_map_set]
    by_cases hj : j = i
    · simp [hj, hany]
    · simp [hj]
  · rename_i hany
    rw [lookup_append_single]
    by_cases hj : j = i
    · subst hj; rw [lookup_none_of_not_any j m hany]
    · simp only [if_neg hj]; cases m.lookup j <;> rfl

/-- **`load_get`** (`Lib/pickle.py:1750-1756`): `int(self.readline()[:-1])` (the last byte
is dropped whatever it is; `int`'s `ValueError` propagates), then the memo value pushed, or
`UnpicklingError` naming the index. -/
def LoadGetSpec : Prop :=
  ∀ (F : File) (s : US), uLoadGet F s =
    match uReadline F s with
    | .error e s1 => .error e s1
    | .ok line s1 =>
      match pyIntOfBytes line.dropLast with
      | .error e => .error e s1
      | .ok i =>
        match s.memo.lookup i with
        | some v => .ok () (pushed s v s1)
        | none => .error (unpicklingError s!"Memo value not found at index {i}") s1

theorem loadGetSpec_proven : LoadGetSpec := by
  intro F s
  unfold uLoadGet
  rw [run_bind]
  have hs1 := uReadline_same F s
  rcases h1 : uReadline F s with ⟨d, s1⟩ | ⟨e, s1⟩
  · have hS1 := ok_same hs1 h1
    simp only
    rw [run_bind]
    cases hi : pyIntOfBytes d.dropLast with
    | error e => rfl
    | ok i =>
      simp only [liftPy, run_pure]
      rw [run_bind, run_get]
      simp only
      rw [hS1.memo]
      cases s.memo.lookup i with
      | some v => exact push_after hS1 v
      | none => rfl
  · rfl

/-- **`load_put`** (`Lib/pickle.py:1777-1781`): `int(self.readline()[:-1])`, `ValueError`
when negative, then `self.memo[i] = self.stack[-1]` (`IndexError` on an empty stack; the
store is a dict store, `memoSet_lookup`). -/
def LoadPutSpec : Prop :=
  (∀ (F : File) (s : US), uLoadPut F s =
    match uReadline F s with
    | .error e s1 => .error e s1
    | .ok line s1 =>
      match pyIntOfBytes line.dropLast with
      | .error e => .error e s1
      | .ok i =>
        if i < 0 then .error (.valueError "negative PUT argument") s1
        else match s.stack with
          | [] => .error (.indexError "list index out of range") s1
          | v :: _ => .ok () { s1 with memo := memoSet i v s.memo }) ∧
  (∀ (i j : Int) (v : UV) (m : List (Int × UV)), (memoSet i v m).lookup j = if j = i then some v else m.lookup j)

theorem topOf_after {s t : US} (h : Same s t) :
    topOf t.sid t = match s.stack with
      | [] => .error (.indexError "list index out of range") t
      | v :: _ => .ok v t := by
  have hl := h.lists
  have hsid := h.sid
  unfold topOf
  rw [run_bind, run_get]
  simp only [US.stack, US.list, hl, hsid]
  generalize (List.lookup s.sid s.lists).getD [] = l
  cases l <;> rfl

theorem loadPutSpec_proven : LoadPutSpec := by
  refine ⟨fun F s => ?_, memoSet_lookup⟩
  unfold uLoadPut
  rw [run_bind]
  have hs1 := uReadline_same F s
  rcases h1 : uReadline F s with ⟨d, s1⟩ | ⟨e, s1⟩
  · have hS1 := ok_same hs1 h1
    simp only
    rw [run_bind]
    cases hi : pyIntOfBytes d.dropLast with
    | error e => rfl
    | ok i =>
      simp only [liftPy, run_pure]
      split
      · rfl
      · rw [run_bind, run_get]
        simp only
        rw [run_bind, topOf_after hS1]
        cases s.stack with
        | nil => rfl
        | cons v r =>
          simp only [run_modify]
          rw [hS1.memo]
  · rfl

/-- **`load_binput`** (`Lib/pickle.py:1784-1788`): `self.read(1)[0]` (the `i < 0` test
cannot fire), then `self.memo[i] = self.stack[-1]`. -/
def LoadBinputSpec : Prop :=
  ∀ (F : File) (s : US), uLoadBinput F s =
    match uRead F 1 s with
    | .error e s1 => .error e s1
    | .ok [] s1 => .error (.indexError "index out of range") s1
    | .ok (b :: _) s1 =>
      match s.stack with
      | [] => .error (.indexError "list index out of range") s1
      | v :: _ => .ok () { s1 with memo := memoSet b.toNat v s.memo }

theorem loadBinputSpec_proven : LoadBinputSpec := by
  intro F s
  unfold uLoadBinput
  rw [run_bind, uRead1_eq, read1Spec]
  have hs1 := uRead_same F 1 s
  rcases h1 : uRead F 1 s with ⟨d, s1⟩ | ⟨e, s1⟩
  · have hS1 := ok_same hs1 h1
    cases d with
    | nil => rfl
    | cons b r =>
      simp only
      rw [if_neg (by omega), run_bind, run_get]
      simp only
      rw [run_bind, topOf_after hS1]
      cases s.stack with
      | nil => rfl
      | cons v r =>
        simp only [run_modify]
        rw [hS1.memo]
  · rfl

/-- **`load_long_binput`** (`Lib/pickle.py:1791-1795`): `unpack('<I', self.read(4))` (the
`> maxsize` test cannot fire), then `self.memo[i] = self.stack[-1]`: any key below `2^32`,
however sparse. -/
def LoadLongBinputSpec : Prop :=
  ∀ (F : File) (s : US), uLoadLongBinput F s =
    match uRead F 4 s with
    | .error e s1 => .error e s1
    | .ok d s1 =>
      if d.length ≠ 4 then .error (structError "unpack requires a buffer of 4 bytes") s1
      else match s.stack with
        | [] => .error (.indexError "list index out of range") s1
        | v :: _ => .ok () { s1 with memo := memoSet (leNat d) v s.memo }

theorem loadLongBinputSpec_proven : LoadLongBinputSpec := by
  intro F s
  unfold uLoadLongBinput
  rw [run_bind, uUnpack_eq, unpackSpec]
  have hs1 := uRead_same F 4 s
  rcases h1 : uRead F 4 s with ⟨d, s1⟩ | ⟨e, s1⟩
  · have hS1 := ok_same hs1 h1
    simp only
    by_cases hl : d.length = 4
    · have hlt := leNat_lt_pow d
      rw [hl] at hlt
      rw [if_pos hl, if_neg (by simpa using hl)]
      simp only
      rw [if_neg (by unfold ssizeMaxN; omega), run_bind, run_get]
      simp only
      rw [run_bind, topOf_after hS1]
      cases s.stack with
      | nil => rfl
      | cons v r =>
        simp only [run_modify]
        rw [hS1.memo]
    · rw [if_neg hl, if_pos (by simpa using hl)]; rfl
  · rfl

end PyLean.Pickle.U
