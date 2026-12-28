import PyLean.BytesObj.Bytes.ByteArray

/-!
`PyByteArray_AsString`, `Objects/bytearrayobject.c:218-224`, over the storage itself: the bytes of
`ob_bytes_object` with their terminator, and `ob_start` somewhere inside it. `BA` in `ByteArray.lean` keeps
the contents as a list; here they are read from the memory, so a pointer to the wrong place shows.
-/

namespace PyLean.BytesObj.Bytes.AsStr

open PyLean PyLean.BytesObj.Bytes

/-- The object: `mem i` is the byte at `ob_bytes + i`, `start` is `ob_start - ob_bytes`. -/
structure St where
  mem : Int → Int
  alloc : Int
  start : Int
  size : Int
  exports : Nat := 0

def upd (m : Int → Int) (a x : Int) : Int → Int := fun i => if i = a then x else m i

/-- `memmove(ob_bytes + dst, ob_bytes + src, n)`. -/
def move (m : Int → Int) (dst src n : Int) : Int → Int := fun i => if dst ≤ i ∧ i < dst + n then m (src + (i - dst)) else m i

/-- `PyByteArray_FromStringAndSize`, `:167-206`: the storage is a new `bytes` object of the size, its terminator behind it. -/
def fromString (d : List Int) : St :=
  { mem := fun i => if i = d.length then 0 else if 0 ≤ i then d.getD i.toNat uninit else uninit, alloc := d.length, start := 0, size := d.length }

/-- `_PyBytes_ResizeKeepOnError`, `Objects/bytesobject.c:3418-3471`, from `old` to `new` bytes, where it succeeds. -/
def realloc (m : Int → Int) (old new : Int) : Int → Int :=
  if old = new then m
  else fun i => if i = new then 0 else if old = 0 then uninit else if i ≤ old then m i else uninit

/-- `bytearray_resize_storage`, `:226-258`: `false` when the allocator refuses (`oom`). -/
def resizeStorage (oom : Bool) (s : St) (new alloc : Int) : Bool × St :=
  let mv := min new s.size
  let (m, st) := if s.start ≠ 0 then (move s.mem 0 s.start mv, 0) else (s.mem, s.start)
  if oom then
    let m := if s.start ≠ 0 ∧ new < s.size then move m new (s.start + new) (s.size - new) else m
    (false, { s with mem := upd m (st + s.size) 0, start := st })
  else (true, { s with mem := realloc m s.alloc alloc, start := st })

/-- `bytearray_resize_lock_held`, `:261-341`. -/
def resize (oom : Bool) (s : St) (req : Int) : Py Unit × St :=
  if req < 0 then (.error (.valueError s!"Can only resize to positive sizes, got {req}"), s)
  else if req = s.size then (.ok (), s)
  else if s.exports > 0 then (.error (bufferError "Existing exports of data: object cannot be re-sized"), s)
  else if req = 0 then (.ok (), { s with mem := (fromString []).mem, alloc := 0, start := 0, size := 0 })
  else match baNewAlloc s.alloc s.start req with
    | none => (.ok (), { s with mem := upd s.mem (s.start + req) 0, size := req })
    | some alloc =>
      if alloc > baSizeMax then (.error memoryError, s)
      else match resizeStorage oom s req alloc with
        | (false, s) => (.error memoryError, s)
        | (true, s) =>
          let s := { s with alloc := alloc, start := 0, size := req }
          (.ok (), if alloc ≠ req then { s with mem := upd s.mem req 0 } else s)

/-- `del b[:k]`, the branch `lo == 0`, `growth < 0` of `bytearray_setslice_linear`, `:600-645`: the start moves on, then the size is set. -/
def delFront (oom : Bool) (s : St) (k : Int) : Py Unit × St :=
  if s.exports > 0 then (.error (bufferError "Existing exports of data: object cannot be re-sized"), s)
  else match resize oom { s with start := s.start + k } (s.size - k) with
    | (.error e, s) => (.error e, { s with start := s.start - k })
    | r => r

/-- `PyByteArray_AsString`: `return op->ob_start`, here the distance from `ob_bytes`. -/
def asString (s : St) : Int := s.start

/-- The states that these operations reach, each with the contents that Python code sees; `uninit` is a byte that nobody wrote. A failed
resize leaves the contents. `take_bytes` of a short front moves the start, `:1660-1668`; of a longer one makes a new storage (`fromString`). -/
inductive Reach : St → List Int → Prop
  | new (d : List Int) : Reach (fromString d) d
  | write {s d} (h : Reach s d) (i : Nat) (x : Int) (hi : i < d.length) : Reach { s with mem := upd s.mem (s.start + i) x } (d.set i x)
  | resized {s d} (h : Reach s d) (oom : Bool) (req : Int) {s'} (e : resize oom s req = (.ok (), s')) : Reach s' (resizedData d req)
  | failed {s d} (h : Reach s d) (oom : Bool) (req : Int) {x s'} (e : resize oom s req = (.error x, s')) : Reach s' d
  | del {s d} (h : Reach s d) (oom : Bool) (k : Nat) (hk : 0 < k ∧ k ≤ d.length) {s'} (e : delFront oom s k = (.ok (), s')) : Reach s' (d.drop k)
  | take {s d} (h : Reach s d) (k : Nat) (hk : k < d.length) : Reach { s with start := s.start + k, size := s.size - k } (d.drop k)
  | pin {s d} (h : Reach s d) (n : Nat) : Reach { s with exports := n } d

/-- What a function has to do to be `PyByteArray_AsString`: the contents are at the pointer, a NUL follows them, and a write through the
pointer is a write to the object. -/
def AsStringOf (f : St → Int) : Prop := ∀ s d, Reach s d →
  (∀ i : Nat, i < d.length → d.getD i 0 ≠ uninit → s.mem (f s + i) = d.getD i 0) ∧
  s.mem (f s + d.length) = 0 ∧
  (∀ (i : Nat) (x : Int), i < d.length → Reach { s with mem := upd s.mem (f s + i) x } (d.set i x))

def AsStringExact : Prop := AsStringOf asString

/-! ## Proof -/

/-- What every reachable state has. -/
structure Holds (s : St) (d : List Int) : Prop where
  h_start : 0 ≤ s.start
  h_size : s.size = d.length
  h_room : s.start + s.size ≤ s.alloc
  h_term : s.mem s.alloc = 0
  h_data : ∀ i : Nat, i < d.length → d.getD i 0 = uninit ∨ s.mem (s.start + i) = d.getD i 0
  h_nul : s.mem (s.start + s.size) = 0

theorem getD_resized (d : List Int) (n i : Nat) (h : i < n) :
    (resizedData d (n : Int)).getD i 0 = if i < d.length then d.getD i 0 else uninit := by
  unfold resizedData
  simp only [Int.toNat_natCast, List.getD_eq_getElem?_getD]
  by_cases hi : i < d.length
  · rw [if_pos hi, List.getElem?_append_left (by simp; omega), List.getElem?_take_of_lt h]
  · rw [if_neg hi, List.getElem?_append_right (by simp; omega)]
    rw [List.getElem?_replicate_of_lt (by simp; omega)]
    rfl

theorem length_resized (d : List Int) (n : Nat) : (resizedData d (n : Int)).length = n := by
  simp [resizedData]; omega

theorem getD_drop (d : List Int) (k i : Nat) : (d.drop k).getD i 0 = d.getD (k + i) 0 := by simp [List.getD_eq_getElem?_getD]

theorem baNewAlloc_some {alloc off n a : Int} (h : baNewAlloc alloc off n = some a) (hn : 0 < n) : n ≤ a := by
  unfold baNewAlloc at h
  repeat' split at h
  all_goals simp at h <;> omega

theorem baNewAlloc_none {alloc off n : Int} (h : baNewAlloc alloc off n = none) : n + off ≤ alloc := by
  unfold baNewAlloc at h
  repeat' split at h
  all_goals first | (simp at h; done) | assumption

/-- A resize that succeeds, from any state whose first bytes are in place: the start may already have moved on, `size` not yet. -/
theorem resize_ok {oom : Bool} {s s' : St} {req : Int} {d : List Int} (e : resize oom s req = (.ok (), s')) (hne : req ≠ s.size)
    (h0 : 0 ≤ s.start) (hsz : 0 ≤ s.size) (hr : s.start + min req s.size ≤ s.alloc) (ht : s.mem s.alloc = 0)
    (hl : d.length = req) (hd : ∀ i : Nat, i < d.length → d.getD i 0 = uninit ∨ ((i : Int) < s.size ∧ s.mem (s.start + i) = d.getD i 0)) :
    Holds s' d := by
  unfold resize at e
  split at e
  · cases e
  rename_i hneg
  split at e
  · cases e
  split at e
  · rename_i h; subst h
    cases e
    have : d = [] := List.length_eq_zero_iff.1 (by omega)
    subst this
    exact ⟨by simp, by simp, by simp, by simp [fromString], by intro i hi; simp at hi, by simp [fromString]⟩
  rename_i hz
  split at e
  · rename_i hn
    have := baNewAlloc_none hn
    cases e
    refine ⟨h0, by simp [hl], by simp only; omega, ?_, ?_, by simp [upd]⟩
    · simp only [upd]; split <;> simp [ht]
    · intro i hi
      simp only [upd]
      rw [if_neg (by omega)]
      exact (hd i hi).imp id (·.2)
  · rename_i alloc hn
    have hge := baNewAlloc_some hn (by omega)
    split at e
    · cases e
    cases oom with
    | true => simp [resizeStorage] at e
    | false =>
      simp only [resizeStorage, Bool.false_eq_true, if_false] at e
      -- the memory after the move, whichever way
      have hm : ∀ i : Nat, i < d.length → d.getD i 0 = uninit ∨
          ((i : Int) < s.size ∧ (if s.start ≠ 0 then (move s.mem 0 s.start (min req s.size), (0 : Int)) else (s.mem, s.start)).1 i = d.getD i 0) := by
        intro i hi
        refine (hd i hi).imp id fun ⟨h1, h2⟩ => ⟨h1, ?_⟩
        split
        · simp only [move]; rw [if_pos (by omega), ← h2]; exact congrArg s.mem (by omega)
        · rename_i h; rw [← h2]; exact congrArg s.mem (by omega)
      have ht' : (if s.start ≠ 0 then (move s.mem 0 s.start (min req s.size), (0 : Int)) else (s.mem, s.start)).1 s.alloc = 0 := by
        split
        · simp only [move]; rw [if_neg (by omega)]; exact ht
        · exact ht
      generalize (if s.start ≠ 0 then (move s.mem 0 s.start (min req s.size), (0 : Int)) else (s.mem, s.start)).1 = m at e hm ht'
      have hra : ∀ i : Nat, i < d.length → d.getD i 0 = uninit ∨ realloc m s.alloc alloc i = d.getD i 0 := by
        intro i hi
        refine (hm i hi).imp id fun ⟨h1, h2⟩ => ?_
        unfold realloc
        split
        · exact h2
        · simp only
          rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]; exact h2
      have hrt : realloc m s.alloc alloc alloc = 0 := by
        unfold realloc
        split
        · rename_i h; rw [← h]; exact ht'
        · simp
      cases e
      split
      · refine ⟨by simp, by simp [hl], by simp only; omega, ?_, ?_, by simp [upd]⟩
        · simp only [upd]; rw [if_neg (by omega)]; exact hrt
        · intro i hi
          simp only [upd, Int.zero_add]
          rw [if_neg (by omega)]
          exact hra i hi
      · rename_i h
        have h : alloc = req := by omega
        refine ⟨by simp, by simp [hl], by simp only; omega, hrt, ?_, ?_⟩
        · intro i hi; simp only [Int.zero_add]; exact hra i hi
        · simp only [Int.zero_add]; rw [← h]; exact hrt

theorem resize_failed {oom : Bool} {s s' : St} {req : Int} {d : List Int} {x : PyExc} (h : Holds s d)
    (e : resize oom s req = (.error x, s')) : Holds s' d := by
  have h0 := h.h_start; have h1 := h.h_size; have h2 := h.h_room
  unfold resize at e
  split at e
  · cases e; exact h
  split at e
  · cases e
  split at e
  · cases e; exact h
  split at e
  · cases e
  split at e
  · cases e
  split at e
  · cases e; exact h
  cases oom with
  | false => simp [resizeStorage] at e
  | true =>
    simp only [resizeStorage, if_true] at e
    cases e
    by_cases hs : s.start = 0
    · rw [if_neg (by simp [hs]), if_neg (by simp [hs])]
      refine ⟨by simp [hs], h1, by simp only; omega, ?_, ?_, by simp [upd]⟩
      · simp only [upd]; split <;> simp [h.h_term]
      · intro i hi; simp only [upd]; rw [if_neg (by omega)]; exact h.h_data i hi
    · rw [if_pos hs]
      refine ⟨by simp, h1, by simp only; omega, ?_, ?_, by simp [upd]⟩
      · simp only [upd, Int.zero_add]
        rw [if_neg (by omega)]
        split
        · simp only [move]; rw [if_neg (by omega), if_neg (by omega)]; exact h.h_term
        · simp only [move]; rw [if_neg (by omega)]; exact h.h_term
      · intro i hi
        refine (h.h_data i hi).imp id fun g => ?_
        simp only [upd, Int.zero_add]
        rw [if_neg (by omega), ← g]
        split
        · simp only [move]
          split
          · rw [if_neg (by omega)]; exact congrArg s.mem (by omega)
          · rw [if_pos (by omega)]; exact congrArg s.mem (by omega)
        · simp only [move]; rw [if_pos (by omega)]; exact congrArg s.mem (by omega)

theorem reach_holds {s : St} {d : List Int} (h : Reach s d) : Holds s d := by
  induction h with
  | new d =>
    refine ⟨by simp [fromString], rfl, by simp [fromString], by simp [fromString], ?_, by simp [fromString]⟩
    intro i hi
    right
    simp only [fromString, Int.zero_add]
    rw [if_neg (by omega), if_pos (by omega)]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  | @write s d _ i x hi ih =>
    have h0 := ih.h_start; have h1 := ih.h_size; have h2 := ih.h_room
    refine ⟨h0, by simp [h1], h2, ?_, ?_, ?_⟩
    · simp only [upd]; rw [if_neg (by omega)]; exact ih.h_term
    · intro j hj
      simp only [List.length_set] at hj
      by_cases hji : j = i
      · subst hji; right; simp [upd, List.getD_eq_getElem?_getD, hj]
      · simp only [upd]
        rw [if_neg (by omega)]
        have : (d.set i x).getD j 0 = d.getD j 0 := by simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hji)]
        rw [this]; exact ih.h_data j hj
    · simp only [upd]; rw [if_neg (by omega)]; exact ih.h_nul
  | @resized s d _ oom req s' e ih =>
    have h0 := ih.h_start; have h1 := ih.h_size; have h2 := ih.h_room
    by_cases hs : req = s.size
    · have : resizedData d req = d := by rw [hs, h1]; simp [resizedData]
      rw [this]
      unfold resize at e
      rw [if_neg (by omega), if_pos hs] at e
      cases e; exact ih
    · have hreq : 0 ≤ req := by
        apply Classical.byContradiction; intro hc
        unfold resize at e; rw [if_pos (by omega)] at e; cases e
      obtain ⟨n, rfl⟩ : ∃ n : Nat, req = n := ⟨req.toNat, by omega⟩
      refine resize_ok e hs h0 (by omega) (by omega) ih.h_term (by rw [length_resized]) ?_
      intro i hi
      rw [length_resized] at hi
      rw [getD_resized d n i hi]
      split
      · rename_i hl; exact (ih.h_data i hl).imp id fun g => ⟨by omega, g⟩
      · left; rfl
  | failed _ oom req e ih => exact resize_failed ih e
  | @del s d _ oom k hk s' e ih =>
    have h0 := ih.h_start; have h1 := ih.h_size; have h2 := ih.h_room
    unfold delFront at e
    split at e
    · cases e
    split at e
    · cases e
    · rename_i r hr
      refine resize_ok (d := d.drop k) e (by simp only; omega) (by simp only; omega) (by simp only; omega) (by simp only; omega) ih.h_term
        (by simp; omega) ?_
      intro i hi
      simp only [List.length_drop] at hi
      rw [getD_drop]
      refine (ih.h_data (k + i) (by omega)).imp id fun g => ⟨by simp only; omega, ?_⟩
      rw [← g]; exact congrArg s.mem (by push_cast; omega)
  | @take s d _ k hk ih =>
    have h0 := ih.h_start; have h1 := ih.h_size; have h2 := ih.h_room
    refine ⟨by simp only; omega, by simp only [List.length_drop]; omega, by simp only; omega, ih.h_term, ?_, ?_⟩
    · intro i hi
      simp only [List.length_drop] at hi
      rw [getD_drop]
      refine (ih.h_data (k + i) (by omega)).imp id fun g => ?_
      rw [← g]; simp only; exact congrArg s.mem (by push_cast; omega)
    · simp only
      rw [show s.start + (k : Int) + (s.size - k) = s.start + s.size by omega]; exact ih.h_nul
  | pin _ n ih => exact ⟨ih.h_start, ih.h_size, ih.h_room, ih.h_term, ih.h_data, ih.h_nul⟩

theorem asStringExact_proven : AsStringExact := by
  intro s d h
  have g := reach_holds h
  refine ⟨fun i hi hu => (g.h_data i hi).resolve_left hu, ?_, fun i x hi => .write h i x hi⟩
  have := g.h_nul
  rw [g.h_size] at this
  exact this

/-! ## Wrong functions -/

/-- `bytearray(b"abc")` after `take_bytes(1)`. -/
theorem taken : Reach { fromString [97, 98, 99] with start := 1, size := 2 } [98, 99] := .take (.new [97, 98, 99]) 1 (by decide)

/-- `ob_bytes`, the start of the storage. -/
theorem obBytes_wrong : ¬ AsStringOf fun _ => 0 := fun h => absurd ((h _ _ taken).1 0 (by decide) (by decide)) (by decide +kernel)

/-- One byte too far. -/
theorem past_wrong : ¬ AsStringOf fun s => s.start + 1 := fun h => absurd ((h _ _ taken).1 0 (by decide) (by decide)) (by decide +kernel)

/-- The contents taken to end where the storage ends. -/
theorem fromEnd_wrong : ¬ AsStringOf fun s => s.alloc - s.size := by
  intro h
  have r : Reach _ _ := .resized (.new [97, 98, 99]) false 2 (s' := { fromString [97, 98, 99] with mem := upd (fromString [97, 98, 99]).mem 2 0, size := 2 }) rfl
  exact absurd ((h _ _ r).1 0 (by decide +kernel) (by decide +kernel)) (by decide +kernel)

/-- The end of the contents: the NUL alone. -/
theorem nul_wrong : ¬ AsStringOf fun s => s.start + s.size := fun h => absurd ((h _ _ taken).1 0 (by decide) (by decide)) (by decide +kernel)

end PyLean.BytesObj.Bytes.AsStr
