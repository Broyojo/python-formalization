import PyLean.TextLibs.Ta.FileSpec

/-!
A `_FileInFile` on a file in memory is a file with the data of the member: the bytes of its blocks at their places and 0 everywhere else, for any calls of `read`, `readinto`, `seek` and `tell` in any order, and wherever others leave the file of the archive between them.
-/

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace PyLean.TextLibs.Ta

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Tb (T)
open PyLean.TextLibs.Wv (B low self_ set_ lift)
open PyLean.TextLibs.Sh (Only Go Ret Err run_iff tries_bind tries_pure tries_raise tries_ite tries_finally)

/-! ### The data -/

/-- The byte at `p` of the member: that of the block with `p`, whose bytes stand behind those of the blocks before, from `real` on; 0 if no block has it -/
def byteAt (arch : B) : List (Nat × Nat) → Nat → Nat → Nat
  | [], _, _ => 0
  | (o, n) :: r, real, p => if o ≤ p ∧ p < o + n then arch[real + (p - o)]?.getD 0 else byteAt arch r (real + n) p
/-- The data of a member of `size` bytes whose blocks begin at `offset` of the archive -/
def content (arch : B) (offset size : Nat) (l : List (Nat × Nat)) : B := (List.range size).map (byteAt arch l offset)
/-- The blocks are in order, none begins before the end of the one before, and the last ends within the size. -/
def Ordered (size : Nat) : Nat → List (Nat × Nat) → Prop
  | last, [] => last ≤ size
  | last, (o, n) :: r => last ≤ o ∧ Ordered size (o + n) r
instance : ∀ size last l, Decidable (Ordered size last l)
  | _, _, [] => inferInstanceAs (Decidable (_ ≤ _))
  | size, last, (o, n) :: r => have : Decidable (Ordered size (o + n) r) := instDecidableOrdered size (o + n) r; inferInstanceAs (Decidable (last ≤ o ∧ Ordered size (o + n) r))
def ints (l : List (Nat × Nat)) : List (Int × Int) := l.map fun x => (x.1, x.2)
def amount (l : List (Nat × Nat)) : Nat := (l.map (·.2)).sum
/-- A block of the map says of its places what the data are. -/
def Fits (arch : B) (f : Nat → Nat) (last size : Nat) (b : Blk) : Prop := ∃ a e r : Nat, b.start = a ∧ b.stop = e ∧ last ≤ a ∧ e ≤ size ∧ (b.data = true → b.at_ = some (r : Int) ∧ r + (e - a) ≤ arch.length) ∧
  ∀ p, a ≤ p → p < e → f p = if b.data = true then arch[r + (p - a)]?.getD 0 else 0
theorem mapGo_cons (size o n last real : Int) (r : List (Int × Int)) : mapGo size ((o, n) :: r) last real [] = mapGo size r (o + n) (real + n) ((if o > last then [] ++ [⟨false, last, o, none⟩] else []) ++ [⟨true, o, o + n, some real⟩]) := rfl
theorem byte_low (arch : B) (size : Nat) : ∀ l last real p, Ordered size last l → p < last → byteAt arch l real p = 0
  | [], _, _, _, _, _ => rfl
  | (o, n) :: r, last, real, p, h, hp => by
    unfold byteAt; have h1 := h.1; rw [if_neg (by omega)]; exact byte_low arch size r _ _ p h.2 (by omega)
theorem map_fits (arch : B) (size : Nat) : ∀ l last real, Ordered size last l → real + amount l ≤ arch.length →
    (∀ b ∈ mapGo size (ints l) last real [], Fits arch (byteAt arch l real) last size b) ∧ ∀ p, last ≤ p → p < size → ∃ b ∈ mapGo size (ints l) last real [], b.has p
  | [], last, real, h, _ => by
    simp only [ints, List.map_nil, mapGo]; unfold Ordered at h
    by_cases hl : last < size
    · rw [if_pos (by omega)]
      refine ⟨fun b hb => ?_, fun p h1 h2 => ⟨_, List.mem_cons_self, by simp [Blk.has]; omega⟩⟩
      simp at hb; subst hb; exact ⟨last, size, 0, rfl, rfl, Nat.le_refl _, Nat.le_refl _, by simp, fun p _ _ => by simp [byteAt]⟩
    · rw [if_neg (by omega)]; exact ⟨by simp, fun p h1 h2 => by omega⟩
  | (o, n) :: r, last, real, h, ha => by
    have hsum : amount ((o, n) :: r) = n + amount r := by simp [amount]
    obtain ⟨h1, h2⟩ := h
    have hfin : ∀ l last, Ordered size last l → last ≤ size := by
      intro l; induction l with
      | nil => intro last h; exact h
      | cons x l ih => intro last h; have := ih _ h.2; have := h.1; omega
    have ho := hfin _ _ h2
    obtain ⟨i1, i2⟩ := map_fits arch size r (o + n) (real + n) h2 (by omega)
    have e : mapGo size (ints ((o, n) :: r)) last real [] = (if last < o then [⟨false, last, o, none⟩] else []) ++ ⟨true, o, (o + n : Nat), some (real : Int)⟩ :: mapGo size (ints r) (o + n : Nat) (real + n : Nat) [] := by
      rw [show ints ((o, n) :: r) = ((o : Int), (n : Int)) :: ints r from rfl, mapGo_cons, mapGo_acc]
      by_cases hl : last < o
      · rw [if_pos (by omega), if_pos hl]; simp
      · rw [if_neg (by omega), if_neg hl]; simp
    rw [e]
    refine ⟨fun b hb => ?_, fun p p1 p2 => ?_⟩
    · rcases List.mem_append.1 hb with hb | hb
      · by_cases hl : last < o
        · rw [if_pos hl] at hb; simp at hb; subst hb
          refine ⟨last, o, 0, rfl, rfl, Nat.le_refl _, by omega, by simp, fun p _ h => ?_⟩
          simp only [Bool.false_eq_true, if_false]; exact byte_low arch size ((o, n) :: r) o real p ⟨Nat.le_refl _, h2⟩ h
        · rw [if_neg hl] at hb; simp at hb
      · rcases List.mem_cons.1 hb with rfl | hb
        · exact ⟨o, o + n, real, rfl, rfl, h1, ho, fun _ => ⟨rfl, by omega⟩, fun p a1 a2 => by simp only [if_true]; unfold byteAt; rw [if_pos ⟨a1, a2⟩]⟩
        · obtain ⟨a, e, x, b1, b2, b3, b4, b5, b6⟩ := i1 b hb
          exact ⟨a, e, x, b1, b2, by omega, b4, b5, fun p a1 a2 => by
            rw [← b6 p a1 a2, show byteAt arch ((o, n) :: r) real p = if o ≤ p ∧ p < o + n then arch[real + (p - o)]?.getD 0 else byteAt arch r (real + n) p from rfl, if_neg (by omega)]⟩
    · by_cases c1 : p < o
      · exact ⟨_, List.mem_append_left _ (by rw [if_pos (by omega)]; exact List.mem_singleton.2 rfl), by simp [Blk.has]; omega⟩
      · by_cases c2 : p < o + n
        · exact ⟨_, List.mem_append_right _ List.mem_cons_self, by simp [Blk.has]; omega⟩
        · obtain ⟨b, hb, hp⟩ := i2 p (by omega) p2
          exact ⟨b, List.mem_append_right _ (List.mem_cons_of_mem _ hb), hp⟩

/-! ### Two files -/

/-- What a program can do: a read of all (None) or of a number, a `readinto` of a buffer, `seek`, `tell`; and someone else moves the file of the archive. -/
inductive Op | read (n : Option Int) | into (b : B) | seek (p whence : Int) | tell | other (p : Nat)
  deriving DecidableEq
inductive Got | bytes (b : B) | num (n : Int) | both (n : Int) (b : B) | exc (e : PyExc) | nothing
  deriving DecidableEq
/-- A file in memory with the bytes `c`, at `p`. `read` gives what is asked for as far as it is there, all for None, and nothing for a negative number. `seek` goes to the place asked for, or to 0 or the end if that is outside. -/
def Plain (c : B) (p : Nat) : Op → Got × Nat
  | .read none => (.bytes (c.drop p), max p c.length)
  | .read (some n) => (.bytes ((c.drop p).take n.toNat), min (p + n.toNat) c.length)
  | .into b => let d := (c.drop p).take b.length; (.both d.length (d ++ b.drop d.length), p + d.length)
  | .seek q w => if w = 0 ∨ w = 1 ∨ w = 2 then
      let to := min (q + if w = 0 then 0 else if w = 1 then (p : Int) else c.length).toNat c.length
      (.num to, to)
    else (.exc (.valueError "Invalid argument"), p)
  | .tell => (.num p, p)
  | .other _ => (.nothing, p)
/-- The file of the archive in memory: the state is its place. -/
def arcW (arch : B) : SW Nat Unit where
  seekable _ := pure true
  seek _ n := fun _ => (.ok (), n.toNat)
  read _ n := fun p => let d := (arch.drop p).take n.toNat; (.ok d, p + d.length)
def got {α S : Type} (f : α → Got) (r : Except PyExc α × S) : Got × S := match r with | (.ok a, s) => (f a, s) | (.error e, s) => (.exc e, s)
def step (arch : B) (s : Fif Unit Unit × Nat) : Op → Got × (Fif Unit Unit × Nat)
  | .read n => got .bytes (fifRead (arcW arch) n s)
  | .into b => got (fun x => .both x.1 x.2) (fifInto (arcW arch) b s)
  | .seek p w => got .num (fifSeek p w s)
  | .tell => got .num (fifTell s)
  | .other p => (.nothing, (s.1, p))
theorem step_read (arch : B) (s : Fif Unit Unit × Nat) (n : Option Int) : step arch s (.read n) = got .bytes (fifRead (arcW arch) n s) := rfl
theorem step_into (arch : B) (s : Fif Unit Unit × Nat) (b : B) : step arch s (.into b) = got (fun x => .both x.1 x.2) (fifInto (arcW arch) b s) := rfl
theorem step_seek (arch : B) (s : Fif Unit Unit × Nat) (q w : Int) : step arch s (.seek q w) = got .num (fifSeek q w s) := rfl
def runOps {S : Type} (f : S → Op → Got × S) : S → List Op → List Got
  | _, [] => []
  | s, o :: r => (f s o).1 :: runOps f (f s o).2 r
/-- For every archive, every member whose blocks are in order (or none are given), within its size and in the archive, and every list of calls the results are those of a file in memory with the data. In particular `read` always ends and raises nothing. -/
def InFileLaw (init : Unit → Int → Int → Unit → Option (List (Int × Int)) → Fif Unit Unit) (step : B → Fif Unit Unit × Nat → Op → Got × (Fif Unit Unit × Nat)) : Prop :=
  ∀ (arch : B) (offset size at_ : Nat) (bi : Option (List (Nat × Nat))) (ops : List Op), let l := bi.getD [(0, size)]
    Ordered size 0 l → offset + amount l ≤ arch.length → runOps (step arch) (init () offset size () (bi.map ints), at_) ops = runOps (Plain (content arch offset size l)) 0 ops

/-- What stays true of the object -/
def Same (f : Fif Unit Unit) (p : Nat) (s : Fif Unit Unit) : Prop := ∃ i, s = { f with position := p, index := i } ∧ (i < f.map.length ∨ f.map.length = 0 ∧ i = 0)
section
variable {arch : B} {offset size : Nat} {l : List (Nat × Nat)} (ho : Ordered size 0 l) (ha : offset + amount l ≤ arch.length)
def fif0 (offset size : Nat) (l : List (Nat × Nat)) : Fif Unit Unit := fifInit () offset size () (some (ints l))
theorem content_len : (content arch offset size l).length = size := by simp [content]
theorem content_get {p : Nat} (h : p < size) : (content arch offset size l)[p]? = some (byteAt arch l offset p) := by simp [content, h]
theorem take_more (c : B) (p n m : Nat) (h : n ≤ m) : (c.drop p).take n ++ (c.drop (p + n)).take (m - n) = (c.drop p).take m := by
  conv => rhs; rw [show m = n + (m - n) by omega, List.take_add, List.drop_drop]
include ho ha
/-- One pass from the place `p` with `n` left, both within the size -/
theorem pass_step {p n : Nat} {buf : B} {s : Fif Unit Unit × Nat} (hs : Same (fif0 offset size l) p s.1) (hn : 0 < n) (hp : p + n ≤ size) :
    ∃ m s', 0 < m ∧ m ≤ n ∧ Same (fif0 offset size l) (p + m) s'.1 ∧ fifPass (arcW arch) ((n : Int), buf) s = (.ok (.inl (((n - m : Nat) : Int), buf ++ ((content arch offset size l).drop p).take m)), s') := by
  obtain ⟨m1, m2⟩ := map_fits arch size l 0 offset ho ha
  obtain ⟨i, hs1, hi⟩ := hs
  obtain ⟨s, u⟩ := s; dsimp only at hs1; subst hs1
  have hmap : (fif0 offset size l).map = mapGo size (ints l) ((0 : Nat) : Int) offset [] := rfl
  obtain ⟨b0, hb0, hp0⟩ := m2 p (Nat.zero_le _) (by omega)
  rw [← hmap] at m1 hb0
  have hlen : 0 < (fif0 offset size l).map.length := List.length_pos_of_mem hb0
  have hi' : i < (fif0 offset size l).map.length := by omega
  -- a block is found
  have hf : ∃ j b, seekBlk (fif0 offset size l).map i p = some j ∧ (fif0 offset size l).map[j]? = some b ∧ b.has p := by
    have : ∃ j, seekBlk (fif0 offset size l).map i p = some j := by
      rw [← Option.isSome_iff_exists]; unfold seekBlk; rw [List.find?_isSome]
      obtain ⟨j, hj, e⟩ := List.getElem_of_mem hb0
      refine ⟨j, List.mem_map.2 ⟨(j + (fif0 offset size l).map.length - i) % (fif0 offset size l).map.length, List.mem_range.2 (Nat.mod_lt _ hlen), ?_⟩, ?_⟩
      · rw [Nat.add_mod_mod, show i + (j + (fif0 offset size l).map.length - i) = j + (fif0 offset size l).map.length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
      · unfold hasAt; rw [List.getElem?_eq_getElem hj, e]; exact decide_eq_true hp0
    obtain ⟨j, hj⟩ := this
    have h2 := List.find?_some hj
    unfold hasAt at h2
    rcases hb : (fif0 offset size l).map[j]? with _ | b
    · rw [hb] at h2; simp at h2
    · rw [hb] at h2; exact ⟨j, b, hj, hb, of_decide_eq_true h2⟩
  obtain ⟨j, b, f1, f2, f3⟩ := hf
  have hj : j < (fif0 offset size l).map.length := by
    rcases Nat.lt_or_ge j (fif0 offset size l).map.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at f2; simp at f2
  obtain ⟨a, e, r, b1, b2, b3, b4, b5, b6⟩ := m1 b (List.mem_of_getElem? f2)
  unfold Blk.has at f3; rw [b1, b2] at f3
  refine ⟨min n (e - p), ({ fif0 offset size l with position := ((p + min n (e - p) : Nat) : Int), index := j }, if b.data = true then r + (p - a) + min n (e - p) else u), by omega, by omega, ⟨j, rfl, .inl hj⟩, ?_⟩
  have hslice : ((content arch offset size l).drop p).take (min n (e - p)) = if b.data = true then (arch.drop (r + (p - a))).take (min n (e - p)) else List.replicate (min n (e - p)) 0 := by
    apply List.ext_getElem?
    intro q
    by_cases hq : q < min n (e - p)
    · rw [List.getElem?_take_of_lt hq, List.getElem?_drop, content_get (by omega), b6 (p + q) (by omega) (by omega)]
      by_cases hd : b.data = true
      · have := (b5 hd).2
        rw [if_pos hd, if_pos hd, List.getElem?_take_of_lt hq, List.getElem?_drop, show r + (p + q - a) = r + (p - a) + q by omega, List.getElem?_eq_getElem (by omega)]; rfl
      · rw [if_neg hd, if_neg hd, List.getElem?_replicate, if_pos hq]
    · rw [List.getElem?_eq_none (by simp; omega)]
      symm; split
      · exact List.getElem?_eq_none (by simp; omega)
      · exact List.getElem?_eq_none (by simp; omega)
  have hmin : min (n : Int) (b.stop - p) = ((min n (e - p) : Nat) : Int) := by rw [b2]; omega
  have key := (pass_iff (arcW arch) (Err (fifPass (arcW arch) ((n : Int), buf) ({ fif0 offset size l with position := (p : Int), index := i }, u))) ((n : Int), buf) ({ fif0 offset size l with position := (p : Int), index := i }, u)
    (Ret (fifPass (arcW arch) ((n : Int), buf) ({ fif0 offset size l with position := (p : Int), index := i }, u)))).2 (run_iff.1 rfl)
  unfold PassIs at key
  rw [if_neg (by show ¬(n : Int) ≤ 0; omega), if_neg (by show ¬(fif0 offset size l).map.length ≤ i; omega)] at key
  simp only [f1, f2, hmin] at key
  rw [hslice]
  by_cases hd : b.data = true
  · obtain ⟨b7, b8⟩ := b5 hd
    simp only [hd, if_true, b7, Out, arcW, tries_ok, Option.getD_some, Int.toNat_natCast] at key ⊢
    rw [show ((r : Int) + ((p : Int) - b.start)).toNat = r + (p - a) by rw [b1]; omega] at key
    have hl : ((arch.drop (r + (p - a))).take (min n (e - p))).length = min n (e - p) := by rw [List.length_take, List.length_drop]; omega
    rw [hl, if_pos rfl] at key
    rw [show ((n - min n (e - p) : Nat) : Int) = (n : Int) - ((min n (e - p) : Nat) : Int) by omega]
    exact key
  · simp only [hd, if_false, Bool.false_eq_true, Int.toNat_natCast] at key ⊢
    rw [show ((n - min n (e - p) : Nat) : Int) = (n : Int) - ((min n (e - p) : Nat) : Int) by omega]
    exact key
theorem loop_step : ∀ (f : Nat) {p n : Nat} {buf : B} {s : Fif Unit Unit × Nat}, n < f → Same (fif0 offset size l) p s.1 → p + n ≤ size →
    ∃ s', Same (fif0 offset size l) (p + n) s'.1 ∧ loopM (fifPass (arcW arch)) f ((n : Int), buf) s = (.ok (buf ++ ((content arch offset size l).drop p).take n), s')
  | 0, _, _, _, _, h, _, _ => by omega
  | f + 1, p, n, buf, s, h, hs, hp => by
    unfold loopM; rw [bind_run]
    by_cases h0 : n = 0
    · subst h0; refine ⟨s, hs, ?_⟩
      have : fifPass (arcW arch) (((0 : Nat) : Int), buf) s = (.ok (.inr buf), s) := by unfold fifPass; rw [if_pos (by show ((0 : Nat) : Int) ≤ 0; omega)]; rfl
      rw [this]; simp [pure_run]
    · obtain ⟨m, s1, h1, h2, h3, h4⟩ := pass_step ho ha (buf := buf) hs (by omega) hp
      rw [h4]; dsimp only
      obtain ⟨s2, g1, g2⟩ := loop_step f (p := p + m) (n := n - m) (buf := buf ++ ((content arch offset size l).drop p).take m) (s := s1) (by omega) h3 (by omega)
      exact ⟨s2, by rw [show p + n = p + m + (n - m) by omega]; exact g1, by rw [g2, List.append_assoc, take_more _ _ _ _ h2]⟩
theorem read_step {p : Nat} {s : Fif Unit Unit × Nat} (hs : Same (fif0 offset size l) p s.1) (hp : p ≤ size) (n : Option Int) :
    ∃ s', Same (fif0 offset size l) (Plain (content arch offset size l) p (.read n)).2 s'.1 ∧ got .bytes (fifRead (arcW arch) n s) = ((Plain (content arch offset size l) p (.read n)).1, s') := by
  have hz : s.1.size = size ∧ s.1.position = p := by obtain ⟨i, e, _⟩ := hs; rw [e]; exact ⟨rfl, rfl⟩
  unfold fifRead; rw [bind_run, show self_ s = (.ok s.1, s) from rfl]; dsimp only; rw [hz.1, hz.2]
  have go : ∀ m : Nat, m ≤ size - p → ∃ s', Same (fif0 offset size l) (p + m) s'.1 ∧ loopM (fifPass (arcW arch)) ((m : Int).toNat + 1) ((m : Int), []) s = (.ok (((content arch offset size l).drop p).take m), s') := fun m hm => by
    obtain ⟨s', a, b⟩ := loop_step ho ha (m + 1) (buf := []) (Nat.lt_succ_self m) hs (by omega)
    exact ⟨s', a, by simpa using b⟩
  cases n with
  | none =>
    dsimp only; obtain ⟨s', a, b⟩ := go (size - p) (Nat.le_refl _)
    rw [show (size : Int) - p = ((size - p : Nat) : Int) by omega, b]
    refine ⟨s', by show Same _ (max p (content arch offset size l).length) _; rw [content_len, show max p size = p + (size - p) by omega]; exact a, ?_⟩
    simp only [got, Plain]; rw [List.take_of_length_le (by rw [List.length_drop, content_len]; exact Nat.le_refl _)]
  | some n =>
    dsimp only
    by_cases hn : 0 ≤ n
    · obtain ⟨s', a, b⟩ := go (min n.toNat (size - p)) (Nat.min_le_right _ _)
      rw [show min n ((size : Int) - p) = ((min n.toNat (size - p) : Nat) : Int) by omega, b]
      refine ⟨s', by show Same _ (min (p + n.toNat) (content arch offset size l).length) _; rw [content_len, show min (p + n.toNat) size = p + min n.toNat (size - p) by omega]; exact a, ?_⟩
      simp only [got, Plain]; congr 2
      rcases Nat.le_total n.toNat (size - p) with h | h
      · rw [Nat.min_eq_left h]
      · rw [Nat.min_eq_right h, List.take_of_length_le (by rw [List.length_drop, content_len]; exact Nat.le_refl _), List.take_of_length_le (by rw [List.length_drop, content_len]; exact h)]
    · have e : min n ((size : Int) - p) = n := by omega
      have e0 : n.toNat = 0 := by omega
      refine ⟨s, by show Same _ (min (p + n.toNat) (content arch offset size l).length) _; rw [content_len, e0, show min (p + 0) size = p by omega]; exact hs, ?_⟩
      rw [e, e0]; unfold loopM fifPass; rw [bind_run, if_pos (by show n ≤ 0; omega)]; simp [pure_run, got, Plain, e0]
theorem op_step {p : Nat} {s : Fif Unit Unit × Nat} (hs : Same (fif0 offset size l) p s.1) (hp : p ≤ size) (o : Op) :
    let r := Plain (content arch offset size l) p o; r.2 ≤ size ∧ (step arch s o).1 = r.1 ∧ Same (fif0 offset size l) r.2 (step arch s o).2.1 := by
  have hz : s.1.size = size ∧ s.1.position = p := by obtain ⟨i, e, _⟩ := hs; rw [e]; exact ⟨rfl, rfl⟩
  cases o with
  | read n =>
    obtain ⟨s', a, b⟩ := read_step ho ha hs hp n
    refine ⟨?_, by rw [step_read, b], by rw [step_read, b]; exact a⟩
    cases n <;> simp only [Plain, content_len] <;> omega
  | into b =>
    obtain ⟨s', a, c⟩ := read_step ho ha hs hp (some b.length)
    have hl : (((content arch offset size l).drop p).take b.length).length = min b.length (size - p) := by rw [List.length_take, List.length_drop, content_len]
    simp only [Plain, content_len, Int.toNat_natCast] at a c
    have e : fifRead (arcW arch) (some b.length) s = (.ok (((content arch offset size l).drop p).take b.length), s') := by
      rcases hr : fifRead (arcW arch) (some b.length) s with ⟨e | d, s2⟩ <;> rw [hr] at c <;> simp [got] at c
      obtain ⟨rfl, rfl⟩ := c; rfl
    have e2 : fifInto (arcW arch) b s = (.ok ((((((content arch offset size l).drop p).take b.length).length : Nat) : Int), ((content arch offset size l).drop p).take b.length ++ b.drop (((content arch offset size l).drop p).take b.length).length), s') := by
      unfold fifInto; rw [bind_run, e]; rfl
    refine ⟨by simp only [Plain, hl]; omega, by rw [step_into, e2]; rfl, ?_⟩
    rw [step_into, e2]; simp only [Plain, got, hl]; rw [show p + min b.length (size - p) = min (p + b.length) size by omega]; exact a
  | seek q w =>
    have key := (seek_only (U := Nat) (F := Unit) (N := Unit) (q, w) s _).2 rfl
    unfold SeekIs at key; dsimp only at key; rw [hz.2] at key
    have fin : ∀ x : Nat, x ≤ size → fifSeek q w s = (.ok (x : Int), ({ s.1 with position := (x : Int) }, s.2)) → Plain (content arch offset size l) p (.seek q w) = (.num x, x) →
        (Plain (content arch offset size l) p (.seek q w)).2 ≤ size ∧ (step arch s (.seek q w)).1 = (Plain (content arch offset size l) p (.seek q w)).1 ∧ Same (fif0 offset size l) (Plain (content arch offset size l) p (.seek q w)).2 (step arch s (.seek q w)).2.1 := by
      intro x hx h1 h2; rw [h2, step_seek, h1]
      obtain ⟨i, e, h⟩ := hs
      exact ⟨hx, rfl, i, by simp only [got]; rw [e], h⟩
    by_cases h0 : w = 0
    · subst h0; rw [if_pos rfl] at key
      refine fin (min (max q 0).toNat size) (by omega) ?_ ?_
      · rw [show ((min (max q 0).toNat size : Nat) : Int) = min (max q 0) s.1.size by omega]; exact key
      · simp only [Plain, true_or, if_true, content_len, Int.add_zero]; rw [show q.toNat = (max q 0).toNat by omega]
    · rw [if_neg h0] at key
      by_cases h1 : w = 1
      · subst h1; rw [if_pos rfl] at key
        refine fin (min (q + p).toNat size) (by omega) ?_ ?_
        · rw [show ((min (q + p).toNat size : Nat) : Int) = if q < 0 then max ((p : Int) + q) 0 else min ((p : Int) + q) s.1.size by split <;> omega]; exact key
        · simp [Plain, content_len]
      · rw [if_neg h1] at key
        by_cases h2 : w = 2
        · subst h2; rw [if_pos rfl] at key
          refine fin (min (q + size).toNat size) (by omega) ?_ ?_
          · rw [show ((min (q + size).toNat size : Nat) : Int) = max (min (s.1.size + q) s.1.size) 0 by omega]; exact key
          · simp [Plain, content_len]
        · rw [if_neg h2] at key
          have e : Plain (content arch offset size l) p (.seek q w) = (.exc (.valueError "Invalid argument"), p) := by simp only [Plain]; rw [if_neg (by simp [h0, h1, h2])]
          have k2 : fifSeek q w s = (.error (.valueError "Invalid argument"), s) := key
          rw [e, step_seek, k2]; exact ⟨hp, rfl, hs⟩
  | tell => exact ⟨hp, by simp only [step, Plain]; show Got.num s.1.position = _; rw [hz.2], hs⟩
  | other q => exact ⟨hp, rfl, hs⟩
theorem ops_same : ∀ (ops : List Op) {p : Nat} {s : Fif Unit Unit × Nat}, Same (fif0 offset size l) p s.1 → p ≤ size → runOps (step arch) s ops = runOps (Plain (content arch offset size l)) p ops
  | [], _, _, _, _ => rfl
  | o :: r, p, s, hs, hp => by
    obtain ⟨h1, h2, h3⟩ := op_step ho ha hs hp o
    unfold runOps; rw [h2, ops_same r h3 h1]
end
theorem inFile_law : InFileLaw fifInit step := by
  intro arch offset size at_ bi ops l ho ha
  have e : fifInit () (offset : Int) (size : Int) () (bi.map ints) = fif0 offset size l := by
    cases bi with
    | none => rfl
    | some l => rfl
  rw [e]
  refine ops_same ho ha ops ⟨0, rfl, ?_⟩ (Nat.zero_le _)
  rcases Nat.eq_zero_or_pos (fif0 offset size l).map.length with h | h
  · exact .inr ⟨h, rfl⟩
  · exact .inl h
end PyLean.TextLibs.Ta
