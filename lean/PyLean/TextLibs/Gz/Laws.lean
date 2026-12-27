import PyLean.TextLibs.Gz.FileSpec

/-!
Laws of Lib/gzip.py that do not look at the code: what `compress` and `GzipFile` write is read back by `decompress`, also several members with bytes of 0 behind each; a changed byte of the crc or the size is refused.

zlib is outside. `Raw` is what is assumed of it: the bytes that a compressor made of `d` are decompressed to `d`, and what follows them is `unused_data`, whatever it is.
-/

set_option linter.deprecated false
set_option linter.unusedVariables false
namespace PyLean.TextLibs.Gz

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Tb PyLean.TextLibs.Zf
open PyLean.TextLibs.Wv (B low self_ set_ lift within num unle le)

/-! ### Reading from bytes in memory -/

theorem io_at {n : Nat} {d a r : B} {p : Nat} (h : d.drop p = a ++ r) (ha : a.length = n) : ioRead (n : Int) (d, p) = (.ok a, d, p + n) := by
  unfold ioRead
  rw [if_neg (by omega)]
  simp [h, ← ha]
theorem next_at {d a r : B} {p : Nat} (h : d.drop p = a ++ r) : d.drop (p + a.length) = r := by rw [← List.drop_drop, h, List.drop_left]
theorem exact_at {n : Nat} {d a r : B} {p : Nat} (h : d.drop p = a ++ r) (ha : a.length = n) : readExact ioRead (n : Int) (d, p) = (.ok a, d, p + n) := by
  unfold readExact
  rw [bind_run, io_at h ha]
  dsimp only
  unfold readMore
  rw [if_neg (by omega)]; rfl
theorem null_at (crc32 : B → Int → Int) : ∀ (name : B) (d r : B) (p k : Nat), d.drop p = name ++ 0 :: r → 0 ∉ name → name.length < k → untilNull crc32 ioRead k none (d, p) = (.ok none, d, p + name.length + 1)
  | [], d, r, p, k + 1, h, _, _ => by
    unfold untilNull
    rw [bind_run, show (1 : Int) = ((1 : Nat) : Int) from rfl, io_at (n := 1) (a := [0]) (r := r) (by simpa using h) rfl]
    simp [pure_run]
  | c :: name, d, r, p, k + 1, h, h0, hk => by
    have hc : c ≠ 0 := fun e => h0 (by simp [e])
    unfold untilNull
    rw [bind_run, show (1 : Int) = ((1 : Nat) : Int) from rfl, io_at (n := 1) (a := [c]) (r := name ++ 0 :: r) (by simpa using h) rfl]
    dsimp only
    rw [if_neg (by simp [hc])]
    have := null_at crc32 name d r (p + 1) k (next_at (a := [c]) (by simpa using h)) (fun e => h0 (List.mem_cons_of_mem _ e)) (by simp at hk; omega)
    simp only [Option.map_none, this, List.length_cons]
    congr 2; omega
/-- What `GzipFile` and `compress` write first; `name` is empty for no name. -/
def headBytes (t x : Nat) (name : B) : B := [31, 139, 8, if name ≠ [] then 8 else 0] ++ le 4 t ++ [x, 255] ++ if name ≠ [] then name ++ [0] else []
theorem unle_one (b : Nat) (h : b < 256) : unle [b] = b := by simp [unle]
theorem head_read (crc32 : B → Int → Int) (repr : B → T) (fuel t x : Nat) (name r : B) (ht : t < 4294967296) (h0 : 0 ∉ name) (hf : name.length < fuel) :
    readHeader crc32 repr fuel ioRead (headBytes t x name ++ r, 0) = (.ok (some (t : Int)), headBytes t x name ++ r, (headBytes t x name).length) := by
  have h4 : (le 4 t).length = 4 := Wv.le_length 4 t
  obtain ⟨a, b, c, e, hle⟩ : ∃ a b c e, le 4 t = [a, b, c, e] := by
    rcases hl : le 4 t with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨e, _ | ⟨f, l⟩⟩⟩⟩⟩ <;> rw [hl] at h4 <;> simp at h4
    exact ⟨a, b, c, e, rfl⟩
  have ht' : unle [a, b, c, e] = t := by rw [← hle]; exact Wv.unle_le 4 t (by omega)
  generalize hd : headBytes t x name ++ r = d
  have h1 : d.drop 0 = [31, 139] ++ ([8, if name ≠ [] then 8 else 0, a, b, c, e, x, 255] ++ ((if name ≠ [] then name ++ [0] else []) ++ r)) := by
    rw [← hd]; simp [headBytes, hle]
  have e1 : ioRead 2 (d, 0) = (.ok [31, 139], d, 2) := io_at (n := 2) h1 rfl
  have h2 := next_at h1
  have e2 : readExact ioRead 8 (d, 2) = (.ok [8, if name ≠ [] then 8 else 0, a, b, c, e, x, 255], d, 10) := exact_at (n := 8) h2 rfl
  have h3 := next_at h2
  unfold readHeader
  simp only [bind_run, e1]
  rw [if_neg (by simp)]
  simp only [bind_run, ne_eq, not_true, if_false, e2]
  have n0 : num [8, if name ≠ [] then 8 else 0, a, b, c, e, x, 255] 0 1 = 8 := by simp [num, unle_one]
  have n1 : num [8, if name ≠ [] then 8 else 0, a, b, c, e, x, 255] 1 1 = if name ≠ [] then 8 else 0 := by simp only [num, List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero]; exact unle_one _ (by split <;> omega)
  have n2 : num [8, if name ≠ [] then 8 else 0, a, b, c, e, x, 255] 2 4 = t := by simp only [num, List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero]; exact ht'
  simp only [ne_eq] at n0 n1 n2
  simp only [n0, n1, n2, not_true, if_false]
  by_cases hn : name = []
  · subst hn
    simp [headBytes, hle, pure_run]
  · simp only [ne_eq, hn, not_false_eq_true, if_true, List.append_assoc] at h3
    have hnull := null_at crc32 name d r (0 + 2 + 8) fuel (by simpa using h3) h0 hf
    simp only [hn, not_false_eq_true, if_true, bind_run]
    rw [if_neg (by decide)]
    simp only [Nat.zero_add] at hnull
    simp only [bind_run, hnull, pure_run]
    simp [headBytes, hn, hle]; omega

/-! ### `decompress` -/

/-- The assumption about zlib: `z` is the raw stream of `d`; what is behind it is not used, and the state outside does not matter. -/
def Raw {U : Type} (inflate : Inflate U) (z d : B) : Prop := ∀ rest u, ∃ u', inflate (z ++ rest) u = (.ok (d, true, rest), u')
/-- The end of a member -/
def tailBytes (crc32 : B → Int → Int) (d : B) : B := le 4 (crc32 d 0).toNat ++ le 4 (d.length % 4294967296)
/-- One member of a file: the time, the byte of the level, the name, the data, its raw stream, and the number of bytes of 0 behind it -/
structure Mb where
  time : Nat
  level : Nat
  name : B
  data : B
  raw : B
  pad : Nat
def Mb.bytes (crc32 : B → Int → Int) (m : Mb) : B := headBytes m.time m.level m.name ++ m.raw ++ tailBytes crc32 m.data ++ List.replicate m.pad 0
def Mb.good {U : Type} (inflate : Inflate U) (m : Mb) : Prop := m.time < 4294967296 ∧ 0 ∉ m.name ∧ Raw inflate m.raw m.data
theorem and_mask (n : Nat) : andI (n : Int) 0xffffffff = ((n % 4294967296 : Nat) : Int) := by
  show ((n &&& 4294967295 : Nat) : Int) = _
  rw [show 4294967295 = 2 ^ 32 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
theorem num_tail (crc32 : B → Int → Int) (d r : B) (h : crc32 d 0 < 4294967296) : num (tailBytes crc32 d ++ r) 0 4 = (crc32 d 0).toNat ∧ num (tailBytes crc32 d ++ r) 4 4 = d.length % 4294967296 := by
  unfold tailBytes num
  constructor
  · rw [List.drop_zero, List.append_assoc, List.take_left' (Wv.le_length 4 _)]; exact Wv.unle_le 4 _ (by omega)
  · rw [List.append_assoc, List.drop_left' (Wv.le_length 4 _), List.take_left' (Wv.le_length 4 _)]; exact Wv.unle_le 4 _ (by omega)
theorem strip_pad (n : Nat) (r : B) (h : r.head? ≠ some 0) : lstrip0 (List.replicate n 0 ++ r) = r := by
  induction n with
  | zero => cases r with
    | nil => rfl
    | cons c r => simp only [lstrip0, List.replicate_zero, List.nil_append]; rw [List.dropWhile_cons_of_neg]; simpa using h
  | succ n ih => simp only [List.replicate_succ, List.cons_append, lstrip0] at *; rw [List.dropWhile_cons_of_pos (by simp)]; exact ih
/-- Members one after another, each with any number of bytes of 0 behind it, are decompressed to their data one after another. `f` has enough passes. -/
def RoundLaw (f : ∀ {U : Type}, (B → Int → Int) → (B → T) → Inflate U → Nat → B → M U B) : Prop :=
  ∀ (U : Type) (crc32 : B → Int → Int) (repr : B → T) (inflate : Inflate U), (∀ d, 0 ≤ crc32 d 0 ∧ crc32 d 0 < 4294967296) →
  ∀ (l : List Mb) (fuel : Nat), (∀ m ∈ l, m.good inflate) → l.length < fuel → ∀ u, (f crc32 repr inflate fuel (l.flatMap (Mb.bytes crc32)) u).1 = .ok (l.flatMap (·.data))
theorem members_eq {U : Type} (crc32 : B → Int → Int) (repr : B → T) (inflate : Inflate U) (hc : ∀ d, 0 ≤ crc32 d 0 ∧ crc32 d 0 < 4294967296) :
    ∀ (l : List Mb) (fuel : Nat) (done : List B), (∀ m ∈ l, m.good inflate) → l.length < fuel → ∀ u, (members crc32 repr inflate fuel done (l.flatMap (Mb.bytes crc32)) u).1 = .ok (done.flatten ++ l.flatMap (·.data))
  | [], k + 1, done, _, _, u => by
    have key : members crc32 repr inflate (k + 1) done [] u = (.ok done.flatten, u) := by
      refine ((member_only crc32 repr inflate k (done, []) u _).1 ?_).symm
      have : headOf crc32 repr [] = (.ok none, [], 0) := rfl
      simp only [MemberSteps, this]; rfl
    show (members crc32 repr inflate (k + 1) done [] u).1 = _
    rw [key]; simp
  | m :: l, k + 1, done, hg, hk, u => by
    obtain ⟨h1, h2, h3⟩ := hg m List.mem_cons_self
    have ih := members_eq crc32 repr inflate hc l k (done ++ [m.data]) (fun m hm => hg m (List.mem_cons_of_mem _ hm)) (by simp at hk; omega)
    generalize hr : l.flatMap (Mb.bytes crc32) = rest at ih
    have hhead : rest.head? ≠ some 0 := by
      rw [← hr]; cases l with
      | nil => simp
      | cons a l => simp [Mb.bytes, headBytes]
    have hd : (m :: l).flatMap (Mb.bytes crc32) = headBytes m.time m.level m.name ++ (m.raw ++ (tailBytes crc32 m.data ++ (List.replicate m.pad 0 ++ rest))) := by
      simp only [List.flatMap_cons, hr, Mb.bytes, List.append_assoc]
    generalize hD : (m :: l).flatMap (Mb.bytes crc32) = D at hd ⊢
    obtain ⟨u', hi⟩ := h3 (tailBytes crc32 m.data ++ (List.replicate m.pad 0 ++ rest)) u
    have hlen : (tailBytes crc32 m.data).length = 8 := by simp [tailBytes, Wv.le_length]
    obtain ⟨n1, n2⟩ := num_tail crc32 m.data (List.replicate m.pad 0 ++ rest) (hc _).2
    have key : members crc32 repr inflate (k + 1) done D u = members crc32 repr inflate k (done ++ [m.data]) rest u' := by
      refine ((member_only crc32 repr inflate k (done, _) u _).1 ?_).symm
      have hh := head_read crc32 repr (D.length + 2) m.time m.level m.name (m.raw ++ (tailBytes crc32 m.data ++ (List.replicate m.pad 0 ++ rest))) h1 h2 (by
        rw [hd]; simp only [headBytes, List.length_append]; split <;> simp_all <;> omega)
      rw [← hd] at hh
      simp only [MemberSteps, headOf, hh]
      rw [hd, List.drop_left, hi, then_ok]
      dsimp only
      rw [if_neg (by simp [hlen]), if_neg (by rw [n1]; have := (hc m.data).1; omega), if_neg (by rw [n2, and_mask]; simp), List.drop_left' hlen, strip_pad _ _ hhead]
      rcases members crc32 repr inflate k (done ++ [m.data]) rest u' with ⟨e | a, s⟩
      · exact (then_error _ _ _ _).2 rfl
      · exact (then_ok _ _ _ _).2 rfl
    rw [key, ih]; simp
theorem round_law : RoundLaw decompress := fun U crc32 repr inflate hc l fuel hg hf u => by
  unfold decompress; rw [members_eq crc32 repr inflate hc l fuel [] hg hf u]; simp

/-! ### `compress`, and a wrong end -/

/-- What `zlib.compress(d, level, 31)` gives: a header with no name and the time 0, whose byte 8 is any, the raw stream, the crc and the size -/
def Whole {U : Type} (crc32 : B → Int → Int) (inflate : Inflate U) (zc : B → Int → Int → M U B) : Prop :=
  ∀ d l u, ∃ x o raw u', x < 256 ∧ Raw inflate raw d ∧ zc d l 31 u = (.ok ([31, 139, 8, 0, 0, 0, 0, 0, x, o] ++ raw ++ tailBytes crc32 d), u')
theorem secs_range (m : Int) : 0 ≤ (Tm.int m).secs ∧ (Tm.int m).secs < 4294967296 := by simp only [Tm.secs]; split <;> omega
/-- `decompress(compress(d, level, mtime=m)) == d` for any int `m` -/
def OneShotLaw (comp : ∀ {U : Type}, (B → Int → Int → M U B) → M U Tm → B → Int → Option Tm → M U B) : Prop :=
  ∀ (U : Type) (crc32 : B → Int → Int) (repr : B → T) (inflate : Inflate U) (zc : B → Int → Int → M U B) (now : M U Tm), (∀ d, 0 ≤ crc32 d 0 ∧ crc32 d 0 < 4294967296) → Whole crc32 inflate zc →
  ∀ d l m u, ∃ b u', comp zc now d l (some (.int m)) u = (.ok b, u') ∧ ∀ fuel, 1 < fuel → ∀ v, (decompress crc32 repr inflate fuel b v).1 = .ok d
theorem oneShot_law : OneShotLaw compress := by
  intro U crc32 repr inflate zc now hc hz d l m u
  obtain ⟨x, o, raw, u', hx, hr, he⟩ := hz d l u
  refine ⟨(Mb.mk (Tm.int m).secs.toNat x [] d raw 0).bytes crc32, u', ?_, fun fuel hf v => ?_⟩
  · show compress zc now d l (some (.int m)) u = _
    simp only [compress, bind_run, he, pure_run, lift, stamp_eq]
    simp [secs_range m, hx, Mb.bytes, headBytes]
  · have := round_law U crc32 repr inflate hc [⟨(Tm.int m).secs.toNat, x, [], d, raw, 0⟩] fuel (by
      intro a ha; simp only [List.mem_singleton] at ha; subst ha
      exact ⟨by have := secs_range m; show (Tm.int m).secs.toNat < _; omega, by simp, hr⟩) (by simpa using hf) v
    simpa using this
theorem le_unle : ∀ b : B, (∀ x ∈ b, x < 256) → le b.length (unle b) = b
  | [], _ => rfl
  | a :: b, h => by
    have ha := h a List.mem_cons_self
    simp only [List.length_cons, le, unle]
    rw [show (a + 256 * unle b) % 256 = a from by omega, show (a + 256 * unle b) / 256 = unle b from by omega, le_unle b fun x hx => h x (List.mem_cons_of_mem _ hx)]
/-- Any other eight bytes in place of the crc and the size are refused, whatever is behind them: as a wrong crc if one of the first four is changed, else as a wrong length. -/
def RefuseLaw (f : ∀ {U : Type}, (B → Int → Int) → (B → T) → Inflate U → Nat → B → M U B) : Prop :=
  ∀ (U : Type) (crc32 : B → Int → Int) (repr : B → T) (inflate : Inflate U), (∀ d, 0 ≤ crc32 d 0 ∧ crc32 d 0 < 4294967296) →
  ∀ (m : Mb) (t rest : B) (fuel : Nat), m.good inflate → t.length = 8 → (∀ x ∈ t, x < 256) → t ≠ tailBytes crc32 m.data → 0 < fuel → ∀ u,
    (f crc32 repr inflate fuel (headBytes m.time m.level m.name ++ m.raw ++ t ++ rest) u).1 = .error (badGz (if t.take 4 ≠ le 4 (crc32 m.data 0).toNat then "CRC check failed" else "Incorrect length of data produced"))
theorem refuse_law : RefuseLaw decompress := by
  intro U crc32 repr inflate hc m t rest fuel ⟨h1, h2, h3⟩ hl hb hne hf u
  obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
  obtain ⟨u', hi⟩ := h3 (t ++ rest) u
  generalize hD : headBytes m.time m.level m.name ++ m.raw ++ t ++ rest = D
  have hd : D = headBytes m.time m.level m.name ++ (m.raw ++ (t ++ rest)) := by rw [← hD]; simp only [List.append_assoc]
  have hh := head_read crc32 repr (D.length + 2) m.time m.level m.name (m.raw ++ (t ++ rest)) h1 h2 (by
    rw [hd]; simp only [headBytes, List.length_append]; split <;> simp_all <;> omega)
  rw [← hd] at hh
  have n1 : num (t ++ rest) 0 4 = unle (t.take 4) := by unfold num; rw [List.drop_zero, List.take_append_of_le_length (by omega)]
  have n2 : num (t ++ rest) 4 4 = unle (t.drop 4) := by unfold num; rw [List.drop_append_of_le_length (by omega), List.take_left' (by simp; omega)]
  have l1 := le_unle (t.take 4) fun x hx => hb x (List.mem_of_mem_take hx)
  have l2 := le_unle (t.drop 4) fun x hx => hb x (List.mem_of_mem_drop hx)
  rw [show (t.take 4).length = 4 from by simp; omega] at l1
  rw [show (t.drop 4).length = 4 from by simp; omega] at l2
  have key : ∀ e, MemberSteps crc32 repr inflate (members crc32 repr inflate k) ([], D) u (.error e, u') → (decompress crc32 repr inflate (k + 1) D u).1 = .error e := by
    intro e h; have : members crc32 repr inflate (k + 1) [] D u = _ := ((member_only crc32 repr inflate k ([], D) u _).1 h).symm
    show (members crc32 repr inflate (k + 1) [] D u).1 = _; rw [this]
  apply key
  simp only [MemberSteps, headOf, hh]
  rw [hd, List.drop_left, hi, then_ok]
  dsimp only
  rw [if_neg (by simp [hl]), n1, n2]
  have hc0 := (hc m.data).1
  by_cases h : t.take 4 = le 4 (crc32 m.data 0).toNat
  · have hx : unle (t.take 4) = (crc32 m.data 0).toNat := by rw [h]; exact Wv.unle_le 4 _ (by have := (hc m.data).2; omega)
    rw [if_neg (by rw [hx]; omega), if_pos ?_, if_neg (by simp [h])]
    · rfl
    · intro h'
      rw [and_mask] at h'
      apply hne
      rw [tailBytes, ← h, ← Int.ofNat.inj h', l2, List.take_append_drop]
  · rw [if_pos ?_, if_pos h]
    · rfl
    · intro h'
      apply h; rw [← l1, show unle (t.take 4) = (crc32 m.data 0).toNat from by omega]

/-! ### `GzipFile` as a writer -/

/-- What the compressor `c` gives for pieces, one after another; it may look at all pieces before -/
def outs (c : List B → B → B) : List B → List B → B
  | _, [] => []
  | l, d :: r => c l d ++ outs c (l ++ [d]) r
/-- A file of bytes that takes all that is written; a compressor that gives any bytes for a piece, by the pieces before it, and at the end; a buffer that has nothing left -/
structure Sound {O : Type} (W : GW (B × List B) O) (p : Nat) (c : List B → B → B) (e : List B → B) : Prop where
  write : ∀ d u, W.write p d u = (.ok (), u.1 ++ d, u.2)
  comp : ∀ o d u, W.comp o d u = (.ok (c u.2 d), u.1, u.2 ++ [d])
  flush : ∀ o u, W.cflush o none u = (.ok (e u.2), u)
  bflush : ∀ b s, W.bflush b s = (.ok (), s)
/-- The header, then the pieces as the buffer gives them to `_write_raw`, then what `close` writes -/
def pieces {U O : Type} (W : GW U O) : List B → H U O Unit
  | [] => return ()
  | d :: r => do let _ ← writeRaw W (.ok d); pieces W r
def written {U O : Type} (W : GW U O) (level : Int) (p : Nat) (l : List B) : H U O Unit := do writeHeader W level; pieces W l; tail W p
/-- An object as `__init__` makes it for writing, before the header -/
def Fresh {O U : Type} (W : GW U O) (g : Gz O) (p : Nat) (n : Name) (m : Int) : Prop :=
  g.fileobj = some p ∧ g.buffer ≠ none ∧ g.compress ≠ none ∧ g.name = some n ∧ g.wmtime = some (some (.int m)) ∧ g.crc = some (W.crc32 [] 0) ∧ g.size = some 0 ∧ g.offset ≠ none
def xfl (level : Int) : Nat := if level = 9 then 2 else if level = 1 then 4 else 0
/-- The file is one member: the header with the time, the level and the name; the streams of the pieces; the crc and the size of all data. -/
def WrittenLaw (f : ∀ {U O : Type}, GW U O → Int → Nat → List B → H U O Unit) : Prop :=
  ∀ (O : Type) (W : GW (B × List B) O) (p : Nat) (c : List B → B → B) (e : List B → B), Sound W p c e → (∀ a b, W.crc32 b (W.crc32 a 0) = W.crc32 (a ++ b) 0) → W.crc32 [] 0 = 0 → (∀ d, 0 ≤ W.crc32 d 0 ∧ W.crc32 d 0 < 4294967296) →
  ∀ g n m level l (u : B), Fresh W g p n m → [] ∉ l → ∃ g', f W level p l (g, u, []) = (.ok (), g', u ++ (Mb.mk (Tm.int m).secs.toNat (xfl level) (headName W n) l.flatten (outs c [] l ++ e l) 0).bytes W.crc32, l)
section
variable {O : Type} {W : GW (B × List B) O} {p : Nat} {c : List B → B → B} {e : List B → B}
theorem put_run (hs : Sound W p c e) (d : B) (g : Gz O) (hg : g.fileobj = some p) (u : B × List B) : onFile "write" (fun p => W.write p d) (g, u) = (.ok (), g, u.1 ++ d, u.2) := by
  simp only [onFile, bind_run, self_, hg, low, hs.write]
theorem header_run (hs : Sound W p c e) (level : Int) (g : Gz O) (n : Name) (m : Int) (hg : g.fileobj = some p) (hn : g.name = some n) (ht : g.wmtime = some (some (.int m))) (u : B × List B) :
    writeHeader W level (g, u) = (.ok (), g, u.1 ++ headBytes (Tm.int m).secs.toNat (xfl level) (headName W n), u.2) := by
  symm
  refine (headerOut_only W level (g, u) _).1 ?_
  simp only [HeaderOutSteps, OnFile, hg, Has, hn, ht, Wv.Sub, hs.write]
  have hr := secs_range m
  simp only [Prod.mk.injEq, reduceCtorEq, false_and, false_implies, implies_true, true_and, and_imp, forall_eq']
  intros
  rw [if_neg (by simpa using hr)]
  intros
  by_cases h : headName W n = []
  · simp only [h, ne_eq, not_true, if_false, headBytes, xfl]
    simp [List.append_assoc]; rfl
  · simp only [h, ne_eq, not_false_eq_true, if_true, headBytes, xfl]
    intros
    simp [List.append_assoc]; rfl
theorem pieces_run (hs : Sound W p c e) (hc : ∀ a b, W.crc32 b (W.crc32 a 0) = W.crc32 (a ++ b) 0) : ∀ (l done : List B) (g : Gz O) (u : B), [] ∉ l → g.fileobj = some p → g.compress ≠ none → g.offset ≠ none →
    g.crc = some (W.crc32 done.flatten 0) → g.size = some (done.flatten.length : Int) →
    ∃ g', pieces W l (g, u, done) = (.ok (), g', u ++ outs c done l, done ++ l) ∧ g'.fileobj = some p ∧ g'.compress ≠ none ∧ g'.buffer = g.buffer ∧ g'.crc = some (W.crc32 (done ++ l).flatten 0) ∧ g'.size = some ((done ++ l).flatten.length : Int)
  | [], done, g, u, _, h1, h2, h3, h4, h5 => ⟨g, by simp [pieces, pure_run, outs], h1, h2, rfl, by simpa using h4, by simpa using h5⟩
  | d :: r, done, g, u, h0, h1, h2, h3, h4, h5 => by
    obtain ⟨o, ho⟩ := Option.ne_none_iff_exists'.1 h2
    obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.1 h3
    have hd : d ≠ [] := fun h => h0 (by simp [h])
    let g1 : Gz O := { g with size := some (((done ++ [d]).flatten.length : Nat) : Int), crc := some (W.crc32 (done ++ [d]).flatten 0), offset := some (k + d.length) }
    have hw : writeRaw W (.ok d) (g, u, done) = (.ok (d.length : Int), g1, u ++ c done d, done ++ [d]) := by
      simp only [writeRaw, bind_run, lift, hd, if_false, onFile, self_, h1, low, pure_run, attr, ho, hs.comp, hs.write, h5, set_, h4, hk, hc]
      simp [g1, h1, ho]
    obtain ⟨g', e1, e2, e3, e4, e5, e6⟩ := pieces_run hs hc r (done ++ [d]) g1 (u ++ c done d) (fun h => h0 (List.mem_cons_of_mem _ h)) h1 (by simpa [g1] using h2) (by simp [g1]) rfl rfl
    refine ⟨g', ?_, e2, e3, e4, by simpa using e5, by simpa using e6⟩
    simp only [pieces, bind_run, hw, e1]
    simp [outs]
end
theorem written_law : WrittenLaw written := by
  intro O W p c e hs hc h00 hr g n m level l u ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ hl
  obtain ⟨g', e1, e2, e3, e4, e5, e6⟩ := pieces_run hs hc l [] g (u ++ headBytes (Tm.int m).secs.toNat (xfl level) (headName W n)) hl g1 g3 g8 (by simpa using g6) (by simpa using g7)
  obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 g2
  obtain ⟨o, ho⟩ := Option.ne_none_iff_exists'.1 e3
  refine ⟨g', ?_⟩
  simp only [written, bind_run, header_run hs level g n m g1 g4 g5, e1]
  symm
  refine (tail_only W p _ _).1 ?_
  simp only [List.nil_append] at e5 e6
  have hr' := hr l.flatten
  have hs' : ¬¬(0 ≤ andI (l.flatten.length : Int) 4294967295 ∧ andI (l.flatten.length : Int) 4294967295 < 4294967296) := by rw [and_mask]; omega
  simp only [TailSteps, OnBuf, e4, hb, hs.bflush, then_ok, Has, ho, e5, e6, Wv.Sub, hs.write, hs.flush, Prod.mk.injEq, reduceCtorEq, false_and, false_implies, implies_true, true_and, and_imp, forall_eq', Except.ok.injEq]
  intros
  rw [if_neg (by simpa using hr')]
  intros
  rw [if_neg hs']
  intros
  subst_vars
  simp only [Mb.bytes, tailBytes, and_mask, Int.toNat_natCast, List.nil_append, List.append_assoc, List.replicate_zero, List.append_nil]
  rfl
end PyLean.TextLibs.Gz
