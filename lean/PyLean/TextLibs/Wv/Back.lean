import PyLean.TextLibs.Wv.Mem

/-! `Wave_read` over a file as `Wave_write` leaves it: every sequence of `readframes`, `setpos`, `rewind` and `tell` gives what the audio says. -/

namespace PyLean.TextLibs.Wv

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Tb

section
variable {U : Type}
theorem try_ok {α : Type} {m : M U α} {f : PyExc → Option (M U α)} {s v : U} {a : α} (h : m s = (.ok a, v)) : tryX m f s = (.ok a, v) := by unfold tryX; rw [h]
theorem try_err {α : Type} {m k : M U α} {f : PyExc → Option (M U α)} {s v : U} {e : PyExc} (h : m s = (.error e, v)) (hf : f e = some k) : tryX m f s = k v := by unfold tryX; rw [h]; simp only [hf]
/-- A read of `n` bytes that is not the last of an odd size -/
theorem cread {F : In U} {c : Chunk} {u v : U} {x : B} {n t : Nat} (hc : c.closed = false) (ht : c.sizeRead = t) (hn : 0 < n) (hx : x.length = n) (hs : (t : Int) + n ≤ c.size) (ho : (t : Int) + n = c.size → c.size % 2 = 0)
    (h : F.read n u = (.ok x, v)) : chunkRead F n (c, u) = (.ok x, { c with sizeRead := (t + n : Nat) }, v) := by
  refine ((chunkRead_only F _ _ _).1 ?_).symm
  unfold ReadSteps ReadThen
  simp only [hc, ht, Bool.false_eq_true, if_false]
  rw [if_neg (by omega), if_pos (by omega), sub_ok h]
  rw [if_neg (by rw [hx]; intro h; have := ho (by omega); omega), hx]
  simp [Ret]
/-- The last read of an odd size takes one byte more. -/
theorem cread_odd {F : In U} {c : Chunk} {u v v' : U} {x : B} {y n t : Nat} {m : Int} (hc : c.closed = false) (ha : c.align = true) (ht : c.sizeRead = t) (hn : 0 < n) (hx : x.length = n) (hs : (t : Int) + n = c.size) (ho : c.size % 2 = 1)
    (hm : m < 0 ∨ (n : Int) ≤ m) (h : F.read n u = (.ok x, v)) (h1 : F.read 1 v = (.ok [y], v')) : chunkRead F m (c, u) = (.ok x, { c with sizeRead := (t + n + 1 : Nat) }, v') := by
  refine ((chunkRead_only F _ _ _).1 ?_).symm
  unfold ReadSteps ReadThen
  simp only [hc, ht, Bool.false_eq_true, if_false]
  have e : (if 0 ≤ m ∧ m ≤ c.size - t then m else c.size - t) = n := by split <;> omega
  rw [if_neg (by omega), e, sub_ok h, if_pos ⟨by omega, ha, ho⟩, sub_ok h1]
  simp [Ret, ← hs]
/-- Nothing after the end -/
theorem cread_end {F : In U} {c : Chunk} {u : U} (hc : c.closed = false) (hs : c.size ≤ c.sizeRead) (m : Int) : chunkRead F m (c, u) = (.ok [], c, u) := by
  refine ((chunkRead_only F _ _ _).1 ?_).symm
  unfold ReadSteps ReadThen
  simp only [hc, Bool.false_eq_true, if_false]
  rw [if_pos (by omega)]; exact rfl
/-- More than there is, or a negative number, is all that is left. -/
theorem cread_clip {F : In U} {c : Chunk} {u : U} {n : Nat} {m : Int} (hc : c.closed = false) (hn : c.size - c.sizeRead = n) (h0 : 0 < n) (hm : m < 0 ∨ (n : Int) ≤ m) : chunkRead F m (c, u) = chunkRead F n (c, u) := by
  have h1 := (chunkRead_only F m (c, u) _).2 rfl
  have : ReadSteps F n (c, u) (chunkRead F m (c, u)) := by
    revert h1; unfold ReadSteps ReadThen
    simp only [hc, Bool.false_eq_true, if_false, hn]
    generalize chunkRead F m (c, u) = X
    have h0 : ¬(n : Int) ≤ 0 := by omega
    have e1 : (if 0 ≤ m ∧ m ≤ (n : Int) then m else (n : Int)) = n := by split <;> omega
    have e2 : (if 0 ≤ (n : Int) ∧ (n : Int) ≤ (n : Int) then (n : Int) else (n : Int)) = n := by split <;> rfl
    simp only [h0, if_false, e1, e2]
    exact id
  exact (chunkRead_only F n (c, u) _).1 this
theorem unle_be (z : Nat) (h : z < 2 ^ 32) : unle ((le 4 z).take 4) = z := by rw [show (le 4 z).take 4 = le 4 z from rfl]; exact unle_le 4 z (by simpa using h)
/-- A header with its size lowest byte first -/
theorem cinit {F : In U} {u u1 u2 : U} {nm : B} {z : Nat} {off : Option Int} (hn : nm.length = 4) (hz : z < 2 ^ 32) (h1 : F.read 4 u = (.ok nm, u1)) (h2 : F.read 4 u1 = (.ok (le 4 z), u2))
    (h3 : F.tell u2 = (.ok (off.getD 0), u2) ∧ off.isSome = true ∨ (∃ e, F.tell u2 = (.error e, u2) ∧ F.isOS e = true) ∧ off = none) :
    chunkInit F true false false u = (.ok { name := nm, size := z, offset := off }, u2) := by
  unfold chunkInit
  rw [bind_run, h1]; dsimp only
  rw [if_neg (by omega)]
  have hd : need F 4 (F.read 4) u1 = (.ok (le 4 z), u2) := by unfold need; rw [bind_run, try_ok h2]; dsimp only; rw [if_neg (by rw [le_length]; omega)]; rfl
  rw [bind_run, hd]; dsimp only
  rw [bind_run]
  rcases h3 with ⟨h3, h4⟩ | ⟨⟨e, h3, h4⟩, h5⟩
  · obtain ⟨p, rfl⟩ := Option.isSome_iff_exists.1 h4
    rw [try_ok (a := some p) (v := u2) (by rw [bind_run, h3]; rfl)]
    simp [pure_run, unle_be z hz]
  · subst h5
    rw [try_err (k := pure none) (e := e) (v := u2) (by rw [bind_run, h3]) (by simp [h4])]
    simp [pure_run, unle_be z hz]
end

/-- The RIFF chunk of `S` bytes at `o` in the bytes `D`, after `t` bytes of it have been read, and the file as it is then -/
def rs (can : Bool) (D : B) (o S t : Nat) : Chunk × Mem := ({ name := cs "RIFF", size := S, sizeRead := t, offset := if can = true then some (o : Int) else none }, ⟨D, o + t⟩)
theorem mem_read (can : Bool) (a x b D : B) (p n : Nat) (hD : D = a ++ x ++ b) (hp : a.length = p) (hx : x.length = n) : (mem can).read n ⟨D, p⟩ = (.ok x, ⟨D, p + n⟩) := by
  subst hD hp hx
  simp only [mem]
  rw [if_neg (by omega)]
  have : ((a ++ x ++ b).drop a.length).take (x.length : Int).toNat = x := by rw [List.append_assoc, List.drop_left]; simp
  rw [this]
theorem rs_read (can : Bool) (a x b D : B) (o S t n : Nat) (hD : D = a ++ x ++ b) (hp : a.length = o + t) (hx : x.length = n) (hS : S % 2 = 0) (h0 : 0 < n) (hn : t + n ≤ S) :
    chunkRead (mem can).toIn n (rs can D o S t) = (.ok x, rs can D o S (t + n)) := by
  unfold rs
  rw [cread (t := t) rfl rfl h0 hx (by dsimp only; omega) (by dsimp only; omega) (mem_read can a x b D (o + t) n hD hp hx), Nat.add_assoc]
theorem rs_tell (can : Bool) (D : B) (o S t : Nat) : (Chunk.asIn (mem can).toIn).tell (rs can D o S t) = (.ok (t : Int), rs can D o S t) := rfl
theorem rs_seek (D : B) (o S t t' : Nat) (p w : Int) (h : p + (if w = 1 then (t : Int) else if w = 2 then (S : Int) else 0) = t') (h' : t' ≤ S) : chunkSeek (mem true).toIn p w (rs true D o S t) = (.ok (), rs true D o S t') := by
  refine ((chunkSeek_only (mem true).toIn (p, w) _ _).1 ?_).symm
  unfold SeekSteps rs
  refine ⟨fun h => by simp at h, fun st hst to hto => ?_⟩
  simp only [if_true, Option.some.injEq] at hst; subst hst
  dsimp only at hto
  rw [h] at hto; subst hto
  rw [if_pos (by dsimp only; omega)]
  refine (sub_ok (v := ⟨D, o + t'⟩) (a := ()) ?_).2 ?_
  · show (mem true).seek (some ((o : Int) + t')) 0 ⟨D, o + t⟩ = _
    simp only [mem, if_true, Option.getD_some, show ¬((0 : Int) = 1) by decide, show ¬((0 : Int) = 2) by decide, if_false]
    rw [if_neg (by omega), show ((0 : Int) + (o + t')).toNat = o + t' by omega]
  · exact rfl
theorem rs_noseek (D : B) (o S t : Nat) (p w : Int) : chunkSeek (mem false).toIn p w (rs false D o S t) = (.error (.named "OSError" "cannot seek"), rs false D o S t) := by
  refine ((chunkSeek_only (mem false).toIn (p, w) _ _).1 ?_).symm
  unfold SeekSteps rs
  exact ⟨fun _ => rfl, fun st hst => by simp at hst⟩
/-- A header inside of the RIFF chunk -/
theorem rs_init (can : Bool) (a nm b D : B) (o S t z : Nat) (hD : D = a ++ nm ++ le 4 z ++ b) (hp : a.length = o + t) (hn : nm.length = 4) (hS : S % 2 = 0) (ht : t + 8 ≤ S) (hz : z < 2 ^ 32) :
    chunkInit (Chunk.asIn (mem can).toIn) true false false (rs can D o S t) = (.ok { name := nm, size := z, offset := some ((t + 8 : Nat) : Int) }, rs can D o S (t + 8)) :=
  cinit hn hz (rs_read can a nm (le 4 z ++ b) D o S t 4 (by simp [hD]) hp hn hS (by decide) (by omega))
    (rs_read can (a ++ nm) (le 4 z) b D o S (t + 4) 4 hD (by simp; omega) (le_length _ _) hS (by decide) (by omega)) (.inl ⟨rs_tell can D o S (t + 4 + 4), rfl⟩)
/-- What is left of an even chunk inside of the RIFF chunk is skipped, over a seek or a read. -/
theorem rs_skip (can : Bool) (a x b D : B) (o S t n z q : Nat) (c : Chunk) (hc : c.closed = false) (hq : c.sizeRead = q) (hz : c.size = z) (hz2 : z % 2 = 0) (hoff : c.offset.isSome = true) (hzq : z = q + n) (hD : D = a ++ x ++ b)
    (hp : a.length = o + t) (hx : x.length = n) (hS : S % 2 = 0) (hn : t + n ≤ S) (h8 : n ≤ 8192) (fuel : Nat) (hf : 2 ≤ fuel) : ∃ c', chunkSkip (Chunk.asIn (mem can).toIn) fuel (c, rs can D o S t) = (.ok (), c', rs can D o S (t + n)) := by
  obtain ⟨p, hoff⟩ := Option.isSome_iff_exists.1 hoff
  cases can with
  | true =>
    refine ⟨{ c with sizeRead := c.sizeRead + n }, ((chunkSkip_only _ fuel () _ _).1 ?_).symm⟩
    unfold SkipSteps SkipThen
    simp only [hc, Bool.false_eq_true, if_false]
    refine ⟨fun h => by rw [hoff] at h; simp at h, fun p' _ m hm => ?_⟩
    have hm : m = n := by rw [hm, hz, hq, if_neg (by omega)]; omega
    subst hm
    rw [show (Chunk.asIn (mem true).toIn).seek (some (n : Int)) 1 (rs true D o S t) = (.ok (), rs true D o S (t + n)) from rs_seek D o S t (t + n) n 1 (by simp; omega) hn, tries_ok]
    rfl
  | false =>
    obtain ⟨fuel, rfl⟩ : ∃ m, fuel = m + 2 := ⟨fuel - 2, by omega⟩
    have go : ∀ R, SkipLoopThen (Chunk.asIn (mem false).toIn) (fuel + 2) (c, rs false D o S t) R (Ret R ()) → R = chunkSkip (Chunk.asIn (mem false).toIn) (fuel + 2) (c, rs false D o S t) := fun R hR => (chunkSkip_only _ (fuel + 2) () _ _).1 (by
      unfold SkipSteps SkipThen
      simp only [hc, Bool.false_eq_true, if_false]
      refine ⟨fun h => by rw [hoff] at h; simp at h, fun p' _ m hm => ?_⟩
      rw [show (Chunk.asIn (mem false).toIn).seek (some m) 1 (rs false D o S t) = _ from rs_noseek D o S t m 1, tries_error, if_pos (by decide)]
      exact hR)
    by_cases h0 : n = 0
    · subst h0
      refine ⟨c, (go _ ?_).symm⟩
      unfold SkipLoopThen WhileThen; dsimp only
      rw [if_pos (by omega)]; exact rfl
    · refine ⟨{ c with sizeRead := (q + n : Nat) }, (go _ ?_).symm⟩
      unfold SkipLoopThen WhileThen; dsimp only
      rw [if_neg (by omega), read_iff, show min 8192 (c.size - c.sizeRead) = (n : Int) by omega]
      rw [cread (F := Chunk.asIn (mem false).toIn) hc hq (by omega) hx (by omega) (by omega) (rs_read false a x b D o S t n hD hp hx hS (by omega) hn), then_ok, if_neg (by omega)]
      unfold WhileThen; dsimp only
      rw [if_pos (by omega)]; exact rfl
theorem num_at (a b : B) (i j x : Nat) (ha : a.length = i) (hx : x < 256 ^ j) : num (a ++ le j x ++ b) i j = x := by
  unfold num; subst ha
  rw [List.append_assoc, List.drop_left, List.take_left' (le_length j x), unle_le j x hx]

/-! ### The file of `wavBytes` -/

/-- Where the audio starts, counted from WAVE -/
def audioAt (f : Nat) : Nat := if f = 3 then 48 else 36
def fmtOf (f c r k : Nat) : Fmt := ⟨f, c, r, k⟩
/-- The object over `D` with the RIFF chunk at `o`, after `t` bytes of the audio of `L` bytes, at the frame `q` -/
def rd (can : Bool) (D : B) (o f c r k L t : Nat) (q : Int) (sk : Bool) : Rd × Mem :=
  ({ riff := (rs can D o (audioAt f + L + L % 2) (audioAt f + t)).1, data := { name := cs "data", size := L, sizeRead := t, offset := some (audioAt f : Int) }, fmt := fmtOf f c r k, nframes := (L / (c * k) : Nat), soundpos := q, seekNeeded := sk },
    ⟨D, o + (audioAt f + t)⟩)
theorem fmt_run (can : Bool) {f c r k : Nat} (g : Good f c r k) (D a b : B) (o S t : Nat) (hD : D = a ++ (le 2 f ++ le 2 c ++ le 4 r ++ le 4 (c * r * k) ++ le 2 (c * k) ++ le 2 (k * 8)) ++ b) (hp : a.length = o + t) (hS : S % 2 = 0) (ht : t + 16 ≤ S)
    (ch : Chunk) (hc : ch.closed = false) (h0 : ch.sizeRead = 0) (hz : ch.size = 16) :
    readFmt (Chunk.asIn (Chunk.asIn (mem can).toIn)) (ch, rs can D o S t) = (.ok (fmtOf f c r k), { ch with sizeRead := (16 : Nat) }, rs can D o S (t + 16)) := by
  have hcc : c < 2 ^ 16 := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right c (by have := g.form; omega)) g.frame
  have hrr : r < 2 ^ 32 := by
    refine Nat.lt_of_le_of_lt ?_ g.bytes
    rw [Nat.mul_assoc, Nat.mul_comm r k, ← Nat.mul_assoc]; exact Nat.le_mul_of_pos_left r (Nat.pos_of_ne_zero g.pos)
  have hfm := g.form
  have hch := g.chan
  let x : B := le 2 f ++ le 2 c ++ le 4 r ++ le 4 (c * r * k) ++ le 2 (c * k)
  have hx : x.length = 14 := by simp [x, le_length]
  have r1 : (Chunk.asIn (Chunk.asIn (mem can).toIn)).read 14 (ch, rs can D o S t) = (.ok x, { ch with sizeRead := (0 + 14 : Nat) }, rs can D o S (t + 14)) :=
    cread hc (by rw [h0]; rfl) (by decide) hx (by rw [hz]; decide) (by rw [hz]; decide) (rs_read can a x (le 2 (k * 8) ++ b) D o S t 14 (by simp [hD, x]) hp hx hS (by decide) (by omega))
  have r2 : (Chunk.asIn (Chunk.asIn (mem can).toIn)).read 2 ({ ch with sizeRead := (0 + 14 : Nat) }, rs can D o S (t + 14)) = (.ok (le 2 (k * 8)), { ch with sizeRead := (14 + 2 : Nat) }, rs can D o S (t + 14 + 2)) :=
    cread hc rfl (by decide) (le_length _ _) (by dsimp only; rw [hz]; decide) (by dsimp only; rw [hz]; decide) (rs_read can (a ++ x) (le 2 (k * 8)) b D o S (t + 14) 2 (by simp [hD, x]) (by simp [hx, hp]; omega) (le_length _ _) hS (by decide) (by omega))
  have n1 : num x 0 2 = f := num_at [] (le 2 c ++ le 4 r ++ le 4 (c * r * k) ++ le 2 (c * k)) 0 2 f rfl (by omega) |> fun h => by simpa [x] using h
  have n2 : num x 2 2 = c := num_at (le 2 f) (le 4 r ++ le 4 (c * r * k) ++ le 2 (c * k)) 2 2 c (le_length _ _) (by omega) |> fun h => by simpa [x] using h
  have n3 : num x 4 4 = r := num_at (le 2 f ++ le 2 c) (le 4 (c * r * k) ++ le 2 (c * k)) 4 4 r (by simp [le_length]) (by omega) |> fun h => by simpa [x] using h
  have n4 : num (le 2 (k * 8)) 0 2 = k * 8 := num_at [] [] 0 2 (k * 8) rfl (by omega) |> fun h => by simpa using h
  have need1 : ∀ {U : Type} (F : In U) (n : Nat) (i : Int) (u v : U) (d : B), F.read i u = (.ok d, v) → d.length = n → need F n (F.read i) u = (.ok d, v) := by
    intro U F n i u v d h hd; unfold need; rw [bind_run, try_ok h]; dsimp only; rw [if_neg (by omega)]; rfl
  unfold readFmt
  rw [bind_run, need1 _ 14 14 _ _ x r1 hx]; dsimp only
  rw [n1, if_neg (by omega), bind_run, need1 _ 2 2 _ _ _ r2 (le_length _ _)]; dsimp only
  rw [if_neg (by omega)]
  unfold readFmt.rest
  rw [n1, n2, n3, n4]
  rw [if_neg (by omega), if_neg (by omega), show (k * 8 + 7) / 8 = k by omega]
  rfl
theorem within_ok {U C α : Type} {c d : C} {m : M (C × U) α} {u v : U} {a : α} (h : m (c, u) = (.ok a, d, v)) : within c m u = (.ok (a, d), v) := by unfold within; rw [h]
theorem while_go {U β γ : Type} {body : β → M U (β ⊕ γ)} {n : Nat} {b b' : β} {u v : U} (h : body b u = (.ok (.inl b'), v)) : whileX body (n + 1) b u = whileX body n b' v := by rw [whileX, bind_run, h]
theorem while_end {U β γ : Type} {body : β → M U (β ⊕ γ)} {n : Nat} {b : β} {x : γ} {u v : U} (h : body b u = (.ok (.inr x), v)) : whileX body (n + 1) b u = (.ok x, v) := by rw [whileX, bind_run, h]; rfl
/-- The object that the constructor makes -/
theorem init_run (can : Bool) {f c r k : Nat} (g : Good f c r k) (d pre post : B) (hf : Fits f d.length) (n : Nat) (hn : 3 ≤ n) :
    let D := pre ++ wavBytes f c r k d ++ post
    readInit n (mem can).toIn ⟨D, pre.length⟩ = (.ok (rd can D (pre.length + 8) f c r k d.length 0 0 false).1, (rd can D (pre.length + 8) f c r k d.length 0 0 false).2) := by
  intro D
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  let L := d.length
  let S := audioAt f + L + L % 2
  let o := pre.length + 8
  have hS2 : S % 2 = 0 := by show (audioAt f + L + L % 2) % 2 = 0; unfold audioAt; split <;> omega
  have hSb : S < 2 ^ 32 := by have := hf; unfold Fits at this; show audioAt f + L + L % 2 < _; unfold audioAt; exact this
  have hfm := g.form
  let P : B := le 2 f ++ le 2 c ++ le 4 r ++ le 4 (c * r * k) ++ le 2 (c * k) ++ le 2 (k * 8)
  let G : B := if f = 3 then cs "fact" ++ le 4 4 ++ le 4 (L / (c * k)) else []
  let E : B := d ++ (if L % 2 = 1 then [0] else []) ++ post
  have hP : P.length = 16 := by simp [P, le_length]
  have hDD : D = pre ++ (cs "RIFF" ++ (le 4 S ++ (cs "WAVE" ++ (cs "fmt " ++ (le 4 16 ++ (P ++ (G ++ (cs "data" ++ (le 4 L ++ E))))))))) := by
    simp [D, wavBytes, headBytes, P, G, E, L, S, audioAt, List.append_assoc]
  have i0 : chunkInit (mem can).toIn true false false ⟨D, pre.length⟩ = (.ok (rs can D o S 0).1, (rs can D o S 0).2) := by
    refine cinit (U := Mem) (nm := cs "RIFF") (z := S) (off := if can = true then some (o : Int) else none) (u1 := ⟨D, pre.length + 4⟩) (u2 := ⟨D, pre.length + 4 + 4⟩) rfl hSb ?_ ?_ ?_
    · exact mem_read can pre (cs "RIFF") (le 4 S ++ (cs "WAVE" ++ (cs "fmt " ++ (le 4 16 ++ (P ++ (G ++ (cs "data" ++ (le 4 L ++ E)))))))) D _ 4 (by rw [hDD]; simp only [List.append_assoc]) rfl rfl
    · exact mem_read can (pre ++ cs "RIFF") (le 4 S) (cs "WAVE" ++ (cs "fmt " ++ (le 4 16 ++ (P ++ (G ++ (cs "data" ++ (le 4 L ++ E))))))) D _ 4 (by rw [hDD]; simp only [List.append_assoc]) (by simp [cs]) (le_length _ _)
    · cases can with
      | true => refine Or.inl (And.intro ?_ ?_) <;> rfl
      | false => refine Or.inr (And.intro (Exists.intro noSeek (And.intro ?_ ?_)) ?_) <;> first | rfl | decide
  have hSS : S = audioAt f + L + L % 2 := rfl
  have w0 : chunkRead (mem can).toIn 4 (rs can D o S 0) = (.ok (cs "WAVE"), rs can D o S 4) :=
    rs_read can (pre ++ cs "RIFF" ++ le 4 S) (cs "WAVE") (cs "fmt " ++ (le 4 16 ++ (P ++ (G ++ (cs "data" ++ (le 4 L ++ E)))))) D o S 0 4 (by rw [hDD]; simp only [List.append_assoc]) (by simp [cs, le_length, o]) rfl hS2 (by decide) (by rw [hSS]; unfold audioAt; split <;> omega)
  have h28 : 36 ≤ audioAt f := by unfold audioAt; split <;> omega
  let F' := Chunk.asIn (mem can).toIn
  have p1 : initPass (n + 3) F' none (rs can D o S 4) = (.ok (.inl (some (fmtOf f c r k))), rs can D o S 28) := by
    have a0 : (pre ++ cs "RIFF" ++ le 4 S ++ cs "WAVE").length = o + 4 := by simp [cs, le_length, o]
    have h1 := rs_init can (pre ++ cs "RIFF" ++ le 4 S ++ cs "WAVE") (cs "fmt ") (P ++ (G ++ (cs "data" ++ (le 4 L ++ E)))) D o S 4 16 (by rw [hDD]; simp only [List.append_assoc]) a0 rfl hS2 (by omega) (by decide)
    have a1 : (pre ++ cs "RIFF" ++ le 4 S ++ cs "WAVE" ++ cs "fmt " ++ le 4 16).length = o + (4 + 8) := by rw [List.length_append, List.length_append, a0, le_length]; rfl
    have h2 := fmt_run can g D (pre ++ cs "RIFF" ++ le 4 S ++ cs "WAVE" ++ cs "fmt " ++ le 4 16) (G ++ (cs "data" ++ (le 4 L ++ E))) o S (4 + 8) (by rw [hDD]; simp only [List.append_assoc, P]) a1 hS2 (by omega)
      { name := cs "fmt ", size := (16 : Nat), offset := some ((4 + 8 : Nat) : Int) } rfl rfl rfl
    obtain ⟨c3, h3⟩ := rs_skip can (pre ++ cs "RIFF" ++ le 4 S ++ cs "WAVE" ++ cs "fmt " ++ le 4 16 ++ P) [] (G ++ (cs "data" ++ (le 4 L ++ E))) D o S (4 + 8 + 16) 0 16 16 { name := cs "fmt ", size := (16 : Nat), sizeRead := (16 : Nat), offset := some ((4 + 8 : Nat) : Int) }
      rfl rfl rfl rfl rfl rfl (by rw [hDD]; simp only [List.append_assoc, List.nil_append]) (by rw [List.length_append, a1, hP]) rfl hS2 (by omega) (by decide) (n + 3) (by omega)
    unfold initPass
    rw [bind_run, try_ok (by rw [bind_run, h1]; rfl)]; dsimp only
    rw [if_pos rfl, bind_run, within_ok h2]; dsimp only
    rw [bind_run, within_ok h3]; rfl
  have p2 : f = 3 → initPass (n + 3) F' (some (fmtOf f c r k)) (rs can D o S 28) = (.ok (.inl (some (fmtOf f c r k))), rs can D o S 40) := by
    intro h3f
    have hG : G = cs "fact" ++ (le 4 4 ++ le 4 (L / (c * k))) := by simp [G, h3f]
    have h48 : audioAt f = 48 := by simp [audioAt, h3f]
    have a0 : (pre ++ cs "RIFF" ++ le 4 S ++ cs "WAVE" ++ cs "fmt " ++ le 4 16 ++ P).length = o + 28 := by simp [cs, le_length, o, hP]
    have h1 := rs_init can (pre ++ cs "RIFF" ++ le 4 S ++ cs "WAVE" ++ cs "fmt " ++ le 4 16 ++ P) (cs "fact") (le 4 (L / (c * k)) ++ (cs "data" ++ (le 4 L ++ E))) D o S 28 4 (by rw [hDD, hG]; simp only [List.append_assoc]) a0 rfl hS2 (by omega) (by decide)
    obtain ⟨c3, h3⟩ := rs_skip can (pre ++ cs "RIFF" ++ le 4 S ++ cs "WAVE" ++ cs "fmt " ++ le 4 16 ++ P ++ cs "fact" ++ le 4 4) (le 4 (L / (c * k))) (cs "data" ++ (le 4 L ++ E)) D o S (28 + 8) 4 4 0 { name := cs "fact", size := (4 : Nat), offset := some ((28 + 8 : Nat) : Int) }
      rfl rfl rfl rfl rfl rfl (by rw [hDD, hG]; simp only [List.append_assoc]) (by rw [List.length_append, List.length_append, a0, le_length]; simp [cs]) (le_length _ _) hS2 (by omega) (by decide) (n + 3) (by omega)
    unfold initPass
    rw [bind_run, try_ok (by rw [bind_run, h1]; rfl)]; dsimp only
    rw [if_neg (by decide), if_neg (by decide), bind_run, within_ok h3]; rfl
  have hGl : G.length = audioAt f - 36 := by
    simp only [G, audioAt]; split <;> simp [cs, le_length]
  have p3 : initPass (n + 3) F' (some (fmtOf f c r k)) (rs can D o S (audioAt f - 8)) = (.ok (.inr (some (fmtOf f c r k), some { name := cs "data", size := L, offset := some (audioAt f : Int) })), rs can D o S (audioAt f)) := by
    have h1 := rs_init can (pre ++ cs "RIFF" ++ le 4 S ++ cs "WAVE" ++ cs "fmt " ++ le 4 16 ++ P ++ G) (cs "data") E D o S (audioAt f - 8) L (by rw [hDD]; simp only [List.append_assoc]) (by simp [cs, le_length, o, hP, hGl]; omega) rfl hS2 (by omega) (by omega)
    rw [show audioAt f - 8 + 8 = audioAt f by omega] at h1
    unfold initPass
    rw [bind_run, try_ok (by rw [bind_run, h1]; rfl)]; dsimp only
    rw [if_neg (by decide), if_pos rfl, if_neg (by simp)]; rfl
  have loop : whileX (initPass (n + 3) F') (n + 3) none (rs can D o S 4) = (.ok (some (fmtOf f c r k), some { name := cs "data", size := L, offset := some (audioAt f : Int) }), rs can D o S (audioAt f)) := by
    rw [while_go p1]
    by_cases h3f : f = 3
    · rw [while_go (p2 h3f)]
      have : 40 = audioAt f - 8 := by simp [audioAt, h3f]
      rw [this]; exact while_end p3
    · have : 28 = audioAt f - 8 := by simp [audioAt, h3f]
      rw [this]; exact while_end p3
  have ins : inside (n + 3) (mem can).toIn (rs can D o S 0) = (.ok (some (fmtOf f c r k), some { name := cs "data", size := L, offset := some (audioAt f : Int) }), rs can D o S (audioAt f)) := by
    unfold inside; rw [bind_run, w0]; dsimp only; rw [if_neg (by simp)]; exact loop
  unfold readInit
  rw [bind_run, i0]; dsimp only
  rw [if_neg (by simp [rs]), bind_run]
  rw [show within (rs can D o S 0).1 (do let w ← chunkRead (mem can).toIn 4; if w ≠ cs "WAVE" then raise (werr "not a WAVE file") else whileX (initPass (n + 3) (Chunk.asIn (mem can).toIn)) (n + 3) none) (rs can D o S 0).2 =
    (.ok ((some (fmtOf f c r k), some { name := cs "data", size := L, offset := some (audioAt f : Int) }), (rs can D o S (audioAt f)).1), (rs can D o S (audioAt f)).2) from within_ok ins]
  dsimp only
  have hfr : (L : Int).fdiv ((c : Int) * k) = (L / (c * k) : Nat) := by rw [← Int.natCast_mul, Int.fdiv_eq_ediv_of_nonneg _ (by omega)]; rfl
  simp only [pure_run, rd, fmtOf, Prod.mk.injEq, Except.ok.injEq, Rd.mk.injEq, true_and, and_true, Nat.add_zero, hfr]
  repeat' apply And.intro
  all_goals rfl
end PyLean.TextLibs.Wv
