import PyLean.TextLibs.Zf.ExtLaw

/-!
Any calls of `read`, `read1`, `peek`, `seek` and `tell` on a stored member, compared with a place in its contents; and readers of `_SharedFile` that share one file.
-/

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace PyLean.TextLibs.Zf

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Tb
open PyLean.TextLibs.Wv (B le unle low self_ set_ num Sub)

section
variable {crc : B → Int → Int} {mods : Mods} {c pre post : B}
theorem tell_law {z : Ext Unit} {m : Mem} {p : Nat} (h : At crc c pre post z m p) : extTell (z, m) = (.ok (p : Int), z, m) := by
  obtain ⟨q, g, b⟩ := h
  have := (tell_proven z m).2.2 g.open_ (by rw [g.seek]) _ _ _ g.place
  rw [this]
  have h1 := g.left; have h2 := b.pos; have h3 := b.off
  congr 2
  omega
theorem read_law (hc : CrcOk crc) (fuel : Nat) (hf : c.length + 1 < fuel) (n : Option Int) (z : Ext Unit) (m : Mem) (p : Nat) (h : At crc c pre post z m p) :
    ∃ z' m', extRead (memW crc mods) fuel n (z, m) = (.ok (bioRead c p n), z', m') ∧ At crc c pre post z' m' (p + (bioRead c p n).length) := by
  have e : extRead (memW crc mods) fuel n (z, m) = readBody (memW crc mods) false fuel n (z, m) := by
    obtain ⟨q, g, _⟩ := h
    simp only [extRead, bind_run, self_, g.open_]; rfl
  rw [e]; exact body_law hc false (by simp) fuel hf n z m p h
theorem peek_law (hc : CrcOk crc) (fuel : Nat) (hf : c.length + 1 < fuel) (n : Int) (hn : 0 < n) (z : Ext Unit) (m : Mem) (p : Nat) (h : At crc c pre post z m p) :
    ∃ z' m' k, extPeek (memW crc mods) fuel n (z, m) = (.ok ((c.drop p).take k), z', m') ∧ At crc c pre post z' m' p ∧ min (min n 512) (c.length - p) ≤ (k : Int) ∧ k ≤ 512 := by
  -- the answer, from an object at `p` whose buffer has enough
  have see : ∀ (z : Ext Unit) (m : Mem) (q : Nat), G crc c pre post z m q → Bf c z q p → min n (c.length - p) ≤ (q : Int) - p → ∃ k : Nat, (z.buf.drop z.off).take 512 = (c.drop p).take k ∧ min (min n 512) (c.length - p) ≤ (k : Int) ∧ k ≤ 512 := by
    intro z m q g b h
    obtain ⟨hr, hpq⟩ := at_rest b g.le
    exact ⟨min 512 (q - p), by rw [hr, List.take_take], by omega, by omega⟩
  simp only [extPeek, bind_run, self_]
  by_cases h1 : n > (z.buf.length : Int) - z.off
  · obtain ⟨z', m', hr, q, g, b⟩ := read_law (mods := mods) hc fuel hf (some n) z m p h
    simp only [bioRead, if_neg (show ¬ n < 0 by omega)] at hr b
    have hp : p ≤ c.length := by obtain ⟨q, g, b⟩ := h; have := (at_rest b g.le).2; have := g.le; omega
    have hl : ((c.drop p).take n.toNat).length = min n.toNat (c.length - p) := by rw [List.length_take, List.length_drop]
    have b1 := b.len; have b3 := b.off; have b4 := b.pos; have hq := g.le
    simp only [if_pos h1, bind_run, hr, self_]
    by_cases h2 : ((c.drop p).take n.toNat).length > z'.off
    · simp only [if_pos h2, set_, pure_run]
      obtain ⟨hr', hpq⟩ := at_rest b hq
      have g2 : G crc c pre post { z' with buf := (c.drop p).take n.toNat ++ z'.buf.drop z'.off, off := 0 } m' q := ⟨g.1, g.2, g.3, g.4, g.5, g.6, g.7, g.8, g.9, g.10, g.11⟩
      have hbl : ((c.drop p).take n.toNat ++ z'.buf.drop z'.off).length = q - p := by rw [List.length_append, List.length_drop]; omega
      have b2 : Bf c { z' with buf := (c.drop p).take n.toNat ++ z'.buf.drop z'.off, off := 0 } q p := by
        refine ⟨by dsimp only; omega, ?_, by simp, by dsimp only; omega⟩
        dsimp only
        rw [hbl, show q - (q - p) = p by omega, hr', hl]
        by_cases h3 : n.toNat ≤ c.length - p
        · rw [show min n.toNat (c.length - p) = n.toNat by omega, seg, show n.toNat + (q - (p + n.toNat)) = q - p by omega]
        · have e : c.drop (p + min n.toNat (c.length - p)) = [] := List.drop_eq_nil_of_le (by omega)
          rw [e, List.take_nil, List.append_nil, List.take_of_length_le (by rw [List.length_drop]; omega), List.take_of_length_le (by rw [List.length_drop]; omega)]
      obtain ⟨k, e, hk⟩ := see _ _ _ g2 b2 (by omega)
      exact ⟨_, _, k, by dsimp only at e; rw [← e]; rfl, ⟨q, g2, b2⟩, hk⟩
    · simp only [if_neg h2, set_, pure_run]
      have g2 : G crc c pre post { z' with off := z'.off - ((c.drop p).take n.toNat).length } m' q := ⟨g.1, g.2, g.3, g.4, g.5, g.6, g.7, g.8, g.9, g.10, g.11⟩
      have b2 : Bf c { z' with off := z'.off - ((c.drop p).take n.toNat).length } q p := ⟨b.len, b.buf, by dsimp only; omega, by dsimp only; omega⟩
      obtain ⟨k, e, hk⟩ := see _ _ _ g2 b2 (by omega)
      exact ⟨_, _, k, by dsimp only at e; rw [← e]; rfl, ⟨q, g2, b2⟩, hk⟩
  · simp only [if_neg h1, pure_run]
    obtain ⟨q, g, b⟩ := h
    have b3 := b.off; have b4 := b.pos
    obtain ⟨k, e, hk⟩ := see _ _ _ g b (by omega)
    exact ⟨_, _, k, by rw [← e]; rfl, ⟨q, g, b⟩, hk⟩
/-- Where `seek` goes: the place from the start, the place or the end, moved into the contents -/
def goal (c : B) (p : Nat) (o w : Int) : Nat := min ((if w = 0 then 0 else if w = 1 then (p : Int) else c.length) + o).toNat c.length
theorem seek_law (fuel : Nat) (hf : 0 < fuel) (o w : Int) (hw : w ∈ [0, 1, 2]) (z : Ext Unit) (m : Mem) (p : Nat) (h : At crc c pre post z m p) :
    ∃ z' m', extSeek (memW crc mods) fuel o w (z, m) = (.ok (goal c p o w : Int), z', m') ∧ At crc c pre post z' m' (goal c p o w) := by
  have ht := tell_law h
  obtain ⟨q, g, b⟩ := h
  have hq := g.le; have b1 := b.len; have b3 := b.off; have b4 := b.pos
  have hgl : goal c p o w ≤ c.length := Nat.min_le_right ..
  have hg : (goal c p o w : Int) = max (min ((if w = 0 then o else if w = 1 then (p : Int) + o else c.length + o)) c.length) 0 := by
    unfold goal
    have : (if w = 0 then o else if w = 1 then (p : Int) + o else c.length + o) = (if w = 0 then 0 else if w = 1 then (p : Int) else c.length) + o := by split; omega; split <;> rfl
    rw [this]; omega
  have fin : ∀ z' m', At crc c pre post z' m' (goal c p o w) → ∃ z'' m'', extTell (z', m') = (.ok (goal c p o w : Int), z'', m'') ∧ At crc c pre post z'' m'' (goal c p o w) := fun z' m' h => ⟨z', m', tell_law h, h⟩
  simp only [extSeek, bind_run, self_, g.open_, g.seek, ht, g.place]
  have hw' : ¬(w ≠ 0 ∧ w ≠ 1 ∧ w ≠ 2) := by simp at hw; omega
  simp only [Bool.false_eq_true, Bool.true_eq_false, if_false, if_neg hw', bind_run, pure_run]
  rw [ht]
  simp only [← hg]
  generalize goal c p o w = t at *
  by_cases h1 : 0 ≤ (t : Int) - p + z.off ∧ (t : Int) - p + z.off < z.buf.length
  · rw [if_pos h1]; simp only [bind_run, set_]
    exact fin _ _ ⟨q, ⟨g.1, g.2, g.3, g.4, g.5, g.6, g.7, g.8, g.9, g.10, g.11⟩, ⟨b.len, b.buf, by dsimp only; omega, by dsimp only; omega⟩⟩
  · rw [if_neg h1]
    by_cases h2 : t = p
    · subst h2
      rw [if_neg (by simp), if_neg (by omega)]
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
      have : skip (memW crc mods) (f + 1) (f + 1) ((t : Int) - t) (z, m) = (.ok (), z, m) := by rw [skip, if_neg (by omega)]; rfl
      rw [bind_run, this]
      exact fin _ _ ⟨q, g, b⟩
    · rw [if_pos ⟨g.stored, by rw [g.plain]; rfl, by omega⟩]
      have hs : (memW crc mods).seek ((t : Int) - p - (z.buf.length - z.off)) (some 1) m = (.ok (), { m with pos := pre.length + t }) := by
        have := g.file; subst this
        have e : (memW crc mods).seek = (mem false).seek := rfl
        rw [e]; simp only [mem]
        rw [if_pos (by omega)]
        congr 2; omega
      simp only [bind_run, set_, low, hs]
      have hl := g.left; have hcl := g.cleft
      refine fin _ _ ⟨t, ⟨g.1, g.2, g.3, g.4, g.5, by omega, by dsimp only; omega, by dsimp only; omega, by rw [g.file], fun h => ?_, .inl rfl⟩, ⟨by simp, by simp, by simp, by simp⟩⟩
      have := of_decide_eq_true h; omega
/-- A call -/
inductive Op
  | read (n : Option Int) | read1 (n : Option Int) | peek (n : Int) | seek (o w : Int) | tell
/-- The methods of an object, each with an answer that is bytes or a number -/
structure ExtFns where
  init : T → Info → Option B → Bool → X Mem Unit Unit
  read : Option Int → X Mem Unit B
  read1 : Option Int → X Mem Unit B
  peek : Int → X Mem Unit B
  seek : Int → Int → X Mem Unit Int
  tell : X Mem Unit Int
def ExtFns.call (M : ExtFns) : Op → X Mem Unit (B ⊕ Int)
  | .read n => do return .inl (← M.read n)
  | .read1 n => do return .inl (← M.read1 n)
  | .peek n => do return .inl (← M.peek n)
  | .seek o w => do return .inr (← M.seek o w)
  | .tell => do return .inr (← M.tell)
/-- The outcomes of calls, one after another -/
def outs (M : ExtFns) : List Op → Ext Unit × Mem → List (Py (B ⊕ Int))
  | [], _ => []
  | o :: r, s => (M.call o s).1 :: outs M r (M.call o s).2
/-- What the calls give on the contents alone, from the place `p`: `read` and `read1` as `BytesIO`; `peek` some of the bytes that come next, at least as many as are wanted, but not more than 512 or than there are; a place out of the contents is moved to their start or end. -/
def Bio (c : B) : List Op → Nat → List (Py (B ⊕ Int)) → Prop
  | [], _, l => l = []
  | .read n :: r, p, l => ∃ t, l = .ok (.inl (bioRead c p n)) :: t ∧ Bio c r (p + (bioRead c p n).length) t
  | .read1 n :: r, p, l => ∃ t, l = .ok (.inl (bioRead c p n)) :: t ∧ Bio c r (p + (bioRead c p n).length) t
  | .peek n :: r, p, l => ∃ t k, l = .ok (.inl ((c.drop p).take k)) :: t ∧ min (min n 512) (c.length - p) ≤ (k : Int) ∧ k ≤ 512 ∧ Bio c r p t
  | .seek o w :: r, p, l => ∃ t, l = .ok (.inr (goal c p o w)) :: t ∧ Bio c r (goal c p o w) t
  | .tell :: r, p, l => ∃ t, l = .ok (.inr p) :: t ∧ Bio c r p t
/-- `peek` is asked for at least one byte, `seek` has a whence that exists. -/
def Op.ok : Op → Prop | .peek n => 0 < n | .seek _ w => w ∈ [0, 1, 2] | _ => True
/-- A stored member with the contents `c` in an archive in memory, at the start of its contents; its entry has the true sizes and crc, and there is no password: any calls give what they give on `c`. `crc` can be any function that goes on from the crc of what came before; `c` is below 2^31 bytes. -/
def StreamLaw (M : (B → Int → Int) → Mods → Nat → ExtFns) : Prop := ∀ crc mods c pre post i mode cf z l, CrcOk crc → c.length ≤ 2147483647 → i.ctype = 0 → i.csize = c.length → i.fsize = c.length → i.crc = some (crc c 0) → (∀ o ∈ l, Op.ok o) →
  ∀ fuel, c.length + 1 < fuel → let r := (M crc mods fuel).init mode i none cf (z, ⟨pre ++ c ++ post, pre.length⟩)
    r.1 = .ok () ∧ (z.closed = false → Bio c l 0 (outs (M crc mods fuel) l r.2))
def extM (crc : B → Int → Int) (mods : Mods) (fuel : Nat) : ExtFns :=
  let W := memW crc mods
  ⟨extInit W 0, extRead W fuel, extRead1 W fuel, extPeek W fuel, extSeek W fuel, extTell⟩
theorem outs_law (hc : CrcOk crc) (h31 : c.length ≤ 2147483647) (fuel : Nat) (hf : c.length + 1 < fuel) : ∀ (l : List Op) (z : Ext Unit) (m : Mem) (p : Nat), (∀ o ∈ l, Op.ok o) → At crc c pre post z m p → Bio c l p (outs (extM crc mods fuel) l (z, m))
  | [], _, _, _, _, _ => rfl
  | o :: r, z, m, p, hl, h => by
    have ho := hl o List.mem_cons_self
    have ih := outs_law hc h31 fuel hf r
    have hr := fun o ho => hl o (List.mem_cons_of_mem _ ho)
    cases o with
    | read n =>
      obtain ⟨z', m', e, h'⟩ := read_law (mods := mods) hc fuel hf n z m p h
      have e : (extM crc mods fuel).call (.read n) (z, m) = (.ok (.inl (bioRead c p n)), z', m') := by simp only [ExtFns.call, extM, bind_run, e]; rfl
      rw [outs, e]; exact ⟨_, rfl, ih _ _ _ hr h'⟩
    | read1 n =>
      obtain ⟨z', m', e, h'⟩ := body_law (mods := mods) hc true (fun _ => h31) fuel hf n z m p h
      have e : (extM crc mods fuel).call (.read1 n) (z, m) = (.ok (.inl (bioRead c p n)), z', m') := by simp only [ExtFns.call, extM, extRead1, bind_run, e]; rfl
      rw [outs, e]; exact ⟨_, rfl, ih _ _ _ hr h'⟩
    | peek n =>
      obtain ⟨z', m', k, e, h', hk⟩ := peek_law (mods := mods) hc fuel hf n ho z m p h
      have e : (extM crc mods fuel).call (.peek n) (z, m) = (.ok (.inl ((c.drop p).take k)), z', m') := by simp only [ExtFns.call, extM, bind_run, e]; rfl
      rw [outs, e]; exact ⟨_, k, rfl, hk.1, hk.2, ih _ _ _ hr h'⟩
    | seek o w =>
      obtain ⟨z', m', e, h'⟩ := seek_law (mods := mods) fuel (by omega) o w ho z m p h
      have e : (extM crc mods fuel).call (.seek o w) (z, m) = (.ok (.inr (goal c p o w)), z', m') := by simp only [ExtFns.call, extM, bind_run, e]; rfl
      rw [outs, e]; exact ⟨_, rfl, ih _ _ _ hr h'⟩
    | tell =>
      have e : (extM crc mods fuel).call .tell (z, m) = (.ok (.inr p), z, m) := by simp only [ExtFns.call, extM, bind_run, tell_law h]; rfl
      rw [outs, e]; exact ⟨_, rfl, ih _ _ _ hr h⟩
theorem stream_law : StreamLaw extM := by
  intro crc mods c pre post i mode cf z l hc h31 h1 h2 h3 h4 hl fuel hf
  have e : extInit (memW crc mods) 0 mode i none cf (z, ⟨pre ++ c ++ post, pre.length⟩) = (.ok (), { z with file := some 0, pwd := none, closeFile := cf, ctype := 0, cleft := c.length, left := c.length, dec := none, eof := false, buf := [], off := 0, newlines := none, mode := mode, name := i.name, ecrc := some (crc c 0), rcrc := some 0, seekable := true, place := some (pre.length, c.length, c.length), crc0 := some (0, some (crc c 0)), decr := none }, ⟨pre ++ c ++ post, pre.length⟩) := by
    simp [extInit, initSeek, initPwd, getDecompressor, checkCompression, bind_run, set_, low, h1, h2, h3, h4, memW, mem, tryX, self_, hc.1, pure_run, Wv.lift]
  refine ⟨by show (extInit _ _ _ _ _ _ _).1 = _; rw [e], fun hz => ?_⟩
  show Bio c l 0 (outs _ l (extInit _ _ _ _ _ _ _).2)
  rw [e]
  refine outs_law hc h31 fuel hf l _ _ 0 hl ⟨0, ⟨hz, rfl, rfl, rfl, rfl, by omega, by simp, by simp, rfl, fun h => by simp at h, .inr ⟨rfl, ?_⟩⟩, ⟨by simp, by simp, by simp, by simp⟩⟩
  rw [List.take_zero, hc.1]
end

/-! ### `_SharedFile` -/

/-- A call of a reader -/
inductive ShOp | read (n : Int) | seek (o w : Int) | tell
def shCall (rd : Int → M (Shared × Mem) B) (sk : Int → Int → M (Shared × Mem) Int) : ShOp → M (Shared × Mem) (B ⊕ Int)
  | .read n => do return .inl (← rd n)
  | .seek o w => do return .inr (← sk o w)
  | .tell => do return .inr (← shTell)
/-- Calls of the readers of one file, each with the number of its reader; the outcomes with the numbers -/
def shOuts (rd : Int → M (Shared × Mem) B) (sk : Int → Int → M (Shared × Mem) Int) : List (Nat × ShOp) → (Nat → Shared) → Mem → List (Nat × Py (B ⊕ Int))
  | [], _, _ => []
  | (i, o) :: l, r, m => let x := shCall rd sk o (r i, m); (i, x.1) :: shOuts rd sk l (fun j => if j = i then x.2.1 else r j) x.2.2
/-- The outcomes of one reader are those of its calls alone, wherever the file is at first. -/
def SharedLaw (rd : ShW Mem → Int → M (Shared × Mem) B) (sk : ShW Mem → Int → Int → M (Shared × Mem) Int) : Prop := ∀ (W : ShW Mem) disk, W.toFp = mem disk → (∀ m, W.enter m = (.ok (), m)) → (∀ m, W.exit m = (.ok (), m)) → (∀ m, W.writing m = (.ok false, m)) →
  ∀ (l : List (Nat × ShOp)) (r r' : Nat → Shared) d p p' i, r i = r' i → (shOuts (rd W) (sk W) l r ⟨d, p⟩).filter (·.1 == i) = shOuts (rd W) (sk W) (l.filter (·.1 == i)) r' ⟨d, p'⟩
/-- Where a seek of `mem` counts from -/
def base (d : B) (w : Option Int) (a : Nat) : Int := match w with | some 1 => (a : Int) | some 2 => d.length | _ => 0
theorem mem_seek_base (disk : Bool) (q : Int) (w : Option Int) (d : B) (a : Nat) : (mem disk).seek q w ⟨d, a⟩ = if 0 ≤ base d w a + q then (.ok (), ⟨d, (base d w a + q).toNat⟩) else if disk = true then (.error (.named "OSError" "[Errno 22] Invalid argument"), ⟨d, a⟩)
    else if w = some 1 ∨ w = some 2 then (.ok (), ⟨d, 0⟩) else (.error (.valueError ("negative seek value " ++ toString q)), ⟨d, a⟩) := by
  rfl
theorem whence_base (d : B) (w : Option Int) : w ≠ some 1 → ∃ b : Int, ∀ a : Nat, base d w a = b := by
  unfold base
  split
  · exact fun h => absurd rfl h
  · exact fun _ => ⟨_, fun _ => rfl⟩
  · exact fun _ => ⟨0, fun _ => rfl⟩
/-- A call gives the same and leaves the reader the same wherever the file is, and the bytes stay. -/
theorem shCall_pos (W : ShW Mem) (disk : Bool) (h0 : W.toFp = mem disk) (h1 : ∀ m, W.enter m = (.ok (), m)) (h2 : ∀ m, W.exit m = (.ok (), m)) (h3 : ∀ m, W.writing m = (.ok false, m)) (o : ShOp) (s : Shared) (d : B) (p p' : Nat) :
    let x := shCall (shRead W) (shSeek W) o (s, ⟨d, p⟩); let y := shCall (shRead W) (shSeek W) o (s, ⟨d, p'⟩)
    x.1 = y.1 ∧ x.2.1 = y.2.1 ∧ x.2.2.data = d ∧ y.2.2.data = d := by
  have hr : W.read = (mem disk).read := by rw [h0]
  have hs : W.seek = (mem disk).seek := by rw [h0]
  have ht : W.tell = (mem disk).tell := by rw [h0]
  obtain ⟨op, pos, cl, lk, wr, sk⟩ := s
  -- a seek that does not start from the place of the file
  have hk : ∀ (q : Int) (w : Option Int), w ≠ some 1 → (∃ k, ∀ a, (mem disk).seek q w ⟨d, a⟩ = (.ok (), ⟨d, k⟩)) ∨ ∃ e, ∀ a, (mem disk).seek q w ⟨d, a⟩ = (.error e, ⟨d, a⟩) := by
    intro q w hw
    obtain ⟨b, hb⟩ := whence_base d w hw
    simp only [mem_seek_base, hb]
    by_cases h : 0 ≤ b + q
    · exact .inl ⟨(b + q).toNat, fun a => by rw [if_pos h]⟩
    · by_cases hd : disk = true
      · exact .inr ⟨_, fun a => by rw [if_neg h, if_pos hd]⟩
      · by_cases h2 : w = some 1 ∨ w = some 2
        · exact .inl ⟨0, fun a => by rw [if_neg h, if_neg hd, if_pos h2]⟩
        · exact .inr ⟨_, fun a => by rw [if_neg h, if_neg hd, if_neg h2]⟩
  cases o with
  | tell => exact ⟨rfl, rfl, rfl, rfl⟩
  | read n =>
    cases op with
    | none => simp [Shared.open_, shCall, shRead, locked, bind_run, low, h1, h2, h3, finallyX, self_, onFile, raise]
    | some f =>
      rcases hk pos none (by simp) with ⟨k, hk⟩ | ⟨e, hk⟩
      · simp [Shared.open_, shCall, shRead, locked, bind_run, low, h1, h2, h3, finallyX, self_, onFile, shKeep, hr, hs, ht, hk, set_, pure_run, show ∀ a, (mem disk).tell a = (.ok (a.pos : Int), a) from fun _ => rfl, show ∀ a, (mem disk).read n a = (.ok (if n < 0 then a.data.drop a.pos else (a.data.drop a.pos).take n.toNat), { a with pos := a.pos + (if n < 0 then a.data.drop a.pos else (a.data.drop a.pos).take n.toNat).length }) from fun _ => rfl]
      · simp [Shared.open_, shCall, shRead, locked, bind_run, low, h1, h2, h3, finallyX, self_, onFile, shKeep, hr, hs, ht, hk, set_, pure_run]
  | seek o w =>
    cases op with
    | none => by_cases hw : w = 1 <;> simp [Shared.open_, shCall, shSeek, locked, bind_run, low, h1, h2, h3, finallyX, self_, onFile, raise, hw]
    | some f =>
      by_cases hw : w = 1
      · rcases hk (pos + o) none (by simp) with ⟨k, hk⟩ | ⟨e, hk⟩ <;>
          simp [Shared.open_, shCall, shSeek, locked, bind_run, low, h1, h2, h3, finallyX, self_, onFile, shKeep, hs, ht, hk, set_, pure_run, hw, show ∀ a, (mem disk).tell a = (.ok (a.pos : Int), a) from fun _ => rfl]
      · rcases hk o (some w) (by simpa using hw) with ⟨k, hk⟩ | ⟨e, hk⟩ <;>
          simp [Shared.open_, shCall, shSeek, locked, bind_run, low, h1, h2, h3, finallyX, self_, onFile, shKeep, hs, ht, hk, set_, pure_run, hw, show ∀ a, (mem disk).tell a = (.ok (a.pos : Int), a) from fun _ => rfl]
theorem shared_law : SharedLaw shRead shSeek := by
  intro W disk h0 h1 h2 h3 l
  induction l with
  | nil => intros; rfl
  | cons a l ih =>
    intro r r' d p p' i hi
    obtain ⟨j, o⟩ := a
    by_cases hj : j = i
    · subst hj
      obtain ⟨e1, e2, e3, e4⟩ := shCall_pos W disk h0 h1 h2 h3 o (r j) d p p'
      rw [List.filter_cons_of_pos (by simp)]
      simp only [shOuts]
      rw [List.filter_cons_of_pos (by simp), ← hi, e1]
      congr 1
      generalize shCall (shRead W) (shSeek W) o (r j, ⟨d, p⟩) = x at *
      generalize shCall (shRead W) (shSeek W) o (r j, ⟨d, p'⟩) = y at *
      obtain ⟨_, _, ⟨_, _⟩⟩ := x; obtain ⟨_, _, ⟨_, _⟩⟩ := y
      dsimp only at e3 e4; subst e3; subst e4
      exact ih _ _ _ _ _ _ (by simpa using e2)
    · obtain ⟨_, _, e3, _⟩ := shCall_pos W disk h0 h1 h2 h3 o (r j) d p p'
      rw [List.filter_cons_of_neg (by simpa using hj)]
      simp only [shOuts]
      rw [List.filter_cons_of_neg (by simpa using hj)]
      generalize shCall (shRead W) (shSeek W) o (r j, ⟨d, p⟩) = x at *
      obtain ⟨_, _, ⟨_, _⟩⟩ := x
      dsimp only at e3; subst e3
      exact ih _ _ _ _ _ _ (by simp [Ne.symm hj, hi])
end PyLean.TextLibs.Zf
