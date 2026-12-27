import PyLean.TextLibs.Zf.ExtSpec
import PyLean.TextLibs.Zf.RecLaw

/-!
A stored member that is not encrypted, in an archive in memory, reads like a `BytesIO` of its contents. `c` is the contents, `pre` and `post` what the archive has before and after them.
-/

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace PyLean.TextLibs.Zf

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Tb
open PyLean.TextLibs.Wv (B le unle low self_ set_ num Sub)

/-- The file is `mem`; no decompressor is ever made for a stored member. -/
def memW (crc : B → Int → Int) (mods : Mods) : ExtW Mem Unit where
  read := (mem false).read
  seek := (mem false).seek
  tell := (mem false).tell
  seekable s := (.ok true, s)
  close s := (.ok (), s)
  isAttr e := e.className == "AttributeError"
  isType e := e.className == "TypeError"
  crc := crc
  mods := mods
  make _ s := (.ok (), s)
  tail _ s := (.ok [], s)
  decompress _ d _ s := (.ok d, s)
  deof _ s := (.ok true, s)
  dflush _ s := (.ok [], s)
  needs _ s := (.ok true, s)
/-- `crc32` goes on from the crc of what came before. -/
def CrcOk (crc : B → Int → Int) : Prop := (∀ x, crc [] x = x) ∧ ∀ a b x, crc (a ++ b) x = crc b (crc a x)

section
variable (crc : B → Int → Int) (mods : Mods) (c pre post : B)
/-- `q` bytes of the member were taken from the file. -/
structure G (z : Ext Unit) (m : Mem) (q : Nat) : Prop where
  open_ : z.closed = false
  seek : z.seekable = true
  stored : z.ctype = 0
  plain : z.decr = none
  place : z.place = some ((pre.length : Int), (c.length : Int), (c.length : Int))
  le : q ≤ c.length
  left : z.left = c.length - q
  cleft : z.cleft = c.length - q
  file : m = ⟨pre ++ c ++ post, pre.length + q⟩
  fin : z.eof = true → q = c.length
  crc_ : z.ecrc = none ∨ z.ecrc = some (crc c 0) ∧ z.rcrc = some (crc (c.take q) 0)
/-- The buffer has the last bytes that were taken, and the reader is at `p`. -/
structure Bf (z : Ext Unit) (q p : Nat) : Prop where
  len : z.buf.length ≤ q
  buf : z.buf = (c.drop (q - z.buf.length)).take z.buf.length
  off : z.off ≤ z.buf.length
  pos : p + z.buf.length = q + z.off
variable {crc mods c pre post}
theorem seg (c : B) (p a b : Nat) : (c.drop p).take a ++ (c.drop (p + a)).take b = (c.drop p).take (a + b) := by rw [← List.drop_drop, List.take_add]
theorem step_law (hc : CrcOk crc) {z : Ext Unit} {m : Mem} {q : Nat} (g : G crc c pre post z m q) (he : z.eof = false) (n : Int) (hn : 0 < n) :
    ∃ k z' m', k = min (max n.toNat 4096) (c.length - q) ∧ readStep (memW crc mods) n (z, m) = (.ok ((c.drop q).take k), z', m') ∧ G crc c pre post z' m' (q + k) ∧ z'.buf = z.buf ∧ z'.off = z.off ∧ (z'.eof = true ↔ q + k = c.length) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, _, h11⟩ := g
  subst h9
  generalize hk : min (max n.toNat 4096) (c.length - q) = k
  have hkl : k ≤ c.length - q := by omega
  have hd : ((c.drop q).take k).length = k := by rw [List.length_take, List.length_drop]; omega
  have hcut : ∀ l : Int, l = (c.length : Int) - q → cut ((c.drop q).take k) l = (c.drop q).take k := fun l hl => by
    unfold cut; rw [if_neg (by omega), List.take_of_length_le (by rw [hd]; omega)]
  -- what is read
  have hr : feed (memW crc mods) n (z, ⟨pre ++ c ++ post, pre.length + q⟩) = (.ok ((c.drop q).take k), { z with cleft := z.cleft - k }, ⟨pre ++ c ++ post, pre.length + q + k⟩) := by
    simp only [feed, bind_run, self_, show (z.ctype = 8) = False by simp [h3], show (z.ctype = 0) = True by simp [h3], if_false, if_true]
    simp only [read2, bind_run, self_]
    by_cases h0 : c.length = q
    · have : k = 0 := by omega
      subst this
      rw [if_pos (by omega)]; simp only [pure_run, List.take_zero, Nat.add_zero, Int.natCast_zero, Int.sub_zero]
    · rw [if_neg (by omega)]
      have hread : (memW crc mods).read (min (max n 4096) z.cleft) ⟨pre ++ c ++ post, pre.length + q⟩ = (.ok ((c.drop q).take k), ⟨pre ++ c ++ post, pre.length + q + k⟩) := by
        rw [show min (max n 4096) z.cleft = ((k : Nat) : Int) by omega]
        show (mem false).read k _ = _
        rw [mem_read]
        have : ((pre ++ c ++ post).drop (pre.length + q)).take k = (c.drop q).take k := by
          rw [← List.drop_drop, List.append_assoc, List.drop_left, List.drop_append_of_le_length h6, List.take_append_of_le_length (by rw [List.length_drop]; omega)]
        rw [this, hd]
      simp only [low, hread, bind_run, set_, hd]
      rw [if_neg (by intro h; rw [h] at hd; simp at hd; omega)]
      simp only [decryptIn, bind_run, self_, h4]; rfl
  have hr2 : inflate (memW crc mods) n ((c.drop q).take k) ({ z with cleft := z.cleft - k }, ⟨pre ++ c ++ post, pre.length + q + k⟩) = (.ok ((c.drop q).take k), { z with cleft := z.cleft - k, eof := decide (z.cleft - k ≤ 0) }, ⟨pre ++ c ++ post, pre.length + q + k⟩) := by
    simp only [inflate, bind_run, self_, show (z.ctype = 0) = True by simp [h3], if_true, set_, pure_run]
  have hcz : cut ((c.drop q).take k) z.left = (c.drop q).take k := hcut z.left h7
  have hcrc : c.take (q + k) = c.take q ++ (c.drop q).take k := List.take_add ..
  have hE : (decide (z.cleft - (k : Int) ≤ 0) || decide (z.left - (k : Int) ≤ 0)) = decide (q + k = c.length) := by
    rw [h7, h8, Bool.or_self]; exact decide_eq_decide.2 ⟨fun h => by omega, fun h => by omega⟩
  refine ⟨k, { z with cleft := z.cleft - k, left := z.left - k, eof := decide (q + k = c.length), rcrc := if z.ecrc = none then z.rcrc else some (crc (c.take (q + k)) 0) }, ⟨pre ++ c ++ post, pre.length + q + k⟩, rfl, ?_, ⟨h1, h2, h3, h4, h5, by omega, by dsimp only; omega, by dsimp only; omega, by rw [Nat.add_assoc], fun h => by simpa using h, ?_⟩, rfl, rfl, by simp⟩
  · simp only [readStep, bind_run, self_, he]
    rw [if_neg (by simp; omega)]
    simp only [bind_run, hr, hr2, set_, hcz, hd, hE]
    rcases h11 with h | ⟨h, h'⟩
    · simp only [updateCrc, bind_run, self_, h, pure_run, if_true]
      rw [hcz, hd, hE]
    · simp only [updateCrc, bind_run, self_, h, h', set_]
      have e : crc ((c.drop q).take k) (crc (c.take q) 0) = crc (c.take (q + k)) 0 := by rw [hcrc, hc.2]
      rw [hcz, hd, hE]
      show _ = _
      simp only [show (memW crc mods).crc = crc from rfl, e]
      rw [if_neg (by
        simp only [decide_eq_true_eq]; rintro ⟨h, h'⟩
        rw [h, List.take_length] at h'; exact h' rfl)]
      simp [pure_run]
  · rcases h11 with h | ⟨h, h'⟩
    · exact .inl h
    · refine .inr ⟨h, ?_⟩; dsimp only; rw [if_neg (by rw [h]; simp)]
/-- How many reads can still come -/
def left_ (c : B) (z : Ext Unit) (q : Nat) : Nat := c.length - q + if z.eof = true then 0 else 1
theorem fill_law (hc : CrcOk crc) (one : Bool) : ∀ (fuel : Nat) (n : Int) (b : B) (z : Ext Unit) (m : Mem) (q : Nat), G crc c pre post z m q → z.buf = [] → z.off = 0 → left_ c z q < fuel →
    ∃ z' m' q', fill (memW crc mods) one fuel n b (z, m) = (.ok (b ++ (c.drop q).take n.toNat), z', m') ∧ G crc c pre post z' m' q' ∧ Bf c z' q' (q + ((c.drop q).take n.toNat).length) := by
  intro fuel
  induction fuel with
  | zero => intro n b z m q _ _ _ h; omega
  | succ fuel ih =>
    intro n b z m q g hb ho hf
    by_cases h0 : n ≤ 0 ∨ z.eof = true
    · have e : (c.drop q).take n.toNat = [] := by
        rcases h0 with h0 | h0
        · rw [show n.toNat = 0 by omega, List.take_zero]
        · rw [g.fin h0, List.drop_length, List.take_nil]
      refine ⟨z, m, q, ?_, g, ?_⟩
      · rw [fill, bind_run]; dsimp only [self_]; rw [if_pos h0, e, List.append_nil]; rfl
      · rw [e]; exact ⟨by simp [hb], by simp [hb], by simp [hb, ho], by simp [hb, ho]⟩
    · have hn : 0 < n := by omega
      have he : z.eof = false := by simpa using fun h => h0 (.inr h)
      obtain ⟨k, z', m', hk, hr, g', hb', ho', he'⟩ := step_law (mods := mods) hc g he n hn
      have hle := g.le
      have hd : ((c.drop q).take k).length = k := by rw [List.length_take, List.length_drop]; omega
      have hl : left_ c z q = c.length - q + 1 := by simp [left_, he]
      rw [fill, bind_run]; dsimp only [self_]
      rw [if_neg h0, bind_run, hr]; dsimp only
      rw [hd]
      by_cases h1 : n < k
      · have hnl : ((c.drop q).take n.toNat).length = n.toNat := by rw [List.length_take, List.length_drop]; omega
        rw [if_pos h1]
        refine ⟨{ z' with buf := (c.drop q).take k, off := n.toNat }, m', q + k, ?_, ?_, ?_⟩
        · rw [bind_run]; dsimp only [set_]; rw [pure_run, List.take_take, show min n.toNat k = n.toNat by omega]
        · exact ⟨g'.1, g'.2, g'.3, g'.4, g'.5, g'.6, g'.7, g'.8, g'.9, g'.10, g'.11⟩
        · refine ⟨by dsimp only; omega, ?_, by dsimp only; omega, by dsimp only; omega⟩
          dsimp only; rw [hd, Nat.add_sub_cancel]
      · rw [if_neg h1]
        by_cases h2 : one = true ∧ (c.drop q).take k ≠ []
        · rw [if_pos h2]
          have e : (c.drop q).take k = (c.drop q).take n.toNat := by
            by_cases h3 : k = n.toNat
            · rw [h3]
            · rw [List.take_of_length_le (i := k) (by rw [List.length_drop]; omega), List.take_of_length_le (by rw [List.length_drop]; omega)]
          refine ⟨z', m', q + k, by rw [e]; rfl, g', ?_⟩
          rw [← e, hd]
          exact ⟨by simp [hb', hb], by simp [hb', hb], by simp [hb', hb, ho', ho], by simp [hb', hb, ho', ho]⟩
        · rw [if_neg h2]
          have hm : left_ c z' (q + k) < fuel := by
            unfold left_
            by_cases h3 : z'.eof = true
            · rw [if_pos h3]; omega
            · rw [if_neg h3]
              have : q + k ≠ c.length := fun h => h3 (he'.2 h)
              omega
          obtain ⟨z2, m2, q2, hr2, g2, b2⟩ := ih (n - k) (b ++ (c.drop q).take k) z' m' (q + k) g' (hb'.trans hb) (ho'.trans ho) hm
          have e : (c.drop q).take k ++ (c.drop (q + k)).take (n - (k : Int)).toNat = (c.drop q).take n.toNat := by rw [seg, show k + (n - (k : Int)).toNat = n.toNat by omega]
          refine ⟨z2, m2, q2, by rw [hr2, List.append_assoc, e], g2, ?_⟩
          rw [← e, List.length_append, hd, ← Nat.add_assoc]; exact b2
theorem drain_law (hc : CrcOk crc) (one : Bool) (h1 : one = true → c.length ≤ 2147483647) : ∀ (fuel : Nat) (b : B) (z : Ext Unit) (m : Mem) (q : Nat), G crc c pre post z m q → z.buf = [] → z.off = 0 → left_ c z q < fuel →
    ∃ z' m', drain (memW crc mods) one fuel b (z, m) = (.ok (b ++ c.drop q), z', m') ∧ G crc c pre post z' m' c.length ∧ Bf c z' c.length c.length := by
  intro fuel
  induction fuel with
  | zero => intro b z m q _ _ _ h; omega
  | succ fuel ih =>
    intro b z m q g hb ho hf
    by_cases h0 : z.eof = true
    · have hq := g.fin h0
      refine ⟨z, m, ?_, hq ▸ g, ?_⟩
      · rw [drain, bind_run]; dsimp only [self_]; rw [if_pos h0, hq, List.drop_length, List.append_nil]; rfl
      · exact ⟨by simp [hb], by simp [hb], by simp [hb, ho], by simp [hb, ho]⟩
    · have he : z.eof = false := by simpa using h0
      obtain ⟨k, z', m', hk, hr, g', hb', ho', he'⟩ := step_law (mods := mods) hc g he MAX_N (by decide)
      have hle := g.le
      have hM : max MAX_N.toNat 4096 = 2147483647 := rfl
      rw [hM] at hk
      have hd : ((c.drop q).take k).length = k := by rw [List.length_take, List.length_drop]; omega
      have hl : left_ c z q = c.length - q + 1 := by simp [left_, he]
      rw [drain, bind_run]; dsimp only [self_]
      rw [if_neg h0, bind_run, hr]; dsimp only
      by_cases h2 : one = true ∧ (c.drop q).take k ≠ []
      · have hkq : q + k = c.length := by have := h1 h2.1; omega
        rw [if_pos h2]
        refine ⟨z', m', by rw [List.take_of_length_le (by rw [List.length_drop]; omega)]; rfl, hkq ▸ g', ?_⟩
        exact ⟨by simp [hb', hb], by simp [hb', hb], by simp [hb', hb, ho', ho], by simp [hb', hb, ho', ho]⟩
      · rw [if_neg h2]
        have hm : left_ c z' (q + k) < fuel := by
          unfold left_
          by_cases h3 : z'.eof = true
          · rw [if_pos h3]; omega
          · rw [if_neg h3]
            have : q + k ≠ c.length := fun h => h3 (he'.2 h)
            omega
        obtain ⟨z2, m2, hr2, g2, b2⟩ := ih (b ++ (c.drop q).take k) z' m' (q + k) g' (hb'.trans hb) (ho'.trans ho) hm
        refine ⟨z2, m2, ?_, g2, b2⟩
        rw [hr2, List.append_assoc, ← List.drop_drop, List.take_append_drop]
/-- What `BytesIO.read(n)` gives at the place `p` -/
def bioRead (c : B) (p : Nat) (n : Option Int) : B := match n with
  | none => c.drop p
  | some n => if n < 0 then c.drop p else (c.drop p).take n.toNat
/-- The reader is at `p`. -/
def At (crc : B → Int → Int) (c pre post : B) (z : Ext Unit) (m : Mem) (p : Nat) : Prop := ∃ q, G crc c pre post z m q ∧ Bf c z q p
theorem at_rest {z : Ext Unit} {q p : Nat} (b : Bf c z q p) (hq : q ≤ c.length) : z.buf.drop z.off = (c.drop p).take (q - p) ∧ p ≤ q := by
  obtain ⟨h1, h2, h3, h4⟩ := b
  refine ⟨?_, by omega⟩
  rw [h2, List.drop_take, List.drop_drop]
  rw [show q - z.buf.length + z.off = p by omega, show z.buf.length - z.off = q - p by omega]
theorem empty_buf {z : Ext Unit} {m : Mem} {q : Nat} (g : G crc c pre post z m q) : G crc c pre post { z with buf := [], off := 0 } m q := ⟨g.1, g.2, g.3, g.4, g.5, g.6, g.7, g.8, g.9, g.10, g.11⟩
theorem left_le (z : Ext Unit) (q : Nat) : left_ c z q ≤ c.length + 1 := by unfold left_; split <;> omega
theorem body_law (hc : CrcOk crc) (one : Bool) (h1 : one = true → c.length ≤ 2147483647) (fuel : Nat) (hf : c.length + 1 < fuel) (n : Option Int) (z : Ext Unit) (m : Mem) (p : Nat) (h : At crc c pre post z m p) :
    ∃ z' m', readBody (memW crc mods) one fuel n (z, m) = (.ok (bioRead c p n), z', m') ∧ At crc c pre post z' m' (p + (bioRead c p n).length) := by
  obtain ⟨q, g, b⟩ := h
  have hq := g.le
  obtain ⟨hr, hpq⟩ := at_rest b hq
  have hall : ∀ b0 : B, b0 = z.buf.drop z.off → ∃ z' m', drain (memW crc mods) one fuel b0 ({ z with buf := [], off := 0 }, m) = (.ok (c.drop p), z', m') ∧ At crc c pre post z' m' (p + (c.drop p).length) := by
    intro b0 hb0
    obtain ⟨z', m', e, g', b'⟩ := drain_law (mods := mods) hc one h1 fuel b0 _ m q (empty_buf g) rfl rfl (Nat.lt_of_le_of_lt (left_le _ _) hf)
    refine ⟨z', m', ?_, c.length, g', ?_⟩
    · rw [e, hb0, hr]
      have : c.drop q = (c.drop p).drop (q - p) := by rw [List.drop_drop, show p + (q - p) = q by omega]
      rw [this, List.take_append_drop]
    · rw [List.length_drop, show p + (c.length - p) = c.length by omega]; exact b'
  cases n with
  | none => simp only [readBody, bind_run, self_, set_, bioRead]; exact hall _ rfl
  | some n =>
    simp only [readBody, bind_run, self_, bioRead]
    by_cases h0 : n < 0
    · simp only [if_pos h0, bind_run, set_]; exact hall _ rfl
    · rw [if_neg h0, if_neg h0]
      have b4 := b.pos; have b3 := b.off; have b2 := b.len
      by_cases h2 : n + z.off < z.buf.length
      · rw [if_pos h2]
        have e : (z.buf.drop z.off).take n.toNat = (c.drop p).take n.toNat := by rw [hr, List.take_take, show min n.toNat (q - p) = n.toNat by omega]
        have el : ((c.drop p).take n.toNat).length = n.toNat := by rw [List.length_take, List.length_drop]; omega
        refine ⟨{ z with off := z.off + n.toNat }, m, by simp only [bind_run, set_, e]; rfl, q, ⟨g.1, g.2, g.3, g.4, g.5, g.6, g.7, g.8, g.9, g.10, g.11⟩, ?_⟩
        exact ⟨b.len, b.buf, by dsimp only; omega, by dsimp only; rw [el]; omega⟩
      · rw [if_neg h2]; simp only [bind_run, set_]
        obtain ⟨z', m', q', e, g', b'⟩ := fill_law (mods := mods) hc one fuel (n + z.off - z.buf.length) (z.buf.drop z.off) _ m q (empty_buf g) rfl rfl (Nat.lt_of_le_of_lt (left_le _ _) hf)
        have e2 : z.buf.drop z.off ++ (c.drop q).take (n + (z.off : Int) - z.buf.length).toNat = (c.drop p).take n.toNat := by
          have := seg c p (q - p) (n + (z.off : Int) - z.buf.length).toNat
          rw [show p + (q - p) = q by omega, show q - p + (n + (z.off : Int) - z.buf.length).toNat = n.toNat by omega] at this
          rw [hr, this]
        refine ⟨z', m', by rw [e, e2], q', g', ?_⟩
        have hl : (z.buf.drop z.off).length = q - p := by rw [List.length_drop]; omega
        rw [← e2, List.length_append, hl, ← Nat.add_assoc, show p + (q - p) = q by omega]; exact b'
end
end PyLean.TextLibs.Zf
