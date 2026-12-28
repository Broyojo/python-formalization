import PyLean.TextLibs.Mb.MhPack

/-! Wrong functions for the laws of `MH`: none fulfils them. And an exception of the writing that `add` replaces. -/

set_option linter.unusedVariables false
set_option maxRecDepth 40000
namespace PyLean.TextLibs.Mb.Mh

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Ta hiding isWs
open PyLean.TextLibs.Tb (T)
open PyLean.TextLibs.Wv (B low self_ set_ lift)
open PyLean.TextLibs.Taf.Rw (Wd note E1)
open PyLean.TextLibs.Mb.Md (pj)

instance {U α : Type} : Inhabited (M U α) := ⟨fun u => (.error .modelFuel, u)⟩
deriving instance Inhabited for BoxW, LkW, SfW, Md.MdW, MhW
def x0 : MhW Mm Nat := default
/-- The messages 3, 7, 10, a directory `d`, and no .mh_sequences -/
def u0 : Mm := ⟨[(cs "7", [7]), (cs "3", [3]), (cs "d", [0]), (cs "10", [10])], none, []⟩
def d0 : Sq := [(cs "un", [10, 7, 7, 4, 3]), (cs "no", [5]), (cs "x y", [7])]
/-- As `u0`, and `d0` is stored. -/
def u1 : Mm := { u0 with seqs := some (allPieces d0).flatten }
def b0 : Mbx Nat := ⟨cs "p", none, false, none, none⟩
theorem fits_small {k : Int} (h : 0 ≤ k) (g : k < 100) : Fits k := ⟨k.toNat, by omega, Nat.lt_of_lt_of_le (show k.toNat < 10 ^ 2 by omega) (Nat.pow_le_pow_right (by decide) (by decide))⟩
theorem d0_good : Good d0 where
  once := by decide
  name := by decide
  keys := fun p m k h => by
    have : ∀ p ∈ d0, ∀ k ∈ p.2, 0 ≤ k ∧ k < 100 := by decide
    exact fits_small (this p m k h).1 (this p m k h).2
theorem u0_canon : Canon u0 where
  once := by decide
  num := fun e m d => by
    have : ∀ e ∈ u0.files.map (·.1), isdig e = true → ∃ k ∈ [(3 : Int), 7, 10], e = str k := by decide +kernel
    obtain ⟨k, q, rfl⟩ := this e m d
    have : ∀ k ∈ [(3 : Int), 7, 10], 1 ≤ k ∧ k < 100 := by decide
    exact ⟨k, rfl, (this k q).1, fits_small (by have := this k q; omega) (this k q).2⟩
theorem seq_not {G : MhFns} (u : Mm) (hu : Clean u) (h : (G.getSeq (memH x0) 9 (G.setSeq (memH x0) (9, d0) (b0, u)).2).1 ≠ .ok (shown (nums u) d0)) : ¬SeqLaw G := by
  intro H; obtain ⟨u', a, _, c⟩ := H x0 9 d0 b0 u d0_good hu (by decide)
  rw [a] at h; exact h c
/-- `set_sequences` does not empty the file; it leaves out the greatest key; `get_sequences` gives also numbers without a message; the keys are not sorted; the names are sorted. -/
theorem seqLaw_wrong : (¬SeqLaw { setSeq := fun W a => Mh.setSequences { W with osTrunc := fun _ => return 4 } a.1 a.2 }) ∧
    (¬SeqLaw { setSeq := fun W a => Mh.setSequences W a.1 (a.2.map fun p => (p.1, (sortS p.2).dropLast)) }) ∧
    (¬SeqLaw { getSeq := fun W n => getSequences { W with listdir := fun p => do let _ ← W.listdir p; return [cs "3", cs "4", cs "5", cs "7", cs "10"] } n }) ∧
    (¬SeqLaw { getSeq := fun W n => do return (← getSequences W n).map fun p => (p.1, p.2.reverse) }) ∧
    (¬SeqLaw { getSeq := fun W n => do return (← getSequences W n).reverse }) :=
  have c0 := canon_clean u0_canon
  have c1 : Clean { u0 with seqs := some (cs "z:7\n") } := c0
  ⟨seq_not _ c1 (by decide +kernel), seq_not _ c0 (by decide +kernel), seq_not _ c0 (by decide +kernel), seq_not _ c0 (by decide +kernel), seq_not _ c0 (by decide +kernel)⟩
theorem pack_not {G : MhFns} (h : ∀ s' u', G.pack (memH x0) 9 (b0, u1) = (.ok (), s', u') → s'.nextKey = some 4 → sortI (nums u') = [1, 2, 3] → data u' (str 1) = some [3] → data u' (cs "d") = some [0] →
    (G.getSeq (memH x0) 9 (s', u')).1 = .ok [(cs "un", [1, 2, 3]), (cs "x y", [2])] → False) : ¬PackLaw G := by
  intro H
  obtain ⟨u', a, b, c, d, e⟩ := H x0 9 d0 b0 u1 d0_good ⟨u0_canon.once, u0_canon.num⟩ (.inl rfl) (by decide)
  exact h _ u' a rfl b ((c 3 (by decide +kernel)).trans (by decide +kernel)) ((d (cs "d") (by decide +kernel)).trans (by decide +kernel)) (e.trans (by decide +kernel))
theorem out_eq {S : Type} {x : Py Unit × S} {a : S} (h : x = (.ok (), a)) : a = x.2 := by rw [h]
/-- The sequences keep the old numbers; the old files stay; the messages come in the opposite order; the next key is not noted; nothing is done. -/
theorem packLaw_wrong : (¬PackLaw { pack := fun W n => do let d ← getSequences W n; let (c, p) ← moves W (← iterkeys W) 0; set_ (fun s => { s with nextKey := some (p + 1) }); if c ≠ [] then setSequences W n d }) ∧
    (¬PackLaw { pack := fun W n => Mh.pack { W with unlink := fun _ => return () } n }) ∧
    (¬PackLaw { pack := fun W n => do let d ← getSequences W n; let (c, p) ← moves W (← iterkeys W).reverse 0; set_ (fun s => { s with nextKey := some (p + 1) }); if c ≠ [] then setSequences W n (d.map fun p => (p.1, c.foldl renum p.2)) }) ∧
    (¬PackLaw { pack := fun W n => do let k := (← self_).nextKey; Mh.pack W n; set_ fun s => { s with nextKey := k } }) ∧
    (¬PackLaw { pack := fun W n => return () }) := by
  refine ⟨pack_not fun s' u' a _ _ _ _ f => ?_, pack_not fun s' u' a _ b _ _ _ => ?_, pack_not fun s' u' a _ _ c _ _ => ?_, pack_not fun s' u' a b _ _ _ _ => ?_, pack_not fun s' u' a b _ _ _ _ => ?_⟩
  · have := out_eq a; rw [this] at f; revert f; decide +kernel
  · have := out_eq a; rw [show u' = (s', u').2 from rfl, this] at b; revert b; decide +kernel
  · have := out_eq a; rw [show u' = (s', u').2 from rfl, this] at c; revert c; decide +kernel
  · have := out_eq a; rw [show s' = (s', u').1 from rfl, this] at b; revert b; decide +kernel
  · have := out_eq a; rw [show s' = (s', u').1 from rfl, this] at b; revert b; decide +kernel

/-- An outside where only the writing raises: `op` says whether the new file is open; every other step returns, those on the file as long as it is open. -/
structure OnlyWrite {U F : Type} (W : MhW U F) (e : PyExc) (op : U → Bool) : Prop where
  list : ∀ p u, ∃ l u', W.listdir p u = (.ok l, u') ∧ op u' = op u ∧ l = []
  open_ : ∀ p m u, ∃ f u', W.openF p m u = (.ok f, u') ∧ op u' = true
  lock : ∀ f b u, op u = true → ∃ u', W.lockf f b u = (.ok (), u') ∧ op u' = true
  there : ∀ p u, ∃ u', W.exists_ p u = (.ok false, u') ∧ op u' = op u
  write : ∀ f b u, ∃ u', W.write f b u = (.error e, u') ∧ op u' = op u
  flush : ∀ f u, op u = true → ∃ u', W.flush f u = (.ok (), u') ∧ op u' = true
  fileno : ∀ f u, op u = true → ∃ n u', W.fileno f u = (.ok n, u') ∧ op u' = true
  fsync : ∀ n u, ∃ u', W.fsync n u = (.ok (), u') ∧ op u' = op u
  close : ∀ f u, ∃ u', W.close f u = (.ok (), u')
  remove : ∀ p u, ∃ u', W.remove p u = (.ok (), u') ∧ op u' = op u
/-- If only the writing of the message raises, `add` raises that exception. -/
def AddRaises : Prop := ∀ (U F : Type) (W : MhW U F) (e : PyExc) (op : U → Bool) (n : Nat) (b : B) (s : Mbx F) (u : U), OnlyWrite W e op → (Mh.add W n ⟨.bytes b, none⟩ (s, u)).1 = .error e
/-- `pos` is 1 while the file is open; a lock of a closed file is a ValueError. -/
def aw : MhW Wd Nat := { hw with
  fcntl := true, hasFsync := true
  listdir := fun _ u => (.ok [], u)
  openF := fun _ _ u => (.ok 5, { u with pos := 1 })
  lockf := fun _ _ u => if u.pos = 1 then (.ok (), u) else (.error (.valueError "I/O operation on closed file"), u)
  exists_ := fun _ u => (.ok false, u)
  write := fun _ _ u => (.error E1, u)
  flush := fun _ u => (.ok (), u)
  fileno := fun _ u => (.ok 3, u)
  fsync := fun _ u => (.ok (), u)
  close := fun _ u => (.ok (), { u with pos := 0 })
  remove := fun _ u => (.ok (), u) }
theorem addRaises_refuted : ¬AddRaises := by
  intro H
  have h := H Wd Nat aw E1 (fun u => u.pos = 1) 9 [97, 10] { b0 with locked := true } w0 {
    list := fun _ u => ⟨_, u, rfl, rfl, rfl⟩, open_ := fun _ _ u => ⟨5, _, rfl, rfl⟩
    lock := fun _ _ u h => ⟨u, by show (if u.pos = 1 then _ else _) = _; rw [ite_eq_left (by simpa using h)], h⟩
    there := fun _ u => ⟨u, rfl, rfl⟩, write := fun _ _ u => ⟨u, rfl, rfl⟩, flush := fun _ u h => ⟨u, rfl, h⟩
    fileno := fun _ u h => ⟨3, u, rfl, h⟩, fsync := fun _ u => ⟨u, rfl, rfl⟩, close := fun _ u => ⟨_, rfl⟩, remove := fun _ u => ⟨u, rfl, rfl⟩ }
  revert h; decide +kernel
end PyLean.TextLibs.Mb.Mh
