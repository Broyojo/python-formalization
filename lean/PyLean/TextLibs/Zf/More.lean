import PyLean.TextLibs.Zf.ExtSeq

/-!
The statement about members of every method, and about `readline`, which `zf-stream-more` in difftest/textlibs_laws.py tests. It is not proved: see the entry `zf-stream-more`. The bodies of `ZipExtFile` are run on an archive in memory and a decompressor of which only this is asked: it gives back what the compressor got, whatever the pieces are.
-/

set_option linter.deprecated false
namespace PyLean.TextLibs.Zf

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Tb
open PyLean.TextLibs.Wv (B low self_ set_)

/-- A decompressor object: what it says in a state, and what `decompress(data, limit)` and `flush()` give and leave -/
structure Decomp (D : Type) where
  tail : D → B
  eof : D → Bool
  needs : D → Bool
  run : D → B → Option Int → B × D
  flush : D → B
/-- The archive in memory, and the one decompressor that is in use, `new` when it is made -/
def moreW {D : Type} (crc : B → Int → Int) (I : Decomp D) (new : D) : ExtW (Mem × D) Unit where
  read n s := let r := (mem false).read n s.1; (r.1, r.2, s.2)
  seek p w s := let r := (mem false).seek p w s.1; (r.1, r.2, s.2)
  tell s := (.ok s.1.pos, s)
  seekable s := (.ok true, s)
  close s := (.ok (), s)
  isAttr e := e.className == "AttributeError"
  isType e := e.className == "TypeError"
  crc := crc
  mods := {}
  make _ s := (.ok (), s.1, new)
  tail _ s := (.ok (I.tail s.2), s)
  decompress _ d m s := (.ok (I.run s.2 d m).1, s.1, (I.run s.2 d m).2)
  deof _ s := (.ok (I.eof s.2), s)
  dflush _ s := (.ok (I.flush s.2), s)
  needs _ s := (.ok (I.needs s.2), s)
/-- `k` is a compressed text of `c`. `At x y s`: the state `s` is reached from the new object by taking up the first `x` bytes of `k` and giving the first `y` bytes of `c`. A step that gets the next bytes of `k` gives the next bytes of `c`, no more than the limit, and it does something: with bytes to take, or with output that is held back, it takes some, gives some, or says that it is done. An object with a tail (zlib) leaves there what it did not take up and wants these bytes again; one without takes all. At its end, and when all of `k` is taken up and no more is held back, all of `c` was given; what zlib still holds then comes from `flush`. -/
structure Inverts {D : Type} (I : Decomp D) (new : D) (tails : Bool) (k c : B) (At : Nat → Nat → D → Prop) : Prop where
  start : At 0 0 new ∧ I.tail new = [] ∧ I.eof new = false ∧ I.needs new = true
  bound : ∀ x y s, At x y s → x ≤ k.length ∧ y ≤ c.length ∧ (tails = true → I.tail s = (k.drop x).take (I.tail s).length)
  step : ∀ x y s (n : Nat) (m : Int), At x y s → I.eof s = false → 0 < m → x + n ≤ k.length → (tails = true → (I.tail s).length ≤ n) → (tails = false → I.needs s = false → n = 0) →
    ∃ i j, (I.run s ((k.drop x).take n) (some m)).1 = (c.drop y).take j ∧ j ≤ m ∧ y + j ≤ c.length ∧ i ≤ n ∧ At (x + i) (y + j) (I.run s ((k.drop x).take n) (some m)).2 ∧
      (tails = true → I.tail (I.run s ((k.drop x).take n) (some m)).2 = ((k.drop x).take n).drop i) ∧ (tails = false → i = n) ∧
      (0 < n ∨ tails = false ∧ I.needs s = false → 0 < i ∨ 0 < j ∨ I.eof (I.run s ((k.drop x).take n) (some m)).2 = true ∨ tails = false ∧ I.needs (I.run s ((k.drop x).take n) (some m)).2 = true)
  done : ∀ x y s, At x y s → I.eof s = true → y = c.length ∧ I.flush s = []
  last : ∀ y s, At k.length y s → I.eof s = false → if tails = true then I.flush s = c.drop y else I.needs s = true → y = c.length
/-- `io.BufferedIOBase.readline(limit)` (Modules/_io/iobase.c:568-677) of an object with `peek` -/
def baseLine {U O : Type} (W : ExtW U O) (fuel : Nat) (limit : Int) : Nat → B → X U O B
  | 0, _ => raise .modelFuel
  | n + 1, b => do
    if 0 ≤ limit ∧ limit ≤ b.length then return b
    else do
      let a ← extPeek W fuel 1
      let a := if 0 ≤ limit then a.take (limit - b.length).toNat else a
      let k := match a.findIdx? (· == 10) with | some i => i + 1 | none => max a.length 1
      let d ← extRead W fuel (some k)
      if d = [] then return b else if d.getLast? = some 10 then return b ++ d else baseLine W fuel limit n (b ++ d)
/-- A call: one of those of `StreamLaw`, or `readline` -/
inductive Op2 | op (o : Op) | line (limit : Int)
def call2 {D : Type} (W : ExtW (Mem × D) Unit) (fuel : Nat) : Op2 → X (Mem × D) Unit (B ⊕ Int)
  | .op (.read n) => do return .inl (← extRead W fuel n)
  | .op (.read1 n) => do return .inl (← extRead1 W fuel n)
  | .op (.peek n) => do return .inl (← extPeek W fuel n)
  | .op (.seek o w) => do return .inr (← extSeek W fuel o w)
  | .op .tell => do return .inr (← extTell)
  | .line n => do return .inl (← extReadline (fun n => baseLine W fuel n fuel []) n)
def outs2 {D : Type} (W : ExtW (Mem × D) Unit) (fuel : Nat) : List Op2 → Ext Unit × (Mem × D) → List (Py (B ⊕ Int))
  | [], _ => []
  | o :: r, s => (call2 W fuel o s).1 :: outs2 W fuel r (call2 W fuel o s).2
/-- `BytesIO(c).readline(limit)` from the place `p` -/
def bioLine (c : B) (p : Nat) (limit : Int) : B :=
  let l := match (c.drop p).findIdx? (· == 10) with | some i => (c.drop p).take (i + 1) | none => c.drop p
  if limit < 0 then l else l.take limit.toNat
/-- As `Bio`, and `readline` as `BytesIO`; but `read1` can give fewer bytes than there are, though not none before the end if one is asked for. -/
def Bio2 (c : B) : List Op2 → Nat → List (Py (B ⊕ Int)) → Prop
  | [], _, l => l = []
  | .op (.read n) :: r, p, l => ∃ t, l = .ok (.inl (bioRead c p n)) :: t ∧ Bio2 c r (p + (bioRead c p n).length) t
  | .op (.read1 n) :: r, p, l => ∃ t k, l = .ok (.inl ((bioRead c p n).take k)) :: t ∧ (bioRead c p n ≠ [] → 0 < k) ∧ Bio2 c r (p + ((bioRead c p n).take k).length) t
  | .op (.peek n) :: r, p, l => ∃ t k, l = .ok (.inl ((c.drop p).take k)) :: t ∧ min (min n 512) (c.length - p) ≤ (k : Int) ∧ k ≤ 512 ∧ Bio2 c r p t
  | .op (.seek o w) :: r, p, l => ∃ t, l = .ok (.inr (goal c p o w)) :: t ∧ Bio2 c r (goal c p o w) t
  | .op .tell :: r, p, l => ∃ t, l = .ok (.inr p) :: t ∧ Bio2 c r p t
  | .line n :: r, p, l => ∃ t, l = .ok (.inl (bioLine c p n)) :: t ∧ Bio2 c r (p + (bioLine c p n).length) t
/-- A member of the method 0, 8, 12, 14 or 93 with the contents `c`, `k` in the archive: any calls give what they give on `c`. -/
def StreamMore : Prop := ∀ (D : Type) (I : Decomp D) (new : D) (tails : Bool) (At : Nat → Nat → D → Prop) (crc : B → Int → Int) (k c pre post : B) (i : Info) mode cf (l : List Op2),
  (i.ctype = 0 ∧ k = c ∨ Inverts I new tails k c At ∧ (tails = true ∧ i.ctype = 8 ∨ tails = false ∧ i.ctype ∈ [12, 14, 93])) →
  CrcOk crc → c.length ≤ 2147483647 → i.csize = k.length → i.fsize = c.length → i.crc = some (crc c 0) → (∀ o, .op o ∈ l → Op.ok o) → ∀ fuel, k.length + c.length + 9 < fuel →
  let r := extInit (moreW crc I new) 0 mode i none cf ({}, ⟨pre ++ k ++ post, pre.length⟩, new)
  r.1 = .ok () ∧ Bio2 c l 0 (outs2 (moreW crc I new) fuel l r.2)
end PyLean.TextLibs.Zf
