import PyLean.TextLibs.Gz.Laws
import PyLean.TextLibs.Gz.FileWrong

/-! What `GzipFile` writes and `decompress` reads back, with the name that breaks it; reading in pieces, as a statement that is not proved; and wrong functions for the laws. -/

set_option linter.deprecated false
set_option linter.unusedVariables false
namespace PyLean.TextLibs.Gz

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Tb PyLean.TextLibs.Zf
open PyLean.TextLibs.Wv (B low self_ set_ lift within num unle le)

/-- What a new `GzipFile` writes to an empty file for some pieces is decompressed to these, if the name in the header fulfils `ok`. -/
def BackLaw (ok : B → Prop) (f : ∀ {U O : Type}, GW U O → Int → Nat → List B → H U O Unit) : Prop :=
  ∀ (O V : Type) (W : GW (B × List B) O) (p : Nat) (c : List B → B → B) (e : List B → B) (repr : B → T) (inflate : Inflate V), Sound W p c e → (∀ a b, W.crc32 b (W.crc32 a 0) = W.crc32 (a ++ b) 0) → W.crc32 [] 0 = 0 → (∀ d, 0 ≤ W.crc32 d 0 ∧ W.crc32 d 0 < 4294967296) →
  ∀ g n m level l, Fresh W g p n m → [] ∉ l → Raw inflate (outs c [] l ++ e l) l.flatten → ok (headName W n) →
    ∃ g' b, f W level p l (g, [], []) = (.ok (), g', b, l) ∧ ∀ fuel, 1 < fuel → ∀ v, (decompress W.crc32 repr inflate fuel b v).1 = .ok l.flatten
/-- It holds for each name without a byte 0. -/
def BackClear : Prop := BackLaw (0 ∉ ·) written
theorem back_clear : BackClear := by
  intro O V W p c e repr inflate hs hc h0 hr g n m level l hg hl hz hn
  obtain ⟨g', h⟩ := written_law O W p c e hs hc h0 hr g n m level l [] hg hl
  refine ⟨g', _, h, fun fuel hf v => ?_⟩
  have := round_law V W.crc32 repr inflate hr [⟨(Tm.int m).secs.toNat, xfl level, headName W n, l.flatten, outs c [] l ++ e l, 0⟩] fuel (by
    intro a ha; simp only [List.mem_singleton] at ha; subst ha
    exact ⟨by have := secs_range m; show (Tm.int m).secs.toNat < _; omega, hn, hz⟩) (by simpa using hf) v
  simpa using this
/-- It does not hold for every name: the first byte 0 of the name is its end for the reader, which takes the rest of the name for data. -/
def BackAll : Prop := BackLaw (fun _ => True) written
def sum32 (d : B) (x : Int) : Int := (x + (d.sum : Nat)) % 4294967296
/-- Files are bytes, and data is stored behind its length. -/
def stored : GW (B × List B) Nat := { (gw_ : GW (B × List B) Nat) with
    write := fun _ d u => (.ok (), u.1 ++ d, u.2), comp := fun _ d u => (.ok [], u.1, u.2 ++ [d]), cflush := fun _ _ u => (.ok (u.2.flatten.length :: u.2.flatten), u), bflush := fun _ s => (.ok (), s), crc32 := sum32, basename := id }
where gw_ : GW (B × List B) Nat :=
  { write := fun _ _ => pure (), fflush := fun _ => pure (), close := fun _ => pure (), fileno := fun _ => pure 0, nameOf := fun _ => pure (.str []), modeOf := fun _ => pure (.ok rb), reprOf := fun _ => pure [], openF := fun _ _ => pure 3, fspath := pure, basename := id,
    newReader := fun _ => pure 0, newWriter := fun _ => pure 0, bflush := fun _ => pure (), bclose := fun _ => pure (), bclosed := fun _ => pure false, bwrite := fun _ _ => pure 0, bread := fun _ _ => pure [], bread1 := fun _ _ => pure [], bpeek := fun _ _ => pure [],
    binto := fun _ _ => pure 0, binto1 := fun _ _ => pure 0, bseek := fun _ _ _ => pure 0, bline := fun _ _ => pure [], bmtime := fun _ => pure none, ident := 0, cobj := fun _ => pure 0, comp := fun _ _ => pure [], cflush := fun _ _ => pure [], crc32 := sum32, now := pure (.int 0),
    warnMode := pure (), warnOpen := pure (), unraisable := fun _ => pure () }
def unstore : Inflate Unit := fun d u => match d with | [] => (.ok ([], false, []), u) | k :: d => (.ok (d.take k, decide (k ≤ d.length), d.drop k), u)
theorem stored_sound : Sound stored 3 (fun _ _ => []) (fun l => l.flatten.length :: l.flatten) := ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
theorem sum32_add (a b : B) : sum32 b (sum32 a 0) = sum32 (a ++ b) 0 := by simp only [sum32, List.sum_append]; omega
theorem sum32_range (d : B) : 0 ≤ sum32 d 0 ∧ sum32 d 0 < 4294967296 := by simp only [sum32]; omega
theorem raw_stored (d : B) : Raw unstore (d.length :: d) d := fun rest u => ⟨u, by simp [unstore]⟩
def fresh (n : B) : Gz Nat := { mode := some wb, fileobj := some 3, buffer := some 22, name := some (.bytes n), crc := some 0, size := some 0, offset := some 0, compress := some 9, wmtime := some (some (.int 5)), bufsize := some 4 }
theorem outs_none (l r : List B) : outs (fun _ _ => []) l r = [] := by induction r generalizing l with | nil => rfl | cons a r ih => simp [outs, ih]
/-- One file in the small world -/
theorem back_at {ok : B → Prop} {f : ∀ {U O : Type}, GW U O → Int → Nat → List B → H U O Unit} (h : BackLaw ok f) (n : B) (hn : ok (headName stored (.bytes n))) (level : Int) (l : List B) (hl : [] ∉ l) :
    ∃ g' b, f stored level 3 l (fresh n, [], []) = (.ok (), g', b, l) ∧ (decompress sum32 id unstore 3 b ()).1 = .ok l.flatten := by
  obtain ⟨g', b, h1, h2⟩ := h Nat Unit stored 3 _ _ id unstore stored_sound sum32_add rfl sum32_range (fresh n) (.bytes n) 5 level l ⟨rfl, by simp [fresh], by simp [fresh], rfl, rfl, rfl, rfl, by simp [fresh]⟩ hl (by rw [outs_none]; exact raw_stored _) hn
  exact ⟨g', b, h1, h2 3 (by omega) ()⟩
theorem back_wrong_of {ok : B → Prop} {f : ∀ {U O : Type}, GW U O → Int → Nat → List B → H U O Unit} (n : B) (hn : ok (headName stored (.bytes n))) (level : Int) (l : List B) (hl : [] ∉ l)
    (hne : (decompress sum32 id unstore 3 (f stored level 3 l (fresh n, [], [])).2.2.1 ()).1 ≠ .ok l.flatten) : ¬BackLaw ok f := by
  intro h; obtain ⟨g', b, h1, h2⟩ := back_at h n hn level l hl
  rw [h1] at hne; exact hne h2
theorem back_not : ¬BackAll := back_wrong_of [97, 0, 98] trivial 6 [[7]] (by decide) (by decide +kernel)

/-! ### Wrong functions for the laws -/

def one (d raw : B) (pad : Nat) : Mb := ⟨5, 0, [], d, raw, pad⟩
theorem one_good (d : B) (k : Nat) : (one d (d.length :: d) k).good unstore := ⟨by simp [one], by simp [one], raw_stored d⟩
/-- `decompress`: one pass only; the bytes of 0 are taken out everywhere; bytes of 0 at the end are refused. -/
theorem round_wrong : ¬RoundLaw (fun c r i _ d => decompress c r i 1 d) ∧ ¬RoundLaw (fun c r i k d => decompress c r i k (d.filter (· ≠ 0))) ∧ ¬RoundLaw (fun c r i k d => if d.getLast? = some 0 ∧ d.length > 24 then raise ended else decompress c r i k d) := by
  have go : ∀ (f : ∀ {U : Type}, (B → Int → Int) → (B → T) → Inflate U → Nat → B → M U B) (k : Nat), (f sum32 id unstore 3 ((one [7] [1, 7] k).bytes sum32) ()).1 ≠ .ok [7] → ¬RoundLaw f := fun f k hne h =>
    hne (by simpa [one] using h Unit sum32 id unstore sum32_range [one [7] [1, 7] k] 3 (by intro a ha; simp only [List.mem_singleton] at ha; subst ha; exact one_good [7] k) (by simp) ())
  exact ⟨go _ 0 (by decide +kernel), go _ 0 (by decide +kernel), go _ 5 (by decide +kernel)⟩
/-- A crc that is always the same; a wrong size passes; another exception. -/
theorem refuse_wrong : ¬RefuseLaw (fun c r i k d => decompress (fun _ _ => 7) r i k d) ∧ ¬RefuseLaw (fun c r i k d => tryX (decompress c r i k d) fun e => if e = badGz "Incorrect length of data produced" then some (pure []) else none) ∧
    ¬RefuseLaw (fun c r i k d => tryX (decompress c r i k d) fun _ => some (raise ended)) := by
  have go : ∀ (f : ∀ {U : Type}, (B → Int → Int) → (B → T) → Inflate U → Nat → B → M U B) (t : B), t.length = 8 → (∀ x ∈ t, x < 256) → t ≠ tailBytes sum32 [7, 1] →
      (f sum32 id unstore 3 (headBytes 5 0 [] ++ [2, 7, 1] ++ t ++ []) ()).1 ≠ .error (badGz (if t.take 4 ≠ le 4 (sum32 [7, 1] 0).toNat then "CRC check failed" else "Incorrect length of data produced")) → ¬RefuseLaw f :=
    fun f t h1 h2 h3 hne h => hne (h Unit sum32 id unstore sum32_range (one [7, 1] [2, 7, 1] 0) t [] 3 (one_good _ 0) h1 h2 h3 (by omega) ())
  exact ⟨go _ [7, 0, 0, 0, 2, 0, 0, 0] rfl (by decide) (by decide) (by decide +kernel), go _ [8, 0, 0, 0, 3, 0, 0, 0] rfl (by decide) (by decide) (by decide +kernel), go _ [9, 0, 0, 0, 2, 0, 0, 0] rfl (by decide) (by decide) (by decide +kernel)⟩
def zst : B → Int → Int → M Unit B := fun d _ _ u => (.ok ([31, 139, 8, 0, 0, 0, 0, 0, 0, 3] ++ (d.length :: d) ++ tailBytes sum32 d), u)
theorem zst_whole : Whole sum32 unstore zst := fun d l u => ⟨0, 3, d.length :: d, u, by omega, raw_stored d, rfl⟩
/-- `compress`: the first byte of the data is lost; the first byte of the header is; the flag of a name is set without a name. -/
theorem oneShot_wrong : ¬OneShotLaw (fun zc now d l t => compress zc now (d.drop 1) l t) ∧ ¬OneShotLaw (fun zc now d l t => do let b ← compress zc now d l t; return b.drop 1) ∧ ¬OneShotLaw (fun zc now d l t => do let b ← compress zc now d l t; return b.set 3 8) := by
  have go : ∀ (f : ∀ {U : Type}, (B → Int → Int → M U B) → M U Tm → B → Int → Option Tm → M U B), (∀ b, (f zst (pure (.int 0)) [7, 1] 6 (some (.int 5)) ()).1 = .ok b → (decompress sum32 id unstore 3 b ()).1 ≠ .ok [7, 1]) → ¬OneShotLaw f := fun f hne h => by
    obtain ⟨b, u', h1, h2⟩ := h Unit sum32 id unstore zst (pure (.int 0)) sum32_range zst_whole [7, 1] 6 5 ()
    have h3 := congrArg Prod.fst h1; exact hne b h3 (h2 3 (by omega) ())
  have fin : ∀ (x : Py B), (match x with | .ok b => decide ((decompress sum32 id unstore 3 b ()).1 ≠ .ok [7, 1]) | .error _ => true) = true → ∀ b, x = .ok b → (decompress sum32 id unstore 3 b ()).1 ≠ .ok [7, 1] := by
    intro x h b hb; subst hb; simpa using h
  exact ⟨go _ (fin _ (by decide +kernel)), go _ (fin _ (by decide +kernel)), go _ (fin _ (by decide +kernel))⟩
/-- Writing: no crc; the pieces but the last; no header; the flag of a name without the name. -/
theorem back_wrong : ¬BackLaw (0 ∉ ·) (fun W level p l => do writeHeader W level; pieces W l) ∧ ¬BackLaw (0 ∉ ·) (fun W level p l => do writeHeader W level; pieces W l.dropLast; tail W p) ∧ ¬BackLaw (0 ∉ ·) (fun W level p l => do pieces W l; tail W p) ∧
    ¬BackLaw (0 ∉ ·) (fun W level p l => do writeHeader { W with write := fun p d => if d.length > 4 then pure () else W.write p d } level; pieces W l; tail W p) :=
  ⟨back_wrong_of [97] (by decide) 6 [[7], [1]] (by decide) (by decide +kernel), back_wrong_of [97] (by decide) 6 [[7], [1]] (by decide) (by decide +kernel), back_wrong_of [97] (by decide) 6 [[7], [1]] (by decide) (by decide +kernel),
    back_wrong_of [97, 98, 99, 100, 101] (by decide) 6 [[7], [1]] (by decide) (by decide +kernel)⟩

/-! ### Reading in pieces -/

/-- A decompressor as an object with a state: `step s d n` gives at most `n` bytes for the input `d` -/
structure Decoder (D : Type) where
  new : D
  step : D → B → Nat → B × D
  eof : D → Bool
  need : D → Bool
  unused : D → B
/-- `k` calls that `_GzipReader` may make: input `i` in any pieces, none empty and only when it is asked for, sizes above 0, and nothing after the end; `o` is what comes out. -/
inductive Run {D : Type} (Z : Decoder D) : Nat → D → B → B → D → Prop
  | nil (s) : Run Z 0 s [] [] s
  | step {k s b n i o s'} : Z.eof s = false → 0 < n → (Z.need s = true ↔ b ≠ []) → Run Z k (Z.step s b n).2 i o s' → Run Z (k + 1) s (b ++ i) ((Z.step s b n).1 ++ o) s'
/-- `z` is the raw stream of `d` for this object. A new object is not at its end and asks for input. However it is fed with a begin of `z`, or with `z` and what is behind it, it comes to its end only with all of `z`, has given `d` then, and has as `unused` what came behind; before the end it has
given a begin of `d`; if it asks for input it has had no byte that is behind `z`, but it may ask when it has had all of `z` and not given all of `d`; if it does not ask, a call without input gives at least one byte; and it does not go on for ever. -/
def Inverts {D : Type} (Z : Decoder D) (z d : B) : Prop := Z.eof Z.new = false ∧ Z.need Z.new = true ∧ ∀ k i o s, Run Z k Z.new i o s → i <+: z ∨ z <+: i → k ≤ i.length + o.length + 1 ∧
  (Z.eof s = true → i = z ++ Z.unused s ∧ o = d) ∧ (Z.eof s = false → Z.unused s = [] ∧ o <+: d ∧ (Z.need s = true → i <+: z) ∧ (Z.need s = false → ∀ n, 0 < n → (Z.step s [] n).1 ≠ []))
/-- The file has the bytes that are left and the number of reads so far; the read `j` gives at most `cut j` bytes. -/
def memW {D : Type} (Z : Decoder D) (crc32 : B → Int → Int) (repr : B → T) (cut : Nat → Nat) (fuel : Nat) : RW ((B × Nat) × D) Unit where
  fread _ n u := let k := if n < 0 then u.1.1.length else min n.toNat (cut u.1.2); (.ok (u.1.1.take k), (u.1.1.drop k, u.1.2 + 1), u.2)
  fseek _ n u := (.ok n, u)
  newDec u := (.ok (), u.1, Z.new)
  deof _ u := (.ok (Z.eof u.2), u)
  needs _ u := (.ok (Z.need u.2), u)
  unused _ u := (.ok (Z.unused u.2), u)
  decompress _ d n u := let r := Z.step u.2 d n.toNat; (.ok r.1, u.1, r.2)
  crc32; repr; fuel
/-- Reads of these sizes, and then of all the rest -/
def readSizes {U O : Type} (W : RW U O) : List Nat → G U O B
  | [] => rdRead W (-1)
  | n :: r => do let a ← rdRead W n; return a ++ (← readSizes W r)
/-- A `_GzipReader` over a file of such members gives the data of all, for reads of any sizes and a file that may give less than it is asked for, but at least `least` bytes if it has them and they are asked for. -/
def PiecesLaw (least : Nat) : Prop := ∀ (D : Type) (Z : Decoder D) (crc32 : B → Int → Int) (repr : B → T) (cut : Nat → Nat), (∀ j, least ≤ cut j) → (∀ a b, crc32 b (crc32 a 0) = crc32 (a ++ b) 0) → crc32 [] 0 = 0 → (∀ d, 0 ≤ crc32 d 0 ∧ crc32 d 0 < 4294967296) →
  ∀ (l : List Mb) (sizes : List Nat), (∀ m ∈ l, m.time < 4294967296 ∧ 0 ∉ m.name ∧ Inverts Z m.raw m.data) → ∃ F, ∀ fuel, F ≤ fuel → ∀ s : Rd Unit, ∀ x : D,
    ((do rdInit (memW Z crc32 repr cut fuel) 3; readSizes (memW Z crc32 repr cut fuel) sizes) (s, (l.flatMap (Mb.bytes crc32), 0), x)).1 = .ok (l.flatMap (·.data))
/-- A file that gives at least one byte, as a pipe or a socket without a buffer does -/
def PiecesAll : Prop := PiecesLaw 1
/-- At least two bytes: this is only tested with zlib. -/
def PiecesClear : Prop := PiecesLaw 2
/-- A decompressor for the one stream `[0]`, which has no data -/
def nothing : Decoder (Option B) := { new := none, step := fun s b _ => ([], match s, b with | none, _ :: r => some r | s, _ => s), eof := (·.isSome), need := (·.isNone), unused := (·.getD []) }
theorem nothing_inverts : Inverts nothing [0] [] := by
  refine ⟨rfl, rfl, fun k i o s h hi => ?_⟩
  cases h with
  | nil => exact ⟨by simp, fun h => by simp [nothing] at h, fun _ => ⟨rfl, by simp, fun _ => by simp, fun h => by simp [nothing] at h⟩⟩
  | @step k _ b n i o _ h1 h2 h3 h4 =>
    rcases b with _ | ⟨c, r⟩
    · exact absurd rfl (h3.1 rfl)
    have hn : ∀ {k i o s}, Run nothing k (some r) i o s → k = 0 ∧ i = [] ∧ o = [] ∧ s = some r := by
      intro k i o s h; cases h with
      | nil => exact ⟨rfl, rfl, rfl, rfl⟩
      | step h _ _ _ => simp [nothing] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hn h4
    have hc : c = 0 := by
      rcases hi with ⟨t, ht⟩ | ⟨t, ht⟩ <;> simp at ht
      · exact ht.1
      · exact ht.1.symm
    subst hc
    exact ⟨by simp, fun _ => ⟨by simp [nothing], rfl⟩, fun h => by simp [nothing] at h⟩
/-- `_read_gzip_header` asks once for the first two bytes: a file that gives one of them is `Not a gzipped file (b'\\x1f')`. -/
theorem pieces_not : ¬PiecesAll := by
  intro h
  obtain ⟨F, hF⟩ := h _ nothing sum32 id (fun _ => 1) (fun _ => Nat.le_refl 1) sum32_add rfl sum32_range [⟨0, 0, [], [], [0], 0⟩] [] (by
    intro m hm; simp only [List.mem_singleton] at hm; subst hm; exact ⟨by decide, by simp, nothing_inverts⟩)
  have h1 := hF (F + 1) (by omega) {} none
  have h2 : ((do rdInit (memW nothing sum32 id (fun _ => 1) (F + 1)) 3; readSizes (memW nothing sum32 id (fun _ => 1) (F + 1)) []) (({} : Rd Unit), ([(⟨0, 0, [], [], [0], 0⟩ : Mb)].flatMap (Mb.bytes sum32), 0), none)).1 =
      .error (badGz (str (cs "Not a gzipped file (" ++ [31] ++ cs ")"))) := rfl
  rw [h2] at h1; cases h1
end PyLean.TextLibs.Gz
