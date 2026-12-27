import PyLean.TextLibs.Gz.Read
import PyLean.TextLibs.Zm.GetSpec

/-!
What the helpers, `_PaddedFile`, `_GzipReader`, `compress` and `decompress` of Lib/gzip.py do, step by step. `num d i k` is the number in the `k` bytes from the place `i`, the lowest first.
-/

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace PyLean.TextLibs.Gz

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Tb PyLean.TextLibs.Zf
open PyLean.TextLibs.Wv (B low self_ set_ lift within num unle le)
open PyLean.TextLibs.Zm (Val)

section
variable {S U α β : Type}
abbrev Rs (S α : Type) := Res S α

/-! ### Helpers -/

def u32Err : PyExc := .named "error" "'L' format requires 0 <= number <= 4294967295"
/-- The four bytes of the number, the lowest first, are written; for a number that does not fit nothing is. -/
def U32Steps (write : B → M S Unit) : Int → S → Rs S Unit → Prop := fun v s R =>
  if 0 ≤ v ∧ v < 4294967296 then Then (write (le 4 v.toNat) s) R fun _ s => Ret R () s else Err R u32Err s
theorem u32_iff (write : B → M S Unit) (v : Int) (s : S) (R : Rs S β) (k : Unit → S → Prop) :
    Then (write32u write v s) R k ↔ if 0 ≤ v ∧ v < 4294967296 then Then (write (le 4 v.toNat) s) R k else R = (.error u32Err, s) := by
  unfold write32u
  rw [then_bind, Wv.lift_iff]
  by_cases h : 0 ≤ v ∧ v < 4294967296
  · have : pack [(F.l, v)] = .ok (le 4 v.toNat) := by
      rw [pack_ok _ (by intro p hp; simp only [List.mem_singleton] at hp; subst hp; exact h)]; simp [F.size]
    simp [h, this]
  · have : pack [(F.l, v)] = .error u32Err := by
      rw [pack, if_neg (by exact h)]; rfl
    simp [h, this]
theorem u32_only (write : B → M S Unit) : Only (U32Steps write) (write32u write) := by
  intro v s R; rw [then_run, u32_iff]; exact ite_iff Iff.rfl Iff.rfl
/-- What is read so far is given when it has `n` bytes. Else as much as is missing is read again, and nothing from that read is the end. -/
inductive More (read : Int → M S B) (n : Int) : B → S → Rs S B → Prop
  | enough {d s} : n ≤ d.length → More read n d s (.ok d, s)
  | fails {d s e s'} : (d.length : Int) < n → read (n - d.length) s = (.error e, s') → More read n d s (.error e, s')
  | ends {d s s'} : (d.length : Int) < n → read (n - d.length) s = (.ok [], s') → More read n d s (.error ended, s')
  | more {d s b s' R} : (d.length : Int) < n → read (n - d.length) s = (.ok b, s') → b ≠ [] → More read n (d ++ b) s' R → More read n d s R
def ExactSteps (read : Int → M S B) : Int → S → Rs S B → Prop := fun n s R => Then (read n s) R fun d s => More read n d s R
theorem more_run (read : Int → M S B) (n : Int) : ∀ (k : Nat) (d : B) (s : S), 1 ≤ k → n.toNat + 1 ≤ k + d.length → More read n d s (readMore read n k d s)
  | 0, d, s, h0, _ => absurd h0 (by omega)
  | k + 1, d, s, _, h => by
    unfold readMore
    by_cases hd : (d.length : Int) < n
    · rw [if_pos hd, bind_run]
      rcases hr : read (n - d.length) s with ⟨e | b, s'⟩
      · exact .fails hd hr
      · dsimp only
        by_cases hb : b = []
        · subst hb; rw [if_pos rfl, raise_run]; exact .ends hd hr
        · rw [if_neg hb]
          refine .more hd hr hb (more_run read n k (d ++ b) s' (by omega) ?_)
          have := List.length_pos_iff.2 hb
          simp only [List.length_append]; omega
    · rw [if_neg hd, pure_run]; exact .enough (by omega)
theorem more_unique {read : Int → M S B} {n : Int} {d : B} {s : S} {R R' : Rs S B} (h : More read n d s R) (h' : More read n d s R') : R = R' := by
  induction h with
  | enough h => cases h' with
    | enough _ => rfl
    | fails h1 _ => omega
    | ends h1 _ => omega
    | more h1 _ _ _ => omega
  | fails h hr => cases h' with
    | enough h1 => omega
    | fails _ hr' => rw [hr] at hr'; simpa using hr'
    | ends _ hr' => rw [hr] at hr'; simp at hr'
    | more _ hr' _ _ => rw [hr] at hr'; simp at hr'
  | ends h hr => cases h' with
    | enough h1 => omega
    | fails _ hr' => rw [hr] at hr'; simp at hr'
    | ends _ hr' => rw [hr] at hr'; simp only [Prod.mk.injEq, true_and] at hr'; rw [hr']
    | more _ hr' hb _ => rw [hr] at hr'; simp only [Prod.mk.injEq, Except.ok.injEq] at hr'; exact absurd hr'.1.symm hb
  | more h hr hb _ ih => cases h' with
    | enough h1 => omega
    | fails _ hr' => rw [hr] at hr'; simp at hr'
    | ends _ hr' => rw [hr] at hr'; simp only [Prod.mk.injEq, Except.ok.injEq] at hr'; exact absurd hr'.1 hb
    | more _ hr' _ h2 => rw [hr] at hr'; simp only [Prod.mk.injEq, Except.ok.injEq] at hr'; obtain ⟨rfl, rfl⟩ := hr'; exact ih h2
theorem exact_only (read : Int → M S B) : Only (ExactSteps read) (readExact read) := by
  intro n s R
  rw [then_run]; unfold readExact ExactSteps
  rw [then_bind]
  refine then_congr fun d s => ?_
  rw [← then_run]
  exact ⟨fun h => more_unique h (more_run read n _ d s (by omega) (by omega)), fun h => h ▸ more_run read n _ d s (by omega) (by omega)⟩
/-- One byte is read, and it goes into the crc if there is one; no byte and the byte 0 end it. `again` is the rest of the loop. -/
def NullSteps (crc32 : B → Int → Int) (read : Int → M S B) (again : Option Int → M S (Option Int)) : Option Int → S → Rs S (Option Int) → Prop := fun crc s R =>
  Then (read 1 s) R fun b s =>
    let crc := match crc with | none => none | some c => some (crc32 b c)
    if b = [] ∨ b = [0] then Ret R crc s else Then (again crc s) R (Ret R)
theorem null_only (crc32 : B → Int → Int) (read : Int → M S B) (k : Nat) : Only (NullSteps crc32 read (untilNull crc32 read k)) (untilNull crc32 read (k + 1)) := by
  intro crc s R
  rw [then_run]
  simp only [untilNull, NullSteps]
  ways [Wv.lift_iff]
  cases crc <;> exact Iff.rfl

/-! ### The header -/

/-- One optional part: `m` for a flag with the bit, else the crc stays -/
def Part (f k : Nat) (m : Option Int → M S (Option Int)) (crc : Option Int) (s : S) (R : Rs S β) (go : Option Int → S → Prop) : Prop :=
  if bit f k = true then Then (m crc s) R go else go crc s
/-- The number of the last two bytes must be the low 16 bits of the crc of all before it. -/
def HeadCrcSteps (read : Int → M S B) (crc : Option Int) (s : S) (R : Rs S β) (go : S → Prop) : Prop := match crc with
  | none => go s
  | some c => Then (readExact read 2 s) R fun h s => if ((unle h : Nat) : Int) ≠ andI c 65535 then Err R (badGz (str (cs "Corrupted gzip header. Checksums do not match: " ++ hex4 (andI c 65535).toNat ++ cs " != " ++ hex4 (unle h)))) s else go s
/-- Two bytes for the length, and as many bytes as it says; both go into the crc. -/
def ExtraSteps (crc32 : B → Int → Int) (read : Int → M S B) : Option Int → S → Rs S (Option Int) → Prop := fun crc s R =>
  Then (readExact read 2 s) R fun l s => Then (readExact read (unle l : Nat) s) R fun e s => Ret R (match crc with | none => none | some c => some (crc32 e (crc32 l c))) s
theorem extra_only (crc32 : B → Int → Int) (read : Int → M S B) : Only (ExtraSteps crc32 read) (extraField crc32 read) := by
  intro crc s R
  rw [then_run]
  simp only [extraField, ExtraSteps]
  ways []
  cases crc <;> exact Iff.rfl
/-- What a member begins with: nothing at all is no member; two bytes 1F 8B; the method 8; the flags; the time; two bytes that nobody looks at. With no flag, or only that of a name, nothing else is checked. Else the parts are read in their order, each if its bit is there, and bit 1 asks for the check of the crc at the end. -/
def HeaderSteps (crc32 : B → Int → Int) (repr : B → T) (fuel : Nat) (read : Int → M S B) : S → Rs S (Option Int) → Prop := fun s R =>
  Then (read 2 s) R fun magic s =>
    if magic = [] then Ret R none s
    else if magic ≠ [31, 139] then Err R (badGz (str (cs "Not a gzipped file (" ++ repr magic ++ cs ")"))) s
    else Then (readExact read 8 s) R fun base s =>
      let flag := num base 1 1; let time : Option Int := some (num base 2 4 : Nat)
      if num base 0 1 ≠ 8 then Err R (badGz "Unknown compression method") s
      else if flag = 0 then Ret R time s
      else if flag = 8 then Then (untilNull crc32 read fuel none s) R fun _ s => Ret R time s
      else Part flag 2 (extraField crc32 read) (if bit flag 1 = true then some (crc32 (31 :: 139 :: base) 0) else none) s R fun crc s =>
        Part flag 3 (untilNull crc32 read fuel) crc s R fun crc s => Part flag 4 (untilNull crc32 read fuel) crc s R fun crc s => HeadCrcSteps read crc s R fun s => Ret R time s
theorem headCrc_iff (read : Int → M S B) (crc : Option Int) (s : S) (R : Rs S β) (go : S → Prop) : Then (headCrc read crc s) R (fun _ s => go s) ↔ HeadCrcSteps read crc s R go := by
  unfold headCrc HeadCrcSteps
  cases crc <;> ways [] <;> exact Iff.rfl
theorem header_only (crc32 : B → Int → Int) (repr : B → T) (fuel : Nat) (read : Int → M S B) : Only (fun (_ : Unit) => HeaderSteps crc32 repr fuel read) fun _ => readHeader crc32 repr fuel read := by
  intro _ s R
  rw [then_run]
  simp only [readHeader, HeaderSteps, Part]
  ways [headCrc_iff]
  refine then_congr fun m s => ite_iff Iff.rfl ?_
  by_cases h : m = [31, 139]
  · subst h
    simp only [ne_eq, not_true, if_false, List.cons_append, List.nil_append]
    go
  · simp only [ne_eq, h, not_false_eq_true, if_true]

/-! ### `_PaddedFile` -/

section
abbrev PR (U α : Type) := Rs (Pad × U) α
/-- All four attributes are new. -/
def PadInitSpec (f : Nat → B → M (Pad × U) Unit) : Prop := ∀ n d s, f n d s = (.ok (), { buffer := some d, length := d.length, file := n, at_ := some 0 }, s.2)
theorem padInit_proven : PadInitSpec (U := U) padInit := fun _ _ _ => rfl
/-- With no place in the buffer the file is asked. What the buffer has is given from there, and the place moves; else the place is None from then on, also if the file raises, and the rest of the buffer comes before what the file gives for the missing bytes. -/
def PadReadSteps (fread : Nat → Int → M U B) : Int → Pad × U → PR U B → Prop := fun n s R =>
  match s.1.at_ with
  | none => Wv.Sub (fread s.1.file n) s.1 s.2 R fun d u => Ret R d (s.1, u)
  | some r =>
    if r + n ≤ s.1.length then
      let s := ({ s.1 with at_ := some (r + n) }, s.2)
      match s.1.buffer with | none => Err R notBytes s | some b => Ret R (slice b r (r + n)) s
    else
      let s := ({ s.1 with at_ := none }, s.2)
      match s.1.buffer with | none => Err R notBytes s | some b => Wv.Sub (fread s.1.file (n - s.1.length + r)) s.1 s.2 R fun d u => Ret R (sliceFrom b r ++ d) (s.1, u)
theorem padRead_only (fread : Nat → Int → M U B) : Only (PadReadSteps fread) (padRead fread) := by
  intro n s R
  rw [then_run]
  simp only [padRead, PadReadSteps]
  ways [Wv.lift_iff]
  rcases h : s.1.at_ with _ | r <;> dsimp only <;> ways [Wv.lift_iff]
  refine ite_iff ?_ ?_ <;> rcases s.1.buffer with _ | b <;> simp [cut]
/-- With no place, the bytes are the buffer from then on; with one, it goes back by their number, and the bytes are taken to be those before it: they are not looked at. -/
def PrependSpec (f : B → M (Pad × U) Unit) : Prop := ∀ d s, f d s = (.ok (), match s.1.at_ with
  | none => { s.1 with buffer := some d, length := d.length, at_ := some 0 }
  | some r => { s.1 with at_ := some (r - d.length) }, s.2)
theorem prepend_proven : PrependSpec (U := U) padPrepend := by
  intro d s; simp only [padPrepend, bind_run, self_]; rcases s with ⟨⟨a, b, c, _ | r⟩, u⟩ <;> rfl
/-- The buffer is dropped, then the file is moved, and its answer given. -/
def PadSeekSteps (fseek : Nat → Int → M U Int) : Int → Pad × U → PR U Int → Prop := fun n s R =>
  let p := { s.1 with at_ := none, buffer := none }
  Wv.Sub (fseek s.1.file n) p s.2 R fun k u => Ret R k (p, u)
theorem padSeek_only (fseek : Nat → Int → M U Int) : Only (PadSeekSteps fseek) (padSeek fseek) := by
  intro n s R; rw [then_run]; simp only [padSeek, PadSeekSteps]; ways []
/-- A constant body: True, and nothing changes. -/
def PadSeekableSpec (f : M (Pad × U) Bool) : Prop := ∀ s, f s = (.ok true, s)
theorem padSeekable_proven : PadSeekableSpec (U := U) padSeekable := fun _ => rfl
end

/-! ### `_GzipReader` -/

section
variable {O : Type} (W : RW U O)
abbrev GR (U O α : Type) := Rs (Rd O × U) α
/-- A method of the `_PaddedFile`: its outcome, and the object with the file as it is then -/
def OnPad (m : M (Pad × U) α) (s : Rd O × U) (R : GR U O β) (k : α → Rd O × U → Prop) : Prop :=
  (∀ e p u, m (s.1.fp, s.2) = (.error e, p, u) → R = (.error e, { s.1 with fp := p }, u)) ∧ ∀ a p u, m (s.1.fp, s.2) = (.ok a, p, u) → k a ({ s.1 with fp := p }, u)
theorem onPad_iff (m : M (Pad × U) α) (s : Rd O × U) (R : GR U O β) (k : α → Rd O × U → Prop) : Then (onPad m s) R k ↔ OnPad m s R k := by
  unfold onPad OnPad
  rcases m (s.1.fp, s.2) with ⟨e | a, p, u⟩ <;> dsimp only
  · rw [then_error]; simp
  · rw [then_ok]; simp
/-- A step of the decompressor; without one (after `close`) an AttributeError -/
def OnDec (n : String) (f : O → M U α) (s : Rd O × U) (R : GR U O β) (k : α → Rd O × U → Prop) : Prop := match s.1.dec with
  | none => Err R (noneAttr n) s
  | some d => Wv.Sub (f d) s.1 s.2 R fun a u => k a (s.1, u)
theorem onDec_iff (n : String) (f : O → M U α) (s : Rd O × U) (R : GR U O β) (k : α → Rd O × U → Prop) : Then (onDec n f s) R k ↔ OnDec n f s R k := by
  unfold onDec OnDec
  ways []
  rcases h : s.1.dec with _ | d <;> dsimp only <;> ways []
theorem onPad_congr {m : M (Pad × U) α} {s : Rd O × U} {R : GR U O β} {k k' : α → Rd O × U → Prop} (h : ∀ a s, k a s ↔ k' a s) : OnPad m s R k ↔ OnPad m s R k' := by
  have : k = k' := by funext a v; exact propext (h a v)
  rw [this]
theorem onDec_congr {n : String} {f : O → M U α} {s : Rd O × U} {R : GR U O β} {k k' : α → Rd O × U → Prop} (h : ∀ a s, k a s ↔ k' a s) : OnDec n f s R k ↔ OnDec n f s R k' := by
  have : k = k' := by funext a v; exact propext (h a v)
  rw [this]
/-- A new `_PaddedFile` of the file; `_eof` False, `_pos` 0, `_size` -1; a new decompressor; `_new_member` True and no time. `_crc` and `_stream_size` are not set. -/
def RdInitSteps : Nat → Rd O × U → GR U O Unit → Prop := fun f s R =>
  let r := { s.1 with fp := { buffer := some [], length := 0, file := f, at_ := some 0 }, eof := false, pos := 0, size := -1 }
  Wv.Sub W.newDec r s.2 R fun d u => Ret R () ({ r with dec := some d, fresh := true, mtime := none }, u)
theorem rdInit_only : Only (RdInitSteps W) (rdInit W) := by
  intro f s R
  rw [then_run]; simp only [rdInit, newDec, RdInitSteps]; ways [onPad_iff]
  have e : ∀ s : Pad × U, padInit f [] s = (.ok (), { buffer := some [], length := 0, file := f, at_ := some 0 }, s.2) := fun s => rfl
  simp only [OnPad, e]
  first | exact Iff.rfl | simp
def InitReadSpec (f : G U O Unit) : Prop := ∀ s, f s = (.ok (), { s.1 with crc := some (W.crc32 [] 0), ssize := some 0 }, s.2)
theorem initRead_proven : InitReadSpec W (initRead W) := fun _ => rfl
/-- No member is False and leaves the time as it was; else the time of the header is kept. -/
def RdHeaderSteps : Rd O × U → GR U O Bool → Prop := fun s R =>
  OnPad (readHeader W.crc32 W.repr W.fuel (padRead W.fread)) s R fun t s => match t with
    | none => Ret R false s
    | some t => Ret R true ({ s.1 with mtime := some t }, s.2)
theorem rdHeader_only : Only (fun (_ : Unit) => RdHeaderSteps W) fun _ => rdHeader W := by
  intro _ s R
  rw [then_run]; simp only [rdHeader, RdHeaderSteps]; ways [onPad_iff]
  refine onPad_congr fun t s => ?_
  cases t <;> dsimp only <;> ways []
/-- An attribute that may not be there yet -/
def Attr (n : String) (x : Option α) (s : Rd O × U) (R : GR U O β) (k : α → Prop) : Prop := match x with | none => Err R (lacks n) s | some a => k a
theorem get_iff (n : String) (x : Option α) (s : Rd O × U) (R : GR U O β) (k : α → Rd O × U → Prop) : Then (lift (get n x) s) R k ↔ Attr n x s R fun a => k a s := by
  rw [Wv.lift_iff]; cases x <;> simp [get, Attr, Err]
/-- Bytes of 0 are skipped; the first other byte is put back, the end of the file is no byte. `again` is the rest of the loop. -/
def ZeroSteps (again : G U O B) : Rd O × U → GR U O B → Prop := fun s R => OnPad (padRead W.fread 1) s R fun c s => if c = [0] then Then (again s) R (Ret R) else Ret R c s
theorem zeros_only (k : Nat) : Only (fun (_ : Unit) => ZeroSteps W (zeros W k)) fun _ => zeros W (k + 1) := by
  intro _ s R
  rw [then_run]; simp only [zeros, ZeroSteps]; ways [onPad_iff]
  try exact Iff.rfl
/-- Eight bytes: the crc and then the size modulo 2^32 must be those of the data; a wrong crc is said before a wrong size. Then the bytes of 0 are skipped. -/
def ReadEofSteps : Rd O × U → GR U O Unit → Prop := fun s R =>
  OnPad (readExact (padRead W.fread) 8) s R fun t s =>
    let c : Int := (unle (t.take 4) : Nat)
    Attr "_crc" s.1.crc s R fun own =>
    if c ≠ own then Err R (badGz (str (cs "CRC check failed " ++ readEof.hexI c ++ cs " != " ++ readEof.hexI own))) s
    else Attr "_stream_size" s.1.ssize s R fun size =>
      if ((unle (t.drop 4) : Nat) : Int) ≠ andI size 4294967295 then Err R (badGz "Incorrect length of data produced") s
      else Then (zeros W W.fuel s) R fun c s => if c ≠ [] then OnPad (padPrepend c) s R fun _ s => Ret R () s else Ret R () s
theorem attr_congr {n : String} {x : Option α} {s : Rd O × U} {R : GR U O β} {k k' : α → Prop} (h : ∀ a, k a ↔ k' a) : Attr n x s R k ↔ Attr n x s R k' := by
  have : k = k' := by funext a; exact propext (h a)
  rw [this]
macro "gor" : tactic => `(tactic| repeat' first
  | exact Iff.rfl
  | refine onPad_congr fun _ _ => ?_
  | refine onDec_congr fun _ _ => ?_
  | refine attr_congr fun _ => ?_
  | refine Wv.sub_congr fun _ _ => ?_
  | refine then_congr fun _ _ => ?_
  | refine ite_iff ?_ ?_)
theorem readEof_only : Only (fun (_ : Unit) => ReadEofSteps W) fun _ => readEof W := by
  intro _ s R
  rw [then_run]; simp only [readEof, ReadEofSteps]; ways [onPad_iff, get_iff]
  gor
/-- What is behind the end of a member: its sums are checked, and a new decompressor made -/
def EndSteps (s : Rd O × U) (R : GR U O β) (k : Rd O × U → Prop) : Prop := OnDec "eof" W.deof s R fun e s =>
  if e = true then Then (readEof W s) R fun _ s => Wv.Sub W.newDec { s.1 with fresh := true } s.2 R fun d u => k ({ s.1 with fresh := true, dec := some d }, u) else k s
/-- What is read of the file goes to the decompressor, with the size that is asked for; what it did not use goes back to the file. -/
def FeedSteps (size : Int) (s : Rd O × U) (R : GR U O (Option (B × B))) : Prop := OnDec "needs_input" W.needs s R fun n s =>
  let go (buf : B) (s : Rd O × U) : Prop := OnDec "decompress" (fun o => W.decompress o buf size) s R fun d s => OnDec "unused_data" W.unused s R fun u s =>
    if u ≠ [] then OnDec "unused_data" W.unused s R fun u s => OnPad (padPrepend u) s R fun _ s => Ret R (some (buf, d)) s else Ret R (some (buf, d)) s
  if n = true then OnPad (padRead W.fread 131072) s R go else go [] s
/-- One pass: the end of a member; then, for a new member, new sums and the header, and with no header the size is known and it is the end; then the data. -/
def PassSteps : Int → Rd O × U → GR U O (Option (B × B)) → Prop := fun size s R => EndSteps W s R fun s =>
  if s.1.fresh = true then Then (rdHeader W ({ s.1 with crc := some (W.crc32 [] 0), ssize := some 0 }, s.2)) R fun h s =>
    if h = false then Ret R none ({ s.1 with size := s.1.pos }, s.2) else FeedSteps W size ({ s.1 with fresh := false }, s.2) R
  else FeedSteps W size s R
theorem pass_only : Only (PassSteps W) (readPass W) := by
  intro size s R
  rw [then_run]; simp only [readPass, nextMember, newDec, initRead, PassSteps, EndSteps, FeedSteps]; ways [onPad_iff, onDec_iff]
  gor
/-- Passes until there is data or no member. A pass that read nothing and gave nothing is the end of a file that is cut. -/
def LoopSteps (again : G U O (Option B)) (size : Int) (s : Rd O × U) (R : GR U O (Option B)) : Prop := Then (readPass W size s) R fun x s => match x with
  | none => Ret R none s
  | some (buf, d) => if d ≠ [] then Ret R (some d) s else if buf = [] then Err R ended s else Then (again s) R (Ret R)
theorem loop_only (k : Nat) : Only (fun size => LoopSteps W (readLoop W size k) size) fun size => readLoop W size (k + 1) := by
  intro size s R
  rw [then_run]; simp only [readLoop, LoopSteps]; ways []
  refine then_congr fun x s => ?_
  rcases x with _ | ⟨b, d⟩ <;> dsimp only <;> ways []
  try exact Iff.rfl
/-- 0 is no byte, with nothing read. The data goes into the crc, the size of the member and the place. Below 0, everything: the data of reads of 2^63-1 until one gives nothing. -/
def ReadSteps (all : G U O B) : Int → Rd O × U → GR U O B → Prop := fun size s R =>
  if size < 0 then R = all s
  else if size = 0 then Ret R [] s
  else Then (readLoop W size W.fuel s) R fun x s => match x with
    | none => Ret R [] s
    | some d => Attr "_crc" s.1.crc s R fun c =>
      let r := { s.1 with crc := some (W.crc32 d c) }
      Attr "_stream_size" s.1.ssize (r, s.2) R fun n => Ret R d ({ r with ssize := some (n + d.length), pos := r.pos + d.length }, s.2)
theorem rdRead_only : Only (ReadSteps W (readAll W W.fuel)) (rdRead W) := by
  intro size s R
  unfold rdRead ReadSteps
  by_cases h : size < 0
  · simp only [h, if_true]
  simp only [h, if_false]
  rw [then_run]; simp only [readSome]; ways []
  refine ite_iff Iff.rfl (then_congr fun x s => ?_)
  rcases x with _ | d <;> dsimp only <;> ways [get_iff]
  gor
def AllSteps (again : G U O B) : Rd O × U → GR U O B → Prop := fun s R => Then (rdRead W 9223372036854775807 s) R fun d s => if d = [] then Ret R [] s else Then (again s) R fun r s => Ret R (d ++ r) s
theorem readAll_only (k : Nat) : Only (fun (_ : Unit) => AllSteps W (readAll W k)) fun _ => readAll W (k + 1) := by
  intro _ s R
  rw [then_run]; simp only [readAll, AllSteps]
  rw [show rdRead W 9223372036854775807 = readSome W 9223372036854775807 from rfl]; ways []
/-- The file goes to its begin with no buffer; the place is 0; a new decompressor for a new member. The size that is known, the time and the sums stay. -/
def RewindSteps : Rd O × U → GR U O Unit → Prop := fun s R =>
  OnPad (padSeek W.fseek 0) s R fun _ s => let r := { s.1 with eof := false, pos := 0 }
    Wv.Sub W.newDec r s.2 R fun d u => Ret R () ({ r with dec := some d, fresh := true }, u)
theorem rewind_only : Only (fun (_ : Unit) => RewindSteps W) fun _ => rdRewind W := by
  intro _ s R
  rw [then_run]; simp only [rdRewind, newDec, RewindSteps]; ways [onPad_iff]
end

/-! ### `compress` and `decompress` -/

section
/-- The time of a header: the whole seconds of a time from 0 up to 2^32, and 0 for any other, also a NaN -/
def SecsSpec (f : Tm → Int) : Prop := (∀ n, 0 ≤ n → n < 4294967296 → f (.int n) = n) ∧ (∀ n, n < 0 ∨ 4294967296 ≤ n → f (.int n) = 0) ∧
  (∀ x, Binary64.F64.le (.ofInt 0) x = true → Binary64.F64.lt x (.ofInt 4294967296) = true → f (.float x) = x.truncInt) ∧ ∀ x, Binary64.F64.le (.ofInt 0) x = false ∨ Binary64.F64.lt x (.ofInt 4294967296) = false → f (.float x) = 0
theorem secs_proven : SecsSpec Tm.secs := by
  refine ⟨fun n h h' => ?_, fun n h => ?_, fun x h h' => ?_, fun x h => ?_⟩ <;> simp only [Tm.secs]
  · rw [if_pos ⟨h, h'⟩]
  · rw [if_neg (by omega)]
  · rw [if_pos ⟨h, h'⟩]
  · rw [if_neg (by rintro ⟨a, b⟩; rcases h with h | h <;> simp_all)]
/-- zlib makes the whole with a header (wbits 31) of the level. Then the clock is asked if the time is None. The first four bytes stay, the time is put in, the byte 8 stays, the byte 9 becomes 255, and the rest stays. -/
def CompressSteps (zcompress : B → Int → Int → M U B) (now : M U Tm) : B × Int × Option Tm → U → Rs U B → Prop := fun a s R =>
  Then (zcompress a.1 a.2.1 31 s) R fun z s =>
    let go (t : Tm) (s : U) : Prop := match z.drop 8 with
      | [] => Err R (.indexError "index out of range") s
      | x :: _ => if ¬(0 ≤ t.secs ∧ t.secs < 4294967296) then Err R u32Err s else if ¬x < 256 then Err R (.named "error" "'B' format requires 0 <= number <= 255") s
        else Ret R (z.take 4 ++ le 4 t.secs.toNat ++ [x, 255] ++ z.drop 10) s
    match a.2.2 with | some t => go t s | none => Then (now s) R go
theorem stamp_eq (z : B) (t : Int) : stamp z t = match z.drop 8 with
    | [] => .error (.indexError "index out of range")
    | x :: _ => if ¬(0 ≤ t ∧ t < 4294967296) then .error u32Err else if ¬x < 256 then .error (.named "error" "'B' format requires 0 <= number <= 255") else .ok (z.take 4 ++ le 4 t.toNat ++ [x, 255] ++ z.drop 10) := by
  unfold stamp
  rcases h : z.drop 8 with _ | ⟨x, r⟩
  · rfl
  have hl : 8 < z.length := by
    have := congrArg List.length h
    simp only [List.length_drop, List.length_cons] at this; omega
  have h4 : 4 - z.length = 0 := by omega
  by_cases ht : 0 ≤ t ∧ t < 4294967296
  · by_cases hx : x < 256
    · have : pack [(F.l, t), (F.b, (x : Int)), (F.b, 255)] = .ok (le 4 t.toNat ++ [x, 255]) := by
        rw [pack_ok _ (by
          intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl
          · exact ht
          · exact ⟨by simp, by simp only [F.size]; omega⟩
          · decide)]
        simp [F.size, Wv.le, Nat.mod_eq_of_lt hx]
      simp [ht, hx, this, h4, bind, Except.bind, pure, Except.pure]
    · have : pack [(F.l, t), (F.b, (x : Int)), (F.b, 255)] = .error (.named "error" "'B' format requires 0 <= number <= 255") :=
        pack_err [(F.l, t)] [(F.b, 255)] .b x (by intro p hp; simp only [List.mem_singleton] at hp; subst hp; exact ht) (by intro h; have := h.2; simp only [F.size] at this; omega)
      simp [ht, hx, this, bind, Except.bind, pure, Except.pure]
  · have : pack [(F.l, t), (F.b, (x : Int)), (F.b, 255)] = .error u32Err := pack_err [] _ .l t (by simp) ht
    simp [ht, this, bind, Except.bind, pure, Except.pure]
theorem compress_only (zcompress : B → Int → Int → M U B) (now : M U Tm) : Only (CompressSteps zcompress now) fun a => compress zcompress now a.1 a.2.1 a.2.2 := by
  intro a s R
  rw [then_run]; simp only [compress, CompressSteps]; ways [Wv.lift_iff]
  have key : ∀ (z : B) (t : Tm) (s : U), ((∀ e, stamp z t.secs = .error e → R = (.error e, s)) ∧ ∀ b, stamp z t.secs = .ok b → R = (.ok b, s)) ↔
      (match z.drop 8 with
      | [] => R = (.error (.indexError "index out of range"), s)
      | x :: _ => if ¬(0 ≤ t.secs ∧ t.secs < 4294967296) then R = (.error u32Err, s) else if ¬x < 256 then R = (.error (.named "error" "'B' format requires 0 <= number <= 255"), s) else R = (.ok (z.take 4 ++ le 4 t.secs.toNat ++ [x, 255] ++ z.drop 10), s)) := by
    intro z t s
    rw [stamp_eq]
    rcases z.drop 8 with _ | ⟨x, r⟩ <;> dsimp only
    · simp
    · by_cases h1 : 0 ≤ t.secs ∧ t.secs < 4294967296 <;> by_cases h2 : x < 256 <;> simp only [h1, h2, not_true, not_false_eq_true, if_true, if_false] <;> simp
  refine then_congr fun z s => ?_
  rcases a.2.2 with _ | t <;> dsimp only <;> ways [Wv.lift_iff]
  · exact then_congr fun t s => (key z t s).symm
  · exact (key z t s).symm
/-- What `io.BytesIO(d).read` gives, for a header: the header is read from the bytes, and `at_` is where they stop. -/
abbrev headOf (crc32 : B → Int → Int) (repr : B → T) (d : B) : Rs (B × Nat) (Option Int) := readHeader crc32 repr (d.length + 2) ioRead (d, 0)
/-- One member: with no header, all data so far; an exception of the header is the outcome. The bytes behind the header go to the decompressor; it must have found an end with eight bytes behind it; those are the crc and the size modulo 2^32 of the data; the bytes of 0 behind them are dropped, and the rest is the next member.
`again` is the rest of the loop. -/
def MemberSteps (crc32 : B → Int → Int) (repr : B → T) (inflate : Inflate U) (again : List B → B → M U B) : List B × B → U → Rs U B → Prop := fun a s R =>
  match headOf crc32 repr a.2 with
  | (.error e, _) => Err R e s
  | (.ok none, _) => Ret R a.1.flatten s
  | (.ok (some _), _, at_) => Then (inflate (a.2.drop at_) s) R fun x s =>
    let (d, eof, rest) := x
    if eof = false ∨ rest.length < 8 then Err R ended s
    else if ((num rest 0 4 : Nat) : Int) ≠ crc32 d 0 then Err R (badGz "CRC check failed") s
    else if ((num rest 4 4 : Nat) : Int) ≠ andI d.length 4294967295 then Err R (badGz "Incorrect length of data produced") s
    else Then (again (a.1 ++ [d]) (lstrip0 (rest.drop 8)) s) R (Ret R)
theorem member_only (crc32 : B → Int → Int) (repr : B → T) (inflate : Inflate U) (k : Nat) : Only (MemberSteps crc32 repr inflate (members crc32 repr inflate k)) fun a => members crc32 repr inflate (k + 1) a.1 a.2 := by
  intro a s R
  rw [then_run]; simp only [members, MemberSteps, headOf]; ways [Wv.lift_iff]
  rcases readHeader crc32 repr (a.2.length + 2) ioRead (a.2, 0) with ⟨e | t, d, n⟩ <;> dsimp only
  · simp
  rcases t with _ | t
  · constructor
    · intro h; refine ⟨fun e he => by simp at he, fun a ha => ?_⟩
      cases ha; dsimp only; ways []; exact h
    · intro h; have := h.2 _ rfl; dsimp only at this; revert this; ways []; exact id
  · constructor
    · intro h; refine ⟨fun e he => by simp at he, fun a ha => ?_⟩
      cases ha; dsimp only; ways []; exact h
    · intro h; have := h.2 _ rfl; dsimp only at this; revert this; ways []; exact id
/-- `decompress` begins with no data. -/
def DecompressSpec (crc32 : B → Int → Int) (repr : B → T) (inflate : Inflate U) (f : Nat → B → M U B) : Prop := ∀ fuel d, f fuel d = members crc32 repr inflate fuel [] d
end
end
end PyLean.TextLibs.Gz
