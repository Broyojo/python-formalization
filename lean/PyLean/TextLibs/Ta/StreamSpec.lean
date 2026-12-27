import PyLean.TextLibs.Ta.Stream
import PyLean.Binary64.Exact

/-!
What the methods of `_Stream` do, step by step: what each asks of the file, of the objects of the compression modules and of the clock, in which order and with which arguments, and what it does to the attributes, for each answer and exception. `k` is what must hold of the result, `h` of an exception.
-/

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace PyLean.TextLibs.Ta

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Tb (T)
open PyLean.TextLibs.Wv (B low self_ set_ lift)
open PyLean.TextLibs.Gz (slice sliceFrom)
open PyLean.TextLibs.Sh (Only Go Ret Err run_iff tries_bind tries_pure tries_raise tries_ite tries_finally)

section
variable {U F D N : Type}
abbrev Exn (U F D N : Type) := PyExc → Stm F D N × U → Prop
/-- An attribute that is set; else the AttributeError with its name -/
def Has {α : Type} (h : Exn U F D N) (n : String) (a : Option α) (s : Stm F D N × U) (k : α → Prop) : Prop := match a with | some a => k a | none => h (noAttr n) s
theorem tries_attr {α : Type} {n : String} {f : Stm F D N → Option α} {s : Stm F D N × U} {k : α → Stm F D N × U → Prop} {h : Exn U F D N} : Tries (attr n f s) k h ↔ Has h n (f s.1) s fun a => k a s := by
  unfold attr Has; pushO []; cases f s.1 <;> pushO []
theorem has_congr {α : Type} {h : Exn U F D N} {n : String} {a : Option α} {s : Stm F D N × U} {k k' : α → Prop} (H : ∀ a, k a ↔ k' a) : Has h n a s k ↔ Has h n a s k' := by cases a with | none => rfl | some a => exact H a
macro "pushS" "[" l:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| pushO [aName, aMode, aType, aFile, aSize, aBuf, aPos, aCrc, aCmp, aExc, aExt, aZlib, tries_attr, $l,*])
macro "fitS" : tactic => `(tactic| repeat' first
  | exact Iff.rfl
  | refine has_congr fun _ => ?_
  | refine tries_congr (fun _ _ => ?_) fun _ _ => ?_
  | refine val_congr (fun _ _ => ?_) fun _ _ => ?_
  | refine ite_iff ?_ ?_)
variable (W : StW U F D N) (h : Exn U F D N)

/-! ### The file -/

/-- A `read` of the file with this number. The first `read` of a proxy gives what it has kept, whatever the number, and from then on it is the file. -/
def FReadIs (n : Int) (s : Stm F D N × U) (k : B → Stm F D N × U → Prop) : Prop := Has h "fileobj" s.1.fileobj s fun f => match f with
  | .file f => Out h (W.read f n) s k
  | .proxy ⟨_, _, some f⟩ => Out h (W.read f n) s k
  | .proxy ⟨f, b, none⟩ => k b ({ s.1 with fileobj := some (.proxy ⟨f, b, some f⟩) }, s.2)
def FWriteIs (b : B) (s : Stm F D N × U) (k : Unit → Stm F D N × U → Prop) : Prop := Has h "fileobj" s.1.fileobj s fun f => match f with
  | .file f => Out h (W.write f b) s k
  | .proxy _ => h (.named "AttributeError" "'_StreamProxy' object has no attribute 'write'") s
def FCloseIs (s : Stm F D N × U) (k : Unit → Stm F D N × U → Prop) : Prop := Has h "fileobj" s.1.fileobj s fun f => match f with | .file f => Out h (W.close f) s k | .proxy p => Out h (W.close p.fileobj) s k
theorem fread_iff (n : Int) (s : Stm F D N × U) (k : B → Stm F D N × U → Prop) : FReadIs W h n s k ↔ Tries (fread W n s) k h := by
  unfold FReadIs fread; pushS []; refine has_congr fun f => ?_
  rcases f with f | ⟨f, b, _ | o⟩ <;> pushS []
theorem fwrite_iff (b : B) (s : Stm F D N × U) (k : Unit → Stm F D N × U → Prop) : FWriteIs W h b s k ↔ Tries (fwrite W b s) k h := by
  unfold FWriteIs fwrite; pushS []; refine has_congr fun f => ?_
  cases f <;> pushS []
theorem fclose_iff (s : Stm F D N × U) (k : Unit → Stm F D N × U → Prop) : FCloseIs W h s k ↔ Tries (fclose W s) k h := by
  unfold FCloseIs fclose; pushS []; refine has_congr fun f => ?_
  cases f <;> pushS []

/-! ### Writing -/

/-- The bytes come behind those that wait. As long as more than `bufsize` wait, that many of the first are one `write` of the file and leave. -/
def WriteRawIs (b : B) (s : Stm F D N × U) (k : Unit → Stm F D N × U → Prop) : Prop := Has h "buf" s.1.buf s fun b0 =>
  Loop h (fun (_ : Unit) s k => Has h "buf" s.1.buf s fun b => Has h "bufsize" s.1.bufsize s fun n =>
    if n < (b.length : Int) then FWriteIs W h (slice b 0 n) s fun _ s => k (.inl ()) ({ s.1 with buf := some (sliceFrom b n) }, s.2) else k (.inr ()) s) W.fuel () ({ s.1 with buf := some (b0 ++ b) }, s.2) k
theorem writeRaw_iff (b : B) (s : Stm F D N × U) (k : Unit → Stm F D N × U → Prop) : WriteRawIs W h b s k ↔ Tries (writeRaw W b s) k h := by
  unfold WriteRawIs writeRaw; pushS []; refine has_congr fun b0 => ?_
  refine loop_iff (fun _ s k => ?_) _ _ _ _
  pushS [fwrite_iff]; fitS
/-- With gzip the checksum goes on over the bytes as they are given. The position goes on by their number. Then what the compressor makes of them, or for "tar" the bytes themselves, is written. -/
def WriteIs (b : B) (s : Stm F D N × U) (k : Unit → Stm F D N × U → Prop) : Prop := Has h "comptype" s.1.comptype s fun t =>
  let rest := fun (s : Stm F D N × U) => Has h "pos" s.1.pos s fun p =>
    let s := ({ s.1 with pos := some (p + b.length) }, s.2)
    if t = cs "tar" then WriteRawIs W h b s k else Has h "cmp" s.1.cmp s fun c => Out h (W.compress c b) s fun b s => WriteRawIs W h b s k
  if t = cs "gz" then (if s.1.zlib = true then Has h "crc" s.1.crc s fun c => rest ({ s.1 with crc := some (W.crc32 b c) }, s.2) else h (noAttr "zlib") s) else rest s
theorem stWrite_iff (b : B) (s : Stm F D N × U) (k : Unit → Stm F D N × U → Prop) : WriteIs W h b s k ↔ Tries (stWrite W b s) k h := by
  obtain ⟨x, u⟩ := s
  unfold WriteIs stWrite; pushS [← writeRaw_iff]
  cases hc : x.comptype with
  | none => simp only [Has]
  | some t =>
    simp only [Has]
    by_cases hg : t = cs "gz"
    · subst hg
      have : ¬(cs "gz" = cs "tar") := by decide
      by_cases hz : x.zlib = true
      · simp only [if_true, hz, this, if_false, hc, ne_eq, not_false_eq_true]; fitS
      · simp only [if_true, hz, if_false]; rfl
    · by_cases ht : t = cs "tar"
      · simp only [hg, ht, hc, if_true, if_false, ne_eq, not_true]; fitS
      · simp only [hg, ht, hc, if_true, if_false, ne_eq, not_false_eq_true]; fitS

/-! ### Reading -/

/-- What waits, and block after block of the file until there are `size` bytes or a block is empty; the first `size` are the result and the others wait. -/
def ReadRawIs (size : Int) (s : Stm F D N × U) (k : B → Stm F D N × U → Prop) : Prop := Has h "buf" s.1.buf s fun b0 =>
  Loop h (fun (t : B) s k => if (t.length : Int) < size then Has h "bufsize" s.1.bufsize s fun n => FReadIs W h n s fun b s => if b = [] then k (.inr t) s else k (.inl (t ++ b)) s else k (.inr t) s) W.fuel b0 s
    fun t s => k (slice t 0 size) ({ s.1 with buf := some (sliceFrom t size) }, s.2)
theorem readRaw_iff (size : Int) (s : Stm F D N × U) (k : B → Stm F D N × U → Prop) : ReadRawIs W h size s k ↔ Tries (readRaw W size s) k h := by
  unfold ReadRawIs readRaw; pushS []; refine has_congr fun b0 => ?_
  refine loop_iff (fun _ s k => ?_) _ _ _ _
  pushS [fread_iff]; fitS
/-- An exception of the class in the attribute `exception` becomes the ReadError; another goes on. -/
def Caught : Exn U F D N := fun e s => Has h "exception" s.1.exc s fun c => if W.isA c e = true then h (.named "ReadError" "invalid compressed data") s else h e s
/-- One pass with the bytes `t` so far. With `size` of them it is the end. For gzip the bytes that wait go to the decompressor, or a new block of the file if none wait; it may give what is missing and no more, and what it has not used waits. The others are asked whether they need input, and get a block of the file or, if not,
no bytes. An empty block ends it. -/
def ReadPassIs (size : Int) (t : B) (s : Stm F D N × U) (k : B ⊕ B → Stm F D N × U → Prop) : Prop :=
  if (t.length : Int) < size then Has h "comptype" s.1.comptype s fun ct =>
    if ct = cs "gz" then Has h "buf" s.1.buf s fun b =>
      let go := fun (c : B) (s : Stm F D N × U) => if c = [] then k (.inr t) s else
        Has (Caught W h) "cmp" s.1.cmp s fun d => Out (Caught W h) (W.decompress d c (size - t.length)) s fun x s => Out (Caught W h) (W.tail d) s fun r s => k (.inl (t ++ x)) ({ s.1 with buf := some r }, s.2)
      if b = [] then Has h "bufsize" s.1.bufsize s fun n => FReadIs W h n s go else go b ({ s.1 with buf := some [] }, s.2)
    else Has h "cmp" s.1.cmp s fun d => Out h (W.needs d) s fun need s =>
      let go := fun (c : B) (s : Stm F D N × U) => Has (Caught W h) "cmp" s.1.cmp s fun d => Out (Caught W h) (W.decompress d c (size - t.length)) s fun x s => k (.inl (t ++ x)) s
      if need = true then Has h "bufsize" s.1.bufsize s fun n => FReadIs W h n s fun c s => if c = [] then k (.inr t) s else go c s else go [] s
  else k (.inr t) s
theorem guarded_iff (m : SM U F D N B) (s : Stm F D N × U) (k : B → Stm F D N × U → Prop) : Tries (guarded W m s) k h ↔ Tries (m s) k (Caught W h) := by
  unfold guarded Caught; pushS []; rfl
theorem pass_iff' (size : Int) (t : B) (s : Stm F D N × U) (k : B ⊕ B → Stm F D N × U → Prop) : ReadPassIs W h size t s k ↔ Tries (stPass W size t s) k h := by
  obtain ⟨x, u⟩ := s
  unfold ReadPassIs stPass; rw [tries_ite]
  by_cases hs : (t.length : Int) < size
  · rw [if_pos hs, if_neg (by simpa using hs)]
    have tail : ∀ (x : Stm F D N) (u : U) (c : B), (if c = [] then k (.inr t) (x, u) else Has (Caught W h) "cmp" x.cmp (x, u) fun d => Out (Caught W h) (W.decompress d c (size - t.length)) (x, u) fun y s => Out (Caught W h) (W.tail d) s fun r s => k (.inl (t ++ y)) ({ s.1 with buf := some r }, s.2)) ↔
        Tries ((if c = [] then (pure (.inr t) : SM U F D N (B ⊕ B)) else do
          let d ← guarded W (do
            let d ← low (W.decompress (← aCmp) c (size - t.length))
            let r ← low (W.tail (← aCmp))
            set_ fun x => { x with buf := some r }
            return d)
          return .inl (t ++ d)) (x, u)) k h := by
      intro x u c; rw [tries_ite]; refine ite_iff (by pushS []) ?_
      pushS [guarded_iff]
      cases hc : x.cmp with
      | none => simp only [Has]
      | some d => simp only [Has]; fitS
    pushS []
    refine has_congr fun ct => ite_iff ?_ ?_
    · refine has_congr fun b => ?_
      by_cases hb : b = []
      · simp only [hb, ne_eq, not_true, if_true, if_false]; pushS [← fread_iff]
        refine has_congr fun n => ?_
        rw [fread_iff, fread_iff]; refine tries_congr (fun c s => ?_) fun _ _ => Iff.rfl
        refine (tail s.1 s.2 c).trans ?_; rw [tries_ite]; pushS []
      · simp only [hb, ne_eq, not_false_eq_true, if_true, if_false]
        have := tail { x with buf := some [] } u b; rw [if_neg hb, if_neg hb] at this; refine Iff.trans ?_ (this.trans ?_)
        · simp only [hb, if_false]
        · pushS []
    · refine has_congr fun d => tries_congr (fun need u => ?_) fun _ _ => Iff.rfl
      cases need with
      | true =>
        simp only [if_true, true_and]; pushS [← fread_iff, guarded_iff]
      | false => simp only [Bool.false_eq_true, if_false, false_and]; pushS [guarded_iff]
  · rw [if_neg hs, if_pos (by simpa using hs)]; pushS []
/-- "tar" is `__read`; every other type is pass after pass with no bytes at first. -/
def ReadInIs (size : Int) (s : Stm F D N × U) (k : B → Stm F D N × U → Prop) : Prop := Has h "comptype" s.1.comptype s fun ct => if ct = cs "tar" then ReadRawIs W h size s k else Loop h (ReadPassIs W h size) W.fuel [] s k
theorem readIn_iff (size : Int) (s : Stm F D N × U) (k : B → Stm F D N × U → Prop) : ReadInIs W h size s k ↔ Tries (readIn W size s) k h := by
  unfold ReadInIs readIn; pushS []; refine has_congr fun ct => ite_iff (readRaw_iff W h _ _ _) (loop_iff (pass_iff' W h size) _ _ _ _)
/-- None is the AssertionError; the position goes on by the number of the bytes. -/
def ReadIs' (size : Option Int) (s : Stm F D N × U) (k : B → Stm F D N × U → Prop) : Prop := match size with
  | none => h (.assertionError "") s
  | some n => ReadInIs W h n s fun b s => Has h "pos" s.1.pos s fun p => k b ({ s.1 with pos := some (p + b.length) }, s.2)
theorem stRead_iff (size : Option Int) (s : Stm F D N × U) (k : B → Stm F D N × U → Prop) : ReadIs' W h size s k ↔ Tries (stRead W size s) k h := by
  unfold ReadIs' stRead; cases size with
  | none => pushS []
  | some n => dsimp only; rw [readIn_iff]; pushS []
/-- Up to `n` reads of `bufsize`, until one is empty -/
def Skip : Nat → Stm F D N × U → (Stm F D N × U → Prop) → Prop
  | 0, s, k => k s
  | n + 1, s, k => Has h "bufsize" s.1.bufsize s fun z => ReadIs' W h (some z) s fun b s => if b = [] then k s else Skip n s k
theorem skip_iff : ∀ n (s : Stm F D N × U) (k : Unit → Stm F D N × U → Prop), Skip W h n s (k ()) ↔ Tries (seekGo W n s) k h
  | 0, s, k => by unfold Skip seekGo; pushS []
  | n + 1, s, k => by
    unfold Skip seekGo; pushS [← stRead_iff]; refine has_congr fun z => ?_
    rw [stRead_iff, stRead_iff]; exact tries_congr (fun b s => ite_iff Iff.rfl (skip_iff n s k)) fun _ _ => Iff.rfl
/-- A place before the present one is the StreamError. Else as many reads of `bufsize` as go into the distance, up to an empty one, and one of the rest, also if the rest is 0; the result is the position after it, which is less than asked for if the data end. -/
def SeekIs' (pos : Int) (s : Stm F D N × U) (k : Int → Stm F D N × U → Prop) : Prop := Has h "pos" s.1.pos s fun p =>
  if pos < p then h (.named "StreamError" "seeking backwards is not allowed") s
  else Has h "bufsize" s.1.bufsize s fun n => if n = 0 then h (.zeroDivisionError "division by zero") s
    else Skip W h ((pos - p).fdiv n).toNat s fun s => ReadIs' W h (some ((pos - p).fmod n)) s fun _ s => Has h "pos" s.1.pos s fun p => k p s
theorem stSeek_iff (pos : Int) (s : Stm F D N × U) (k : Int → Stm F D N × U → Prop) : SeekIs' W h pos s k ↔ Tries (stSeek W pos s) k h := by
  obtain ⟨x, u⟩ := s
  unfold SeekIs' stSeek; pushS []
  cases hp : x.pos with
  | none => simp only [Has]
  | some p =>
    simp only [Has]
    by_cases hl : pos < p
    · rw [if_pos hl, if_neg (by omega)]
    · rw [if_neg hl, if_pos (by omega)]
      cases hn : x.bufsize with
      | none => simp only
      | some n =>
        dsimp only; refine ite_iff Iff.rfl ?_
        refine (skip_iff W h _ (x, u) fun _ s => ReadIs' W h (some ((pos - p).fmod n)) s fun _ s => Has h "pos" s.1.pos s fun p => k p s).trans (tries_congr (fun _ s => ?_) fun _ _ => Iff.rfl)
        exact (stRead_iff W h _ _ _).trans (tries_congr (fun _ s => Iff.rfl) fun _ _ => Iff.rfl)

/-! ### gzip headers -/

/-- `ord`: the one byte, else the TypeError with the number of them -/
def OrdIs (b : B) (s : Stm F D N × U) (k : Int → Prop) : Prop := match b with | [x] => k x | b => h (.typeError s!"ord() expected a character, but string of length {b.length} found") s
theorem ord_iff (b : B) (s : Stm F D N × U) (k : Int → Stm F D N × U → Prop) : OrdIs h b s (fun n => k n s) ↔ Val h (ordB b) s k := by
  unfold OrdIs ordB; rcases b with _ | ⟨a, _ | ⟨b, r⟩⟩ <;> simp only [Val]
/-- Bytes one by one up to a byte 0 or the end of the file -/
def NullIs (s : Stm F D N × U) (k : Stm F D N × U → Prop) : Prop := Loop h (fun (_ : Unit) s k => ReadRawIs W h 1 s fun b s => if b = [] ∨ b = [0] then k (.inr ()) s else k (.inl ()) s) W.fuel () s fun (_ : Unit) s => k s
theorem null_iff (s : Stm F D N × U) (k : Unit → Stm F D N × U → Prop) : NullIs W h s (k ()) ↔ Tries (skipNull W s) k h := by
  unfold NullIs skipNull; refine loop_iff (fun _ s k => ?_) _ _ _ _
  pushS [← readRaw_iff]
def If (c : Prop) [Decidable c] (m : Stm F D N × U → (Stm F D N × U → Prop) → Prop) (s : Stm F D N × U) (k : Stm F D N × U → Prop) : Prop := if c then m s k else k s
/-- A raw inflater, `zlib.decompressobj(-15)`. The first two bytes must be 1f 8b, else a ReadError; the third 8, else a CompressionError; the fourth has the flags, and is a TypeError if the file ends here; six bytes are skipped. Then what the flags say is there: 4, a length of two bytes, the lower first, and as many bytes; 8 and 16, bytes up
to a 0; 2, two bytes that are not checked. Except for the flags and the length, an end of the file here is not seen. -/
def InitReadIs (s : Stm F D N × U) (k : Unit → Stm F D N × U → Prop) : Prop := if s.1.zlib = true then Out h (W.make (cs "zlib.decompressobj") [some (-15)]) s fun d s =>
    ReadRawIs W h 2 ({ s.1 with cmp := some d }, s.2) fun b s => if b = [31, 139] then ReadRawIs W h 1 s fun b s => if b = [8] then ReadRawIs W h 1 s fun b s => OrdIs h b s fun flag => ReadRawIs W h 6 s fun _ s =>
      If (Zf.bit flag 2 = true) (fun s k => ReadRawIs W h 1 s fun b s => OrdIs h b s fun x => ReadRawIs W h 1 s fun b s => OrdIs h b s fun y => ReadRawIs W h (x + 256 * y) s fun _ s => k s) s fun s =>
      If (Zf.bit flag 3 = true) (NullIs W h) s fun s => If (Zf.bit flag 4 = true) (NullIs W h) s fun s => If (Zf.bit flag 1 = true) (fun s k => ReadRawIs W h 2 s fun _ s => k s) s fun s => k () s
      else h (.named "CompressionError" "unsupported compression method") s
    else h (.named "ReadError" "not a gzip file") s
  else h (noAttr "zlib") s
theorem if_iff {c : Prop} [Decidable c] {m : Stm F D N × U → (Stm F D N × U → Prop) → Prop} {b : SM U F D N Unit} {s : Stm F D N × U} {k : Unit → Stm F D N × U → Prop} (H : ∀ s (k : Unit → Stm F D N × U → Prop), m s (k ()) ↔ Tries (b s) k h) :
    If c m s (k ()) ↔ Tries (when_ c b s) k h := by
  unfold If when_; rw [tries_ite, tries_pure]; exact ite_iff (H _ _) Iff.rfl
theorem if_then {c : Prop} [Decidable c] {m : Stm F D N × U → (Stm F D N × U → Prop) → Prop} {b : SM U F D N Unit} {s : Stm F D N × U} {k k' : Stm F D N × U → Prop} (H : ∀ s (k : Unit → Stm F D N × U → Prop), m s (k ()) ↔ Tries (b s) k h) (hk : ∀ s, k s ↔ k' s) :
    If c m s k ↔ Tries (when_ c b s) (fun _ => k') h := (if_iff h (k := fun _ => k) H).trans (tries_congr (fun _ s => hk s) fun _ _ => Iff.rfl)
theorem readRaw_then {n : Int} {s : Stm F D N × U} {k k' : B → Stm F D N × U → Prop} (hk : ∀ b s, k b s ↔ k' b s) : ReadRawIs W h n s k ↔ Tries (readRaw W n s) k' h := (readRaw_iff W h n s k).trans (tries_congr hk fun _ _ => Iff.rfl)
theorem ord_then {b : B} {s : Stm F D N × U} {k : Int → Prop} {k' : Int → Stm F D N × U → Prop} (hk : ∀ n, k n ↔ k' n s) : OrdIs h b s k ↔ Tries (lift (ordB b) s) k' h := by
  rw [tries_lift, ← ord_iff]; unfold OrdIs; rcases b with _ | ⟨a, _ | ⟨b, r⟩⟩ <;> first | exact hk _ | rfl
theorem when_raise {c : Prop} [Decidable c] {e : PyExc} {s : Stm F D N × U} {k : Unit → Stm F D N × U → Prop} : Tries (when_ c (raise e) s) k h ↔ if c then h e s else k () s := by
  unfold when_; rw [tries_ite, tries_raise, tries_pure]
theorem initRead_iff (s : Stm F D N × U) (k : Unit → Stm F D N × U → Prop) : InitReadIs W h s k ↔ Tries (initReadGz W s) k h := by
  unfold InitReadIs initReadGz
  simp only [tries_bind, aZlib, tries_attr]
  by_cases hz : s.1.zlib = true
  · simp only [hz, if_true, Has, tries_low, tries_set, when_raise]
    refine tries_congr (fun d s => ?_) fun _ _ => Iff.rfl
    refine readRaw_then W h fun b s => ?_
    by_cases hb : b = [31, 139]
    · rw [if_pos hb, if_neg (by simpa using hb)]
      refine readRaw_then W h fun b s => ?_
      by_cases hb : b = [8]
      · rw [if_pos hb, if_neg (by simpa using hb)]
        refine readRaw_then W h fun b s => ord_then h fun flag => readRaw_then W h fun _ s => ?_
        refine if_then h (fun s k => ?_) fun s => if_then h (null_iff W h) fun s => if_then h (null_iff W h) fun s => ?_
        · simp only [tries_bind]
          exact readRaw_then W h fun b s => ord_then h fun x => readRaw_then W h fun b s => ord_then h fun y => readRaw_then W h fun _ s => by rw [tries_pure]
        · refine if_iff h (c := Zf.bit flag 1 = true) (m := fun s k => ReadRawIs W h 2 s fun _ s => k s) (k := k) fun s k => ?_
          simp only [tries_bind]
          exact readRaw_then W h fun _ s => by rw [tries_pure]
      · rw [if_neg hb, if_pos (by simpa using hb)]; rfl
    · rw [if_neg hb, if_pos (by simpa using hb)]; rfl
  · simp only [hz, if_false, Has]; rfl

/-- The time that is written: 0 if the number is before 0 or from 2^32 on, or a NaN; else the number without its fraction. The comparison with None is the TypeError. -/
def StampIs (t : Num) (s : Stm F D N × U) (k : Nat → Prop) : Prop := match t with
  | .none => h (.typeError "'<=' not supported between instances of 'int' and 'NoneType'") s
  | .int n => k (if 0 ≤ n ∧ n < 2 ^ 32 then n.toNat else 0)
  | .float x => k (if Binary64.F64.le (Binary64.F64.ofInt 0) x = true ∧ Binary64.F64.lt x (Binary64.F64.ofInt (2 ^ 32)) = true then x.truncInt.toNat else 0)
/-- A name without ".gz" at its end and without what is before its last `/` -/
def shortName (n : T) : T := baseName (if n.drop (n.length - 3) = [46, 103, 122] then n.take (n.length - 3) else n)
/-- A raw deflater, `zlib.compressobj(level, 8, -15, 8, 0)`. The clock is asked only if there is no time. The header is 1f 8b 08, the flag 08 for a name, the time in four bytes with the lowest first, 02 and ff. `name` becomes the short name, and is written with `?` for each character over 255, and a 0 behind it. -/
def InitWriteIs (a : Option Int × Num) (s : Stm F D N × U) (k : Unit → Stm F D N × U → Prop) : Prop := if s.1.zlib = true then Out h (W.make (cs "zlib.compressobj") [a.1, some 8, some (-15), some 8, some 0]) s fun d s =>
    let s := ({ s.1 with cmp := some d }, s.2)
    let on := fun t (s : Stm F D N × U) => StampIs h t s fun n => WriteRawIs W h (31 :: 139 :: 8 :: 8 :: Wv.le 4 n ++ [2, 255]) s fun _ s => Has h "name" s.1.name s fun n =>
      WriteRawIs W h ((shortName n).map (fun c => if c < 256 then c else 63) ++ [0]) ({ s.1 with name := some (shortName n) }, s.2) k
    if a.2 = .none then Out h W.time s on else on a.2 s
  else h (noAttr "zlib") s
theorem le4 (n : Int) (h1 : 0 ≤ n) (h2 : n < 2 ^ 32) : Zf.pack [(.l, n)] = .ok (Wv.le 4 n.toNat) := by
  unfold Zf.pack; rw [if_pos ⟨h1, by simpa [Zf.F.size] using h2⟩]; simp [Zf.pack, Zf.F.size, bind, Except.bind, pure, Except.pure]
theorem float32 {x : Binary64.F64} (h1 : Binary64.F64.le (Binary64.F64.ofInt 0) x = true) (h2 : Binary64.F64.lt x (Binary64.F64.ofInt (2 ^ 32)) = true) :
    x.isNaN = false ∧ x.isInf = false ∧ 0 ≤ x.truncInt ∧ x.truncInt < 2 ^ 32 := by
  have a0 : Binary64.HasVal (Binary64.F64.ofInt 0) ((0 : Int) : Rat) := Binary64.ofInt_hasVal (by decide)
  have a1 : Binary64.HasVal (Binary64.F64.ofInt (2 ^ 32)) ((2 ^ 32 : Int) : Rat) := Binary64.ofInt_hasVal (by decide)
  have fin : ∀ y : Binary64.F64, y.isFinite = true → y.isNaN = false ∧ y.isInf = false := by
    intro y hy; unfold Binary64.F64.isFinite at hy; unfold Binary64.F64.isNaN Binary64.F64.isInf
    simp only [bne_iff_ne, ne_eq] at hy; simp [hy]
  have f0 := fin _ a0.1; have f1 := fin _ a1.1
  have hn : x.isNaN = false := by
    unfold Binary64.F64.lt at h2; cases hx : x.isNaN with
    | false => rfl
    | true => rw [hx] at h2; simp at h2
  have hi : x.isInf = false := by
    cases hx : x.isInf with
    | false => rfl
    | true =>
      have s1 : x.sign = true := by unfold Binary64.F64.lt at h2; simp [hn, hx] at h2; exact h2.2.1
      unfold Binary64.F64.le Binary64.F64.lt Binary64.F64.eq at h1; simp [hn, hx, f0.1, f0.2, s1] at h1
  have hf : x.isFinite = true := by
    unfold Binary64.F64.isNaN at hn; unfold Binary64.F64.isInf at hi; unfold Binary64.F64.isFinite
    cases hb : x.bexp == 2047 with
    | false => simpa using hb
    | true => rw [hb] at hn hi; simp at hn hi; exact absurd hn hi
  have hv := Binary64.hasVal_self hf
  have q2 : x.toRat < ((2 ^ 32 : Int) : Rat) := by rw [Binary64.lt_hasVal hv a1] at h2; exact of_decide_eq_true h2
  have q1 : (0 : Rat) ≤ x.toRat := by
    unfold Binary64.F64.le at h1; rw [Binary64.lt_hasVal a0 hv] at h1
    unfold Binary64.F64.eq at h1; simp only [f0.1, f0.2, hn, hi, a0.2] at h1; simp at h1
    rcases h1 with h | h
    · exact Rat.le_of_lt h
    · rw [← h]; exact Rat.le_refl
  refine ⟨hn, hi, ?_, ?_⟩ <;> rw [Binary64.truncInt_of_nonneg hv q1]
  · exact Rat.le_floor_iff.2 (by simpa using q1)
  · exact Rat.floor_lt_iff.2 q2
/-- What `struct` makes of the time: the four bytes, or the TypeError -/
theorem stamp_iff (t : Num) (s : Stm F D N × U) (k : B → Stm F D N × U → Prop) : StampIs h t s (fun n => k (Wv.le 4 n) s) ↔
    Tries (lift (in32 t) s) (fun ok s => Tries (lift (do Zf.pack [(.l, ← (if ok = true then t else .int 0).toInt)]) s) k h) h := by
  have z : Zf.pack [(.l, 0)] = .ok (Wv.le 4 0) := le4 0 (by decide) (by decide)
  rw [tries_lift]; cases t with
  | none => rfl
  | int n =>
    simp only [in32, Val, StampIs, tries_lift]
    by_cases hn : 0 ≤ n ∧ n < 2 ^ 32
    · simp only [hn, and_self, decide_true, if_true, Num.toInt, bind, Except.bind, le4 n hn.1 hn.2]
    · simp only [hn, decide_false, if_false, Num.toInt, bind, Except.bind, z, Bool.false_eq_true]
  | float x =>
    simp only [in32, Val, StampIs, tries_lift, Bool.and_eq_true]
    by_cases hx : Binary64.F64.le (Binary64.F64.ofInt 0) x = true ∧ Binary64.F64.lt x (Binary64.F64.ofInt (2 ^ 32)) = true
    · obtain ⟨a, b, c, d⟩ := float32 hx.1 hx.2
      simp only [hx, and_self, if_true, Num.toInt, a, b, Bool.false_eq_true, if_false, bind, Except.bind, le4 _ c d]
    · simp only [hx, if_false, Num.toInt, bind, Except.bind, z]
theorem initWrite_iff (a : Option Int × Num) (s : Stm F D N × U) (k : Unit → Stm F D N × U → Prop) : InitWriteIs W h a s k ↔ Tries (initWriteGz W a.1 a.2 s) k h := by
  unfold InitWriteIs initWriteGz
  simp only [tries_bind, aZlib, tries_attr]
  by_cases hz : s.1.zlib = true
  · simp only [hz, if_true, Has, tries_low, tries_set]
    refine tries_congr (fun d u => ?_) fun _ _ => Iff.rfl
    have go : ∀ (t : Num) (s : Stm F D N × U), StampIs h t s (fun n => WriteRawIs W h (31 :: 139 :: 8 :: 8 :: Wv.le 4 n ++ [2, 255]) s fun _ s => Has h "name" s.1.name s fun n =>
        WriteRawIs W h ((shortName n).map (fun c => if c < 256 then c else 63) ++ [0]) ({ s.1 with name := some (shortName n) }, s.2) k) ↔ Tries ((do
          let ok ← lift (in32 t)
          let mtime := if ok = true then t else .int 0
          let stamp ← lift (do Zf.pack [(.l, ← mtime.toInt)])
          writeRaw W ([31, 139, 8, 8] ++ stamp ++ [2, 255])
          let n ← aName
          when_ (n.drop (n.length - 3) = cs ".gz") (do
            let n ← aName
            set_ fun x => { x with name := some (n.take (n.length - 3)) })
          let n ← aName
          set_ fun x => { x with name := some (baseName n) }
          let n ← aName
          writeRaw W (n.map (fun c => if c < 256 then c else 63) ++ [0]) : SM U F D N Unit) s) k h := by
      intro t s
      simp only [tries_bind]
      refine (stamp_iff h t s fun b s => WriteRawIs W h (31 :: 139 :: 8 :: 8 :: b ++ [2, 255]) s fun _ s => Has h "name" s.1.name s fun n =>
        WriteRawIs W h ((shortName n).map (fun c => if c < 256 then c else 63) ++ [0]) ({ s.1 with name := some (shortName n) }, s.2) k).trans ?_
      refine tries_congr (fun _ s => tries_congr (fun b s => ?_) fun _ _ => Iff.rfl) fun _ _ => Iff.rfl
      refine (writeRaw_iff W h _ _ _).trans (tries_congr (fun _ s => ?_) fun _ _ => Iff.rfl)
      obtain ⟨x, u⟩ := s
      have e : cs ".gz" = [46, 103, 122] := by decide
      simp only [aName, tries_attr, when_, tries_ite, tries_bind, tries_set, tries_pure, e]
      cases hn : x.name with
      | none => simp only [Has]
      | some n =>
        simp only [Has]
        by_cases hg : n.drop (n.length - 3) = [46, 103, 122]
        · simp only [shortName, hg, if_true]; exact writeRaw_iff W h _ _ _
        · simp only [shortName, hg, if_false, hn]; exact writeRaw_iff W h _ _ _
    by_cases ht : a.2 = .none
    · simp only [ht, if_true, tries_low]
      exact tries_congr (fun t u => (go t _).trans (by simp only [tries_bind, tries_set])) fun _ _ => Iff.rfl
    · simp only [ht, if_false, tries_pure]; exact (go _ _).trans (by simp only [tries_bind, tries_set])
  · simp only [hz, if_false, Has]; rfl

/-! ### Making and closing -/

/-- An import; its ImportError becomes the CompressionError, another exception goes on. -/
def ImportIs (m : T) (msg : String) (s : Stm F D N × U) (k : Stm F D N × U → Prop) : Prop := Out (fun e s => if W.isA (cs "ImportError") e = true then h (.named "CompressionError" msg) s else h e s) (W.imp m) s fun _ s => k s
/-- To read, an object that decompresses, made without arguments, and the class of its errors; else one that compresses. -/
def CodecIs (mode dec exc enc : T) (args : List (Option Int)) (s : Stm F D N × U) (k : Unit → Stm F D N × U → Prop) : Prop :=
  if mode = cs "r" then Out h (W.make dec []) s fun d s => k () ({ s.1 with cmp := some d, exc := some exc }, s.2) else Out h (W.make enc args) s fun d s => k () ({ s.1 with cmp := some d }, s.2)
/-- By the type: for gzip the checksum of no bytes and the header, for the others the object of their module; "tar" needs nothing and another name is the CompressionError with its `repr`. -/
def TryIs (a : StArgs F N) (ct : T) (s : Stm F D N × U) (k : Unit → Stm F D N × U → Prop) : Prop :=
  if ct = cs "gz" then ImportIs W h (cs "zlib") "zlib module is not available" s fun s =>
    let s := ({ s.1 with zlib := true, crc := some (W.crc32 [] 0) }, s.2)
    if a.mode = cs "r" then InitReadIs W h ({ s.1 with exc := some (cs "zlib.error") }, s.2) k else InitWriteIs W h (a.level, a.mtime) s k
  else if ct = cs "bz2" then ImportIs W h (cs "bz2") "bz2 module is not available" s fun s => CodecIs W h a.mode (cs "bz2.BZ2Decompressor") (cs "OSError") (cs "bz2.BZ2Compressor") [a.level] s k
  else if ct = cs "xz" then ImportIs W h (cs "lzma") "lzma module is not available" s fun s => CodecIs W h a.mode (cs "lzma.LZMADecompressor") (cs "lzma.LZMAError") (cs "lzma.LZMACompressor") [a.preset] s k
  else if ct = cs "zst" then ImportIs W h (cs "compression.zstd") "compression.zstd module is not available" s fun s => CodecIs W h a.mode (cs "zstd.ZstdDecompressor") (cs "zstd.ZstdError") (cs "zstd.ZstdCompressor") [] s k
  else if ct = cs "tar" then k () s else h (.named "CompressionError" (Zf.str (cs "unknown compression type " ++ UnicodeObj.unicodeRepr ct))) s
/-- Any exception: a file that the object has opened is closed, `closed` is set, and the exception goes on; if the `close` raises, that is the exception and `closed` stays False. -/
def Undo : Exn U F D N := fun e s => Has h "_extfileobj" s.1.ext s fun ext => if ext = true then h e ({ s.1 with closed := some true }, s.2) else FCloseIs W h s fun _ s => h e ({ s.1 with closed := some true }, s.2)
/-- The attributes, with the name that `nm` gives, and the `try` -/
def startAs (a : StArgs F N) (src : Src F) (ct nm : T) (x : Stm F D N) : Stm F D N := { x with name := some nm, mode := some a.mode, comptype := some ct, fileobj := some src, bufsize := some a.bufsize, buf := some [], pos := some 0, closed := some false }
def NamedIs (a : StArgs F N) (src : Src F) (ct : T) (s : Stm F D N × U) (k : Unit → Stm F D N × U → Prop) : Prop := match a.name with
  | some n => Out h (W.fspath n) s fun nm s => TryIs W (Undo W h) a ct (startAs a src ct nm s.1, s.2) k
  | none => TryIs W (Undo W h) a ct (startAs a src ct [] s.1, s.2) k
/-- Without a file one is opened with the name and the mode, and the object is to close it. "*" reads the first 512 bytes through a proxy, which say the type. The name is `os.fspath` of it, or "" for None. All attributes are set, and only then the `try` begins: an exception before it leaves `closed` unset. -/
def InitIs (a : StArgs F N) (s : Stm F D N × U) (k : Unit → Stm F D N × U → Prop) : Prop :=
  let typed := fun (f : F) (s : Stm F D N × U) => if a.comptype = cs "*" then Out h (W.read f 512) s fun b s => NamedIs W h a (.proxy ⟨f, b, none⟩) (compType b) s k else NamedIs W h a (.file f) a.comptype s k
  match a.fileobj with
  | some f => typed f ({ s.1 with ext := some true }, s.2)
  | none => Out h (W.openF a.name a.mode) ({ s.1 with ext := some true }, s.2) fun f s => typed f ({ s.1 with ext := some false }, s.2)
/-- To write with a type, what the compressor has left comes behind the bytes that wait. -/
def RestIs (s : Stm F D N × U) (k : Stm F D N × U → Prop) : Prop := Has h "mode" s.1.mode s fun m => if m = cs "w" then Has h "comptype" s.1.comptype s fun t =>
    if t = cs "tar" then k s else Has h "buf" s.1.buf s fun b => Has h "cmp" s.1.cmp s fun c => Out h (W.flush c) s fun t s => k ({ s.1 with buf := some (b ++ t) }, s.2)
  else k s
/-- To write, the bytes that wait are one `write` if there are any, and for gzip the checksum and the position modulo 2^32 follow in four bytes each. -/
def LastIs (s : Stm F D N × U) (k : Stm F D N × U → Prop) : Prop := Has h "mode" s.1.mode s fun m => if m = cs "w" then Has h "buf" s.1.buf s fun b => if b = [] then k s else
    FWriteIs W h b s fun _ s =>
      let s := ({ s.1 with buf := some [] }, s.2)
      Has h "comptype" s.1.comptype s fun t => if t = cs "gz" then Has h "crc" s.1.crc s fun c => Val h (Zf.pack [(.l, c)]) s fun b s => FWriteIs W h b s fun _ s =>
        Has h "pos" s.1.pos s fun p => Val h (Zf.pack [(.l, Zf.andI p 0xffffffff)]) s fun b s => FWriteIs W h b s fun _ s => k s
      else k s
  else k s
/-- Closed already: nothing. Else `closed` is set first, then what is left is written. At the end, also after an exception, a file that the object has opened is closed; an exception of that `close` takes the place of the other. -/
def CloseIs (s : Stm F D N × U) (k : Unit → Stm F D N × U → Prop) : Prop := Has h "closed" s.1.closed s fun c => if c = true then k () s else
  let fin := fun (g : Stm F D N × U → Prop) (s : Stm F D N × U) => Has h "_extfileobj" s.1.ext s fun e => if e = true then g s else FCloseIs W h s fun _ s => g s
  let h' : Exn U F D N := fun e => fin (h e)
  RestIs W h' ({ s.1 with closed := some true }, s.2) fun s => LastIs W h' s (fin (k ()))
/-- Only an object with `closed` False is closed: neither one whose `__init__` failed before it set `closed`, nor one that is closed. -/
def DelIs (s : Stm F D N × U) (k : Unit → Stm F D N × U → Prop) : Prop := if s.1.closed = some false then CloseIs W h s k else k () s
theorem import_iff (m : T) (msg : String) (s : Stm F D N × U) (k : Unit → Stm F D N × U → Prop) : ImportIs W h m msg s (k ()) ↔ Tries (import_ W m msg s) k h := by
  unfold ImportIs import_; rw [tries_try, tries_low]; refine tries_congr (fun _ _ => Iff.rfl) fun e s => ?_
  by_cases hi : W.isA (cs "ImportError") e = true
  · simp only [hi, if_true]; rw [tries_raise]; rfl
  · simp only [hi, if_false]; rfl
theorem codec_iff (mode dec exc enc : T) (args : List (Option Int)) (s : Stm F D N × U) (k : Unit → Stm F D N × U → Prop) : CodecIs W h mode dec exc enc args s k ↔ Tries (codec W mode dec exc enc args s) k h := by
  unfold CodecIs codec; pushS []
theorem import_then {m : T} {msg : String} {s : Stm F D N × U} {k : Stm F D N × U → Prop} {k' : Unit → Stm F D N × U → Prop} (H : ∀ s, k s ↔ k' () s) : ImportIs W h m msg s k ↔ Tries (import_ W m msg s) k' h := by
  rw [← import_iff W h m msg s k']; have : k = k' () := by funext s; exact propext (H s)
  rw [this]
theorem try_iff (a : StArgs F N) (ct : T) (s : Stm F D N × U) (k : Unit → Stm F D N × U → Prop) : TryIs W h a ct s k ↔ Tries (initTry W a ct s) k h := by
  unfold TryIs initTry; simp only [tries_ite, tries_bind, tries_set]
  refine ite_iff ?_ (ite_iff ?_ (ite_iff ?_ (ite_iff ?_ ?_)))
  · exact import_then W h fun s => ite_iff (initRead_iff W h _ _) (initWrite_iff W h (a.level, a.mtime) _ _)
  · exact import_then W h fun s => codec_iff W h _ _ _ _ _ _ _
  · exact import_then W h fun s => codec_iff W h _ _ _ _ _ _ _
  · exact import_then W h fun s => codec_iff W h _ _ _ _ _ _ _
  · rw [tries_raise, tries_pure]; by_cases ht : ct = cs "tar"
    · rw [if_pos ht, if_neg (by simpa using ht)]
    · rw [if_neg ht, if_pos (by simpa using ht)]; rfl
theorem undo_iff (m : SM U F D N Unit) (s : Stm F D N × U) (k : Unit → Stm F D N × U → Prop) : Tries (orClose W m s) k h ↔ Tries (m s) k (Undo W h) := by
  unfold orClose; rw [tries_try]; refine tries_congr (fun _ _ => Iff.rfl) fun e s => ?_
  dsimp only; unfold Undo; pushS []; refine has_congr fun x => ?_
  cases x with
  | true => simp only [Bool.true_eq_false, if_false, if_true]
  | false => simp only [Bool.false_eq_true, if_false, if_true]; rw [fclose_iff]
theorem stInit_iff (a : StArgs F N) (s : Stm F D N × U) (k : Unit → Stm F D N × U → Prop) : InitIs W h a s k ↔ Tries (stInit W a s) k h := by
  have last : ∀ (src : Src F) (ct : T) (s : Stm F D N × U), NamedIs W h a src ct s k ↔
      Tries (((match a.name with | some n => low (W.fspath n) | none => pure []) : SM U F D N T) s) (fun nm s => Tries (orClose W (initTry W a ct) (startAs a src ct nm s.1, s.2)) k h) h := by
    intro src ct s; unfold NamedIs
    cases a.name with
    | none => dsimp only; rw [tries_pure, undo_iff, try_iff]
    | some n => dsimp only; rw [tries_low]; exact tries_congr (fun nm u => by dsimp only; rw [undo_iff, try_iff]) fun _ _ => Iff.rfl
  have typed : ∀ (f : F) (s : Stm F D N × U), (if a.comptype = cs "*" then Out h (W.read f 512) s fun b s => NamedIs W h a (.proxy ⟨f, b, none⟩) (compType b) s k else NamedIs W h a (.file f) a.comptype s k) ↔
      Tries (((if a.comptype = cs "*" then (do
        let p ← low (pxInit W.toFW f)
        pure (Src.proxy p, compType p.buf)) else pure (Src.file f, a.comptype)) : SM U F D N (Src F × T)) s)
        (fun p s => Tries (((match a.name with | some n => low (W.fspath n) | none => pure []) : SM U F D N T) s) (fun nm s => Tries (orClose W (initTry W a p.2) (startAs a p.1 p.2 nm s.1, s.2)) k h) h) h := fun f s => by
    rw [tries_ite, tries_pure]
    refine ite_iff ?_ (last (.file f) a.comptype s)
    unfold pxInit; pushS []
    exact tries_congr (fun b u => last (.proxy ⟨f, b, none⟩) (compType b) (s.1, u)) fun _ _ => Iff.rfl
  unfold InitIs stInit
  simp only [tries_bind, tries_set]
  cases a.fileobj with
  | some f => dsimp only; rw [tries_pure]; exact typed f _
  | none => dsimp only; simp only [tries_bind, tries_low, tries_set, tries_pure]; exact tries_congr (fun f u => typed f _) fun _ _ => Iff.rfl
theorem fin_iff (g : Stm F D N × U → Prop) (s : Stm F D N × U) : (Has h "_extfileobj" s.1.ext s fun e => if e = true then g s else FCloseIs W h s fun _ s => g s) ↔ Tries ((do if (← aExt) = false then fclose W : SM U F D N Unit) s) (fun _ s => g s) h := by
  pushS []; refine has_congr fun x => ?_
  cases x with
  | true => simp only [Bool.true_eq_false, if_false, if_true]
  | false => simp only [Bool.false_eq_true, if_false, if_true]; rw [fclose_iff]
theorem rest_iff (s : Stm F D N × U) (k : Unit → Stm F D N × U → Prop) : RestIs W h s (k ()) ↔ Tries (takeRest W s) k h := by
  unfold RestIs takeRest; pushS []; refine has_congr fun m => ite_iff (has_congr fun t => ?_) Iff.rfl
  by_cases ht : t = cs "tar"
  · rw [if_pos ht, if_neg (by simpa using ht)]
  · rw [if_neg ht, if_pos (by simpa using ht)]
theorem last_iff (s : Stm F D N × U) (k : Unit → Stm F D N × U → Prop) : LastIs W h s (k ()) ↔ Tries (writeRest W s) k h := by
  obtain ⟨x, u⟩ := s
  unfold LastIs writeRest; pushS []; refine has_congr fun m => ite_iff ?_ Iff.rfl
  cases hb : x.buf with
  | none => simp only [Has]
  | some b =>
    simp only [Has]
    by_cases h0 : b = []
    · rw [if_pos h0, if_neg (by simpa using h0)]
    · rw [if_neg h0, if_pos (by simpa using h0), fwrite_iff]; refine tries_congr (fun _ s => has_congr fun t => ite_iff (has_congr fun c => val_congr (fun b s => ?_) fun _ _ => Iff.rfl) Iff.rfl) fun _ _ => Iff.rfl
      rw [fwrite_iff]; refine tries_congr (fun _ s => has_congr fun p => val_congr (fun b s => ?_) fun _ _ => Iff.rfl) fun _ _ => Iff.rfl
      rw [fwrite_iff]
theorem unit_then {h : Exn U F D N} {P : (Stm F D N × U → Prop) → Prop} {r : Except PyExc Unit × (Stm F D N × U)} (H : ∀ k : Unit → Stm F D N × U → Prop, P (k ()) ↔ Tries r k h) {k : Stm F D N × U → Prop} {k' : Unit → Stm F D N × U → Prop} (hk : ∀ s, k s ↔ k' () s) : P k ↔ Tries r k' h := by
  rw [← H k']; have : k = k' () := by funext s; exact propext (hk s)
  rw [this]
theorem stClose_iff (s : Stm F D N × U) (k : Unit → Stm F D N × U → Prop) : CloseIs W h s k ↔ Tries (stClose W s) k h := by
  unfold CloseIs stClose; rw [tries_bind, tries_attr]; refine has_congr fun c => ?_
  rw [tries_ite, tries_pure]; refine ite_iff Iff.rfl ?_
  rw [tries_bind, tries_set, tries_finally, tries_bind]
  simp only [← fin_iff]
  exact unit_then (rest_iff W _ _) fun s => unit_then (last_iff W _ _) fun s => Iff.rfl
theorem stDel_iff (s : Stm F D N × U) (k : Unit → Stm F D N × U → Prop) : DelIs W h s k ↔ Tries (stDel W s) k h := by
  unfold DelIs stDel; rw [tries_bind, tries_self]
  rcases hc : s.1.closed with _ | _ | _
  · simp only [reduceCtorEq, if_false]; rw [tries_pure]
  · simp only [if_true]; exact stClose_iff W h s k
  · simp only [Option.some.injEq, Bool.true_eq_false, if_false]; rw [tries_pure]
/-- All statements together: `Only` says of each that no other outcome is possible. -/
def StreamSpec (W : StW U F D N) (init : StArgs F N → SM U F D N Unit) (initR : SM U F D N Unit) (initW : Option Int → Num → SM U F D N Unit) (write writeRaw : B → SM U F D N Unit) (close del : SM U F D N Unit) (tell : SM U F D N Int) (seek : Int → SM U F D N Int)
    (read : Option Int → SM U F D N B) (readIn readRaw : Int → SM U F D N B) : Prop :=
  Only (fun a s R => InitIs W (Err R) a s (Ret R)) init ∧ Only (fun (_ : Unit) s R => InitReadIs W (Err R) s (Ret R)) (fun _ => initR) ∧ Only (fun a s R => InitWriteIs W (Err R) a s (Ret R)) (fun a => initW a.1 a.2) ∧
  Only (fun a s R => WriteIs W (Err R) a s (Ret R)) write ∧ Only (fun a s R => WriteRawIs W (Err R) a s (Ret R)) writeRaw ∧ Only (fun (_ : Unit) s R => CloseIs W (Err R) s (Ret R)) (fun _ => close) ∧ Only (fun (_ : Unit) s R => DelIs W (Err R) s (Ret R)) (fun _ => del) ∧
  Only (fun (_ : Unit) s R => Has (Err R) "pos" s.1.pos s fun p => Ret R p s) (fun _ => tell) ∧ Only (fun a s R => SeekIs' W (Err R) a s (Ret R)) seek ∧ Only (fun a s R => ReadIs' W (Err R) a s (Ret R)) read ∧
  Only (fun a s R => ReadInIs W (Err R) a s (Ret R)) readIn ∧ Only (fun a s R => ReadRawIs W (Err R) a s (Ret R)) readRaw
theorem stream_spec (W : StW U F D N) : StreamSpec W (stInit W) (initReadGz W) (initWriteGz W) (stWrite W) (writeRaw W) (stClose W) (stDel W) stTell (stSeek W) (stRead W) (readIn W) (readRaw W) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro a s R <;> rw [run_iff]
  · exact stInit_iff W _ _ _ _
  · exact initRead_iff W _ _ _
  · exact initWrite_iff W _ _ _ _
  · exact stWrite_iff W _ _ _ _
  · exact writeRaw_iff W _ _ _ _
  · exact stClose_iff W _ _ _
  · exact stDel_iff W _ _ _
  · unfold stTell; pushS []
  · exact stSeek_iff W _ _ _ _
  · exact stRead_iff W _ _ _ _
  · exact readIn_iff W _ _ _ _
  · exact readRaw_iff W _ _ _ _
end
end PyLean.TextLibs.Ta
