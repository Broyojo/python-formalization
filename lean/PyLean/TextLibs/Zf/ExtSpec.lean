import PyLean.TextLibs.Zf.Ext
import PyLean.TextLibs.Zf.RecSpec
import PyLean.TextLibs.Zf.CompSpec

/-! What `_SharedFile`, `_Tellable` and `ZipExtFile` do, step by step. `Sub m c u R k`: the next step outside is `m`; an exception of it is the outcome, with the object `c` as it is, else `k` holds of its value. -/

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace PyLean.TextLibs.Zf

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Tb
open PyLean.TextLibs.Wv (B le unle low self_ set_ num Sub)

section
variable {U C O α : Type}

/-! ### `_SharedFile` -/

/-- Each argument is the attribute of its name, `seekable` is what the file given has under that name, and nothing of the old object stays. If the file has none, the exception goes on, with the five others set. -/
def ShInitSpec (look : Nat → M U Nat) (f : Nat → Int → Nat → Nat → Nat → M (Shared × U) Unit) : Prop := ∀ file pos close lock writing s u,
  (∀ m v, look file u = (.ok m, v) → f file pos close lock writing (s, u) = (.ok (), ⟨some file, pos, close, lock, writing, some m⟩, v)) ∧
  ∀ e v, look file u = (.error e, v) → f file pos close lock writing (s, u) = (.error e, ⟨some file, pos, close, lock, writing, s.seekable⟩, v)
theorem shInit_proven (look : Nat → M U Nat) : ShInitSpec look (shInit look) := fun file pos c l w s u => by
  refine ⟨fun m v h => ?_, fun e v h => ?_⟩ <;> simp only [shInit, bind_run, set_, low, h]
def ShTellSpec (f : M (Shared × U) Int) : Prop := ∀ s, f s = (.ok s.1.pos, s)
theorem shTell_proven : ShTellSpec (U := U) shTell := fun _ => rfl
/-- The body of a `with` block of the lock: whatever its outcome is, the lock is given back after it, and an exception of that takes its place. -/
def Lock (W : ShW U) (body : C → U → Res (C × U) α → Prop) : C × U → Res (C × U) α → Prop := fun s R =>
  Sub W.enter s.1 s.2 R fun _ u => ∃ R1, body s.1 u R1 ∧ Sub W.exit R1.2.1 R1.2.2 R fun _ u => R = (R1.1, R1.2.1, u)
theorem lock_only (W : ShW U) (m : M (C × U) α) (body : C → U → Res (C × U) α → Prop) (h : ∀ c u R, body c u R ↔ R = m (c, u)) (s : C × U) (R : Res (C × U) α) : Lock W body s R ↔ R = locked W m s := by
  rw [then_run]
  simp only [locked, Lock]
  ways []
  refine Wv.sub_congr fun _ u => ?_
  rw [then_finally, Wv.low_iff']
  constructor
  · rintro ⟨R1, h1, h2⟩; rw [h] at h1; subst h1
    refine (Wv.sub_congr fun _ u => ?_).1 h2
    exact (then_last _ _).symm
  · intro h2
    exact ⟨_, (h _ _ _).2 rfl, (Wv.sub_congr fun _ u => (then_last _ _).symm).2 h2⟩
/-- With a member that is being written the answer is a ValueError and nothing is touched. Else the file is moved, from its own place for whence 1, and the place is the one the file says. -/
def ShSeekSteps (W : ShW U) : Int × Int → Shared × U → Res (Shared × U) Int → Prop := fun a => Lock W fun s u R =>
  Sub W.writing s u R fun b u => if b = true then Err R busySeek (s, u) else if s.open_ = false then Err R (noAttr "seek") (s, u) else
    Sub (if a.2 = 1 then W.seek (s.pos + a.1) none else W.seek a.1 (some a.2)) s u R fun _ u => Sub W.tell s u R fun p u => Ret R p ({ s with pos := p }, u)
theorem onFile_iff (n : String) (m : M U α) (s : Shared × U) (R : Res (Shared × U) β) (k : α → Shared × U → Prop) : Then (onFile n m s) R k ↔ if s.1.open_ = true then Sub m s.1 s.2 R fun a u => k a (s.1, u) else R = (.error (noAttr n), s) := by
  unfold onFile; ways []; rfl
theorem shSeek_only (W : ShW U) : Only (ShSeekSteps W) fun a => shSeek W a.1 a.2 := by
  intro a s R
  refine lock_only W _ _ (fun c u R => ?_) s R
  rw [then_run]
  ways [onFile_iff, shKeep]
  refine Wv.sub_congr fun b u => ?_
  cases b <;> cases h : c.open_ <;> cases Decidable.em (a.2 = 1) <;> rename_i h1 <;> simp [h, h1, Err, Ret]
/-- The file is put to the place of this reader, read, and asked for its place. -/
def ShReadSteps (W : ShW U) : Int → Shared × U → Res (Shared × U) B → Prop := fun n => Lock W fun s u R =>
  Sub W.writing s u R fun b u => if b = true then Err R busyRead (s, u) else if s.open_ = false then Err R (noAttr "seek") (s, u) else
    Sub (W.seek s.pos none) s u R fun _ u => Sub (W.read n) s u R fun d u => Sub W.tell s u R fun p u => Ret R d ({ s with pos := p }, u)
theorem shRead_only (W : ShW U) : Only (ShReadSteps W) (shRead W) := by
  intro a s R
  refine lock_only W _ _ (fun c u R => ?_) s R
  rw [then_run]
  ways [onFile_iff, shKeep]
  refine Wv.sub_congr fun b u => ?_
  cases b <;> cases h : c.open_ <;> simp [h, Err, Ret]
/-- Once: the file is given up, and then the callback is called. -/
def ShCloseSpec (W : ShW U) (f : M (Shared × U) Unit) : Prop := ∀ s u, (s.open_ = false → f (s, u) = (.ok (), s, u)) ∧ (s.open_ = true → f (s, u) = ((W.onClose u).1, { s with file := none }, (W.onClose u).2))
theorem shClose_proven (W : ShW U) : ShCloseSpec W (shClose W) := by
  refine fun s u => ⟨fun h => ?_, fun h => ?_⟩ <;> simp only [shClose, bind_run, self_, h, set_, low, if_true, if_false, Bool.false_eq_true] <;> rfl

/-! ### `_Tellable` -/

/-- A new object has the file that is given, and the place 0. `write` passes the data on to that file, adds what the file answers, and answers that; if the file raises, the place stays. `tell` is the place; `flush` and `close` are those of the file. -/
def TellableSpec (init : Nat → M (Tl × U) Unit) (write : (Nat → B → M U Int) → B → M (Tl × U) Int) (tell : M (Tl × U) Int) (flush close : (Nat → M U Unit) → M (Tl × U) Unit) : Prop :=
  (∀ f o u, init f (o, u) = (.ok (), ⟨f, 0⟩, u)) ∧ (∀ w d f o u, (∀ n v, w f d u = (.ok n, v) → write w d (⟨f, o⟩, u) = (.ok n, ⟨f, o + n⟩, v)) ∧ ∀ e v, w f d u = (.error e, v) → write w d (⟨f, o⟩, u) = (.error e, ⟨f, o⟩, v)) ∧
  (∀ s, tell s = (.ok s.1.offset, s)) ∧ (∀ m f o u, flush m (⟨f, o⟩, u) = ((m f u).1, ⟨f, o⟩, (m f u).2)) ∧ ∀ m f o u, close m (⟨f, o⟩, u) = ((m f u).1, ⟨f, o⟩, (m f u).2)
theorem tellable_proven : TellableSpec (U := U) tlInit tlWrite tlTell tlFlush tlClose := by
  refine ⟨fun _ _ _ => rfl, fun w d f o u => ⟨fun n v h => ?_, fun e v h => ?_⟩, fun _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩ <;> simp only [tlWrite, bind_run, self_, low, h, set_] <;> rfl

/-! ### `ZipExtFile`: one read -/

variable (W : ExtW U O)
abbrev XR (U O α : Type) := Res (Ext O × U) α
def Read2Steps : Int → Ext O × U → XR U O B → Prop := fun n s R =>
  let z := s.1
  if z.cleft ≤ 0 then Ret R [] s else Sub (W.read (min (if n < 4096 then 4096 else n) z.cleft)) z s.2 R fun d u =>
    let z := { z with cleft := z.cleft - d.length }
    if d = [] then Err R (.named "EOFError" "") (z, u) else match z.decr with
      | none => Ret R d (z, u)
      | some (t, k) => Ret R (decrypt t k d).1 ({ z with decr := some (t, (decrypt t k d).2) }, u)
theorem read2_only : Only (Read2Steps W) (read2 W) := by
  intro n s R
  rw [then_run]
  simp only [read2, Read2Steps, decryptIn, show max n 4096 = if n < 4096 then 4096 else n by split <;> omega]
  ways []
  refine ite_iff Iff.rfl (Wv.sub_congr fun d u => ite_iff Iff.rfl ?_)
  rcases s.1.decr with _ | ⟨t, k⟩ <;> dsimp only <;> ways []
theorem onDec_iff {β : Type} (n : String) (f : O → M U α) (s : Ext O × U) (R : XR U O β) (k : α → Ext O × U → Prop) : Then (onDec n f s) R k ↔ match s.1.dec with
    | none => R = (.error (noAttr n), s)
    | some o => Sub (f o) s.1 s.2 R fun a u => k a (s.1, u) := by
  unfold onDec; ways []; cases s.1.dec <;> dsimp only <;> ways []
/-- Deflate: first what the decompressor has not used yet, and only for what is missing then the file. Stored: the file. The others: the file only if the decompressor wants input. -/
def FeedSteps : Int → Ext O × U → XR U O B → Prop := fun n s R =>
  let z := s.1
  if z.ctype = 8 then match z.dec with
    | none => Err R (noAttr "unconsumed_tail") s
    | some o => Sub (W.tail o) z s.2 R fun t u => if n > t.length then Then (read2 W (n - t.length) (z, u)) R fun d s => Ret R (t ++ d) s else Ret R t (z, u)
  else if z.ctype = 0 ∨ z.dec.isNone = true then R = read2 W n s
  else ∀ o, z.dec = some o → Sub (W.needs o) z s.2 R fun b u => if b = true then R = read2 W n (z, u) else Ret R [] (z, u)
theorem feed_only : Only (FeedSteps W) (feed W) := by
  intro n s R
  rw [then_run]
  simp only [feed, FeedSteps]
  ways [onDec_iff]
  refine ite_iff ?_ ?_
  · cases s.1.dec <;> dsimp only <;> rfl
  · by_cases h : s.1.ctype = 0
    · rw [if_pos (.inl h), if_pos h]; exact then_run
    · rw [if_neg h]
      cases hd : s.1.dec with
      | none => rw [if_pos (.inr rfl)]; dsimp only; exact then_run
      | some o =>
        rw [if_neg (by simp [h])]; dsimp only; ways []
        simp only [Option.some.injEq, forall_eq']
        exact Wv.sub_congr fun b u => ite_iff then_run Iff.rfl
theorem tries_congr' {r : Res U α} {k k' : α → U → Prop} {h h' : PyExc → U → Prop} (h1 : ∀ a s, r = (.ok a, s) → (k a s ↔ k' a s)) (h2 : ∀ e s, r = (.error e, s) → (h e s ↔ h' e s)) : Tries r k h ↔ Tries r k' h' := by
  rcases r with ⟨e | a, s⟩
  · rw [tries_error, tries_error]; exact h2 e s rfl
  · rw [tries_ok, tries_ok]; exact h1 a s rfl
/-- Stored: the bytes, and the end is where nothing is left in the archive. Deflate: at most max(n, 4096) bytes; the end is where the decompressor says so, or where nothing is left in the archive and in the decompressor, and then it is flushed. The others: the same limit, without it if the method takes no limit (a TypeError); the end is where the decompressor says so, or where nothing is left and it wants input. -/
def InflateSteps : Int × B → Ext O × U → XR U O B → Prop := fun a s R =>
  let z := s.1
  if z.ctype = 0 then Ret R a.2 ({ z with eof := decide (z.cleft ≤ 0) }, s.2)
  else match z.dec with
  | none => Err R (noAttr "decompress") s
  | some o =>
    if z.ctype = 8 then Sub (W.decompress o a.2 (some (if a.1 < 4096 then 4096 else a.1))) z s.2 R fun d u =>
      let fin : Bool → U → Prop := fun e u => let z := { z with eof := e }; if e = true then Sub (W.dflush o) z u R fun t u => Ret R (d ++ t) (z, u) else Ret R d (z, u)
      Sub (W.deof o) z u R fun e u => if e = true then fin true u else if z.cleft ≤ 0 then Sub (W.tail o) z u R fun t u => fin (decide (t = [])) u else fin false u
    else
      let next : B → Ext O × U → Prop := fun d s => Sub (W.deof o) z s.2 R fun e u =>
        if e = true then Ret R d ({ z with eof := true }, u) else if z.cleft ≤ 0 then Sub (W.needs o) z u R fun b u => Ret R d ({ z with eof := b }, u) else Ret R d ({ z with eof := false }, u)
      Tries (low (C := Ext O) (W.decompress o a.2 (some (if a.1 < 4096 then 4096 else a.1))) s) (fun d s1 => next d (z, s1.2)) fun e s1 => if W.isType e = true then Sub (W.decompress o a.2 none) z s1.2 R fun d u => next d (z, u) else Err R e (z, s1.2)
theorem inflate_only (hT : W.isType (noAttr "decompress") = false) : Only (InflateSteps W) fun a => inflate W a.1 a.2 := by
  intro a s R
  obtain ⟨z, u⟩ := s
  rw [then_run]
  simp only [inflate, InflateSteps, noTail, show max a.1 4096 = if a.1 < 4096 then 4096 else a.1 by split <;> omega]
  ways [onDec_iff]
  refine ite_iff Iff.rfl ?_
  cases hd : z.dec with
  | none =>
    dsimp only
    by_cases h : z.ctype = 8
    · rw [if_pos h]
    · rw [if_neg h, then_catch]
      have : onDec "decompress" (fun o => W.decompress o a.2 (some (if a.1 < 4096 then 4096 else a.1))) (z, u) = (.error (noAttr "decompress"), z, u) := by
        unfold onDec; rw [bind_run]; dsimp only [self_]; rw [hd]; rfl
      rw [this, tries_error, hT]; simp
  | some o =>
    dsimp only
    refine ite_iff ?_ ?_
    · refine Wv.sub_congr fun d u => Wv.sub_congr fun e u => ?_
      cases e <;> simp only [if_true, if_false, Bool.false_eq_true, hd] <;> rfl
    · rw [then_catch]
      have e1 : ∀ m, onDec "decompress" (fun o => W.decompress o a.2 m) (z, u) = low (W.decompress o a.2 m) (z, u) := fun m => by
        unfold onDec; rw [bind_run]; dsimp only [self_]; rw [hd]
      rw [e1]
      refine tries_congr' (fun d s1 h => ?_) (fun e s1 h => ?_)
      · obtain ⟨z', u1⟩ := s1
        obtain rfl : z' = z := (congrArg (fun r => r.2.1) h).symm
        simp only [hd]
      · obtain ⟨z', u1⟩ := s1
        obtain rfl : z' = z := (congrArg (fun r => r.2.1) h).symm
        by_cases ht : W.isType e = true
        · simp only [ht, if_true, Option.elim, onDec_iff, hd]
        · simp only [ht, if_false, Option.elim, Bool.false_eq_true]
/-- The crc goes on over the new bytes, and at the end it must be the expected one. -/
def UpdateSpec (f : B → X U O Unit) : Prop := ∀ d z u, (z.ecrc = none → f d (z, u) = (.ok (), z, u)) ∧ ∀ e r, z.ecrc = some e → z.rcrc = some r →
  f d (z, u) = (if z.eof = true ∧ W.crc d r ≠ e then .error (badZip ("Bad CRC-32 for file " ++ str (UnicodeObj.unicodeRepr z.name))) else .ok (), { z with rcrc := some (W.crc d r) }, u)
theorem update_proven : UpdateSpec W (updateCrc W) := by
  intro d z u
  refine ⟨fun h => ?_, fun e r he hr => ?_⟩
  · simp only [updateCrc, bind_run, self_, h]; rfl
  · simp only [updateCrc, bind_run, self_, he, hr, set_]; split <;> rfl
/-- One `_read1`: nothing at the end or for no bytes; else what is read and decompressed, cut to what the member still has, which goes down by that; at 0 is the end; then the crc. -/
def StepSteps : Int → Ext O × U → XR U O B → Prop := fun n s R =>
  if s.1.eof = true ∨ n ≤ 0 then Ret R [] s else Then (feed W n s) R fun d s => Then (inflate W n d s) R fun d s =>
    let x := cut d s.1.left
    Then (updateCrc W x ({ s.1 with left := s.1.left - x.length, eof := s.1.eof || decide (s.1.left - x.length ≤ 0) }, s.2)) R fun _ s => Ret R x s
theorem step_only : Only (StepSteps W) (readStep W) := by
  intro n s R
  rw [then_run]
  simp only [readStep, StepSteps]
  ways []

/-! ### Loops -/

/-- `Loop one next n s j R`: `j` reads were made from the state `s`, where `n` bytes are wanted (none: all), and `R` is their outcome, the bytes one after another or the exception of the last. A read that gives more than was wanted leaves it in the buffer. With `one` the first read that gives something is the last. -/
inductive Loop (one : Bool) : Option Int → Ext O × U → Nat → XR U O B → Prop
  | stop (n s) (h : (∃ k, n = some k ∧ k ≤ 0) ∨ s.1.eof = true) : Loop one n s 0 (.ok [], s)
  | fails (n s e s1) (h : ∀ k, n = some k → 0 < k) (he : s.1.eof = false) (hr : readStep W (n.getD MAX_N) s = (.error e, s1)) : Loop one n s 1 (.error e, s1)
  | over (k : Int) (s d s1) (h : 0 < k) (he : s.1.eof = false) (hr : readStep W k s = (.ok d, s1)) (hd : k < d.length) : Loop one (some k) s 1 (.ok (d.take k.toNat), ({ s1.1 with buf := d, off := k.toNat }, s1.2))
  | last (n s d s1) (h : ∀ k, n = some k → 0 < k) (he : s.1.eof = false) (hr : readStep W (n.getD MAX_N) s = (.ok d, s1)) (hd : ∀ k, n = some k → d.length ≤ k) (h1 : one = true) (hn : d ≠ []) : Loop one n s 1 (.ok d, s1)
  | more (n s d s1 j r s2) (h : ∀ k, n = some k → 0 < k) (he : s.1.eof = false) (hr : readStep W (n.getD MAX_N) s = (.ok d, s1)) (hd : ∀ k, n = some k → d.length ≤ k) (h1 : one = false ∨ d = []) (ht : Loop one (n.map (· - d.length)) s1 j (r, s2)) :
      Loop one n s (j + 1) (r.map (d ++ ·), s2)
theorem loop_drain (one : Bool) (n : Option Int) (s : Ext O × U) (j : Nat) (R : XR U O B) (h : Loop W one n s j R) : ∀ (k : Nat) (b : B), j < k →
    (n = none → drain W one k b s = (R.1.map (b ++ ·), R.2)) ∧ ∀ m, n = some m → fill W one k m b s = (R.1.map (b ++ ·), R.2) := by
  induction h with
  | stop n s h =>
    intro k b hk
    obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    refine ⟨fun hn => ?_, fun m hm => ?_⟩
    · have he : s.1.eof = true := by rcases h with ⟨_, h, _⟩ | h; exact absurd (hn.symm.trans h) (by simp); exact h
      simp [drain, bind_run, self_, he, pure_run, Except.map]
    · have : m ≤ 0 ∨ s.1.eof = true := h.imp (fun ⟨x, h1, h2⟩ => by rw [hm] at h1; cases h1; exact h2) id
      simp [fill, bind_run, self_, this, pure_run, Except.map]
  | fails n s e s1 h he hr =>
    intro k b hk
    obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    refine ⟨fun hn => ?_, fun m hm => ?_⟩
    · subst hn; simp only [Option.getD_none] at hr
      simp [drain, bind_run, self_, he, hr, Except.map]
    · subst hm; simp only [Option.getD_some] at hr
      have := h m rfl
      simp [fill, bind_run, self_, he, hr, Except.map, show ¬ m ≤ 0 by omega]
  | over m s d s1 h he hr hd =>
    intro k b hk
    obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    refine ⟨fun hn => (by cases hn), fun m' hm => ?_⟩
    cases hm
    simp [fill, bind_run, self_, he, hr, Except.map, show ¬ m ≤ 0 by omega, hd, set_, pure_run]
  | last n s d s1 h he hr hd h1 hn' =>
    intro k b hk
    obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    refine ⟨fun hn => ?_, fun m hm => ?_⟩
    · subst hn; simp only [Option.getD_none] at hr
      simp [drain, bind_run, self_, he, hr, Except.map, h1, hn', pure_run]
    · subst hm; simp only [Option.getD_some] at hr
      have := h m rfl; have hd := hd m rfl
      simp [fill, bind_run, self_, he, hr, Except.map, show ¬ m ≤ 0 by omega, show ¬ m < d.length by omega, h1, hn', pure_run]
  | more n s d s1 j r s2 h he hr hd h1 ht ih =>
    intro k b hk
    obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have h1' : ¬(one = true ∧ d ≠ []) := by rintro ⟨a, b⟩; rcases h1 with h | h; simp [a] at h; exact b h
    have ih := ih k (b ++ d) (by omega)
    have e : ∀ r : Py B, (r.map (d ++ ·)).map (b ++ ·) = r.map (b ++ d ++ ·) := fun r => by cases r <;> simp [Except.map]
    refine ⟨fun hn => ?_, fun m hm => ?_⟩
    · subst hn; simp only [Option.getD_none] at hr
      rw [drain, bind_run]; dsimp only [self_]
      rw [he]; simp only [Bool.false_eq_true, if_false]
      rw [bind_run, hr]; dsimp only
      rw [if_neg h1', ih.1 rfl, e]
    · subst hm; simp only [Option.getD_some] at hr
      have hm := h m rfl; have hd := hd m rfl
      rw [fill, bind_run]; dsimp only [self_]
      rw [he, if_neg (by simp; omega), bind_run, hr]; dsimp only
      rw [if_neg (by omega), if_neg h1', ih.2 _ rfl, e]
/-- `read(n)` and `read1(n)`. What the buffer still has comes first; if that is more than n, only it. Else the buffer is emptied and the loop goes on for what is missing; None and a negative n want all. `fuel` is more than the number of reads. -/
def ReadSpec (one : Bool) (f : Nat → Option Int → X U O B) : Prop := ∀ n z u,
  (∀ k : Int, n = some k → 0 ≤ k → k + z.off < z.buf.length → ∀ fuel, f fuel n (z, u) = (.ok ((z.buf.drop z.off).take k.toNat), { z with off := z.off + k.toNat }, u)) ∧
  ((∀ k : Int, n = some k → 0 ≤ k → (z.buf.length : Int) ≤ k + z.off) → ∀ j R, Loop W one ((n.filter fun k => decide (0 ≤ k)).map fun k => k + (z.off : Int) - z.buf.length) ({ z with buf := [], off := 0 }, u) j R →
    ∀ fuel, j < fuel → f fuel n (z, u) = (R.1.map (z.buf.drop z.off ++ ·), R.2))
theorem body_proven (one : Bool) : ReadSpec W one (readBody W one) := by
  refine fun n z u => ⟨fun k hn h0 hk fuel => ?_, fun hb j R hl fuel hj => ?_⟩
  · subst hn
    simp only [readBody, bind_run, self_]
    rw [if_neg (by omega), if_pos hk]; rfl
  · have := loop_drain W one _ _ j R hl fuel (z.buf.drop z.off) hj
    cases n with
    | none => simp only [readBody, bind_run, self_, set_]; exact this.1 rfl
    | some k =>
      by_cases h0 : k < 0
      · simp only [readBody, bind_run, self_]
        rw [if_pos h0]; simp only [bind_run, set_]
        exact this.1 (by simp [Option.filter, show ¬ 0 ≤ k by omega])
      · have := this.2 (k + z.off - z.buf.length) (by simp [Option.filter, show 0 ≤ k by omega])
        have hb := hb k rfl (by omega)
        simp only [readBody, bind_run, self_]
        rw [if_neg h0, if_neg (by omega)]; simp only [bind_run, set_]
        exact this
def ExtReadSpec (f : Nat → Option Int → X U O B) : Prop := (∀ fuel n z u, z.closed = true → f fuel n (z, u) = (.error (.valueError "read from closed file."), z, u)) ∧ ∃ g, ReadSpec W false g ∧ ∀ fuel n z u, z.closed = false → f fuel n (z, u) = g fuel n (z, u)
theorem extRead_proven : ExtReadSpec W (extRead W) := by
  refine ⟨fun fuel n z u h => ?_, _, body_proven W false, fun fuel n z u h => ?_⟩ <;> simp only [extRead, bind_run, self_, h] <;> rfl
/-- With enough in the buffer nothing is read. Else `read(n)` is done and its bytes are put back in front of the rest, or the place in the buffer goes back if they are all in it. The answer is at most 512 bytes. -/
def PeekSteps (fuel : Nat) : Int → Ext O × U → XR U O B → Prop := fun n s R =>
  let see : Ext O × U → Prop := fun s => Ret R ((s.1.buf.drop s.1.off).take 512) s
  if n ≤ (s.1.buf.length : Int) - s.1.off then see s else Then (extRead W fuel (some n) s) R fun c s =>
    see (if s.1.off < c.length then { s.1 with buf := c ++ s.1.buf.drop s.1.off, off := 0 } else { s.1 with off := s.1.off - c.length }, s.2)
theorem peek_only (fuel : Nat) : Only (PeekSteps W fuel) (extPeek W fuel) := by
  intro n s R
  rw [then_run]
  simp only [extPeek, PeekSteps]
  ways []
  by_cases h : n ≤ (s.1.buf.length : Int) - s.1.off
  · rw [if_pos h, if_neg (by omega)]
  · rw [if_neg h, if_pos (by omega)]
    refine then_congr fun c s => ?_
    by_cases h : s.1.off < c.length
    · simp only [if_pos h, if_pos (show c.length > s.1.off from h)]
    · simp only [if_neg h, if_neg (show ¬ c.length > s.1.off from h)]
/-- Without a limit a line that is in the buffer comes from there; all else is the method of the base class with the same limit. -/
def ReadlineSpec (line : Int → X U O B) (f : Int → X U O B) : Prop := ∀ n z u, (∀ a b, n < 0 → 10 ∉ a → z.buf.drop z.off = a ++ 10 :: b → f n (z, u) = (.ok (a ++ [10]), { z with off := z.off + (a.length + 1) }, u)) ∧
  (0 ≤ n ∨ 10 ∉ z.buf.drop z.off → f n (z, u) = line n (z, u))
theorem readline_proven (line : Int → X U O B) : ReadlineSpec line (extReadline line) := by
  refine fun n z u => ⟨fun a b hn ha hb => ?_, fun h => ?_⟩
  · have hi : (z.buf.drop z.off).findIdx? (· == 10) = some a.length := by
      rw [hb, List.findIdx?_append, List.findIdx?_eq_none_iff.2 fun x hx => by simp; rintro rfl; exact ha hx]; simp [List.findIdx?_cons]
    simp only [extReadline, bind_run, self_]
    rw [if_pos hn, hi]; dsimp only [bind_run, set_]
    rw [hb, List.take_append]; simp [pure_run, Nat.add_assoc, bind_run, set_, List.take_of_length_le]
  · simp only [extReadline, bind_run, self_]
    by_cases hn : n < 0
    · rw [if_pos hn, List.findIdx?_eq_none_iff.2 fun x hx => by simp; rintro rfl; exact (h.resolve_left (by omega)) hx]
    · rw [if_neg hn]

/-! ### The object -/

/-- The first bytes of an encrypted member: a new decrypter for the password, 12 bytes of the file, 12 less in the archive; the answer is the last of them, decrypted; fewer are an IndexError. -/
def InitDecSteps : Unit → Ext O × U → XR U O Nat → Prop := fun _ s R =>
  let k := (s.1.pwd.getD []).foldl (updateKeys crcTable) startKeys
  Sub (W.read 12) { s.1 with decr := some (crcTable, k) } s.2 R fun h u =>
    let z := { s.1 with cleft := s.1.cleft - 12, decr := some (crcTable, (decrypt crcTable k h).2) }
    match (decrypt crcTable k h).1[11]? with | some c => Ret R c (z, u) | none => Err R (.indexError "index out of range") (z, u)
theorem initDec_only : Only (InitDecSteps W) fun _ => initDecrypter W := by
  intro a s R
  rw [then_run]
  simp only [initDecrypter, InitDecSteps]
  ways []
  refine Wv.sub_congr fun h u => ?_
  simp only [newDecrypter, Option.getD_some, startKeys]
  generalize decrypt crcTable _ h = r
  rcases r.1[11]? with _ | c <;> dsimp only <;> ways []
theorem low_tries (m : M U α) (s : C × U) (k : α → C × U → Prop) (h : PyExc → C × U → Prop) : Tries (low m s) k h ↔ Tries (m s.2) (fun a u => k a (s.1, u)) (fun e u => h e (s.1, u)) := by
  unfold low
  rcases m s.2 with ⟨e | a, u⟩
  · rw [tries_error, tries_error]
  · rw [tries_ok, tries_ok]
theorem set_tries (f : C → C) (s : C × U) (k : Unit → C × U → Prop) (h : PyExc → C × U → Prop) : Tries (set_ f s) k h ↔ k () (f s.1, s.2) := tries_ok _ _ _ _
theorem self_tries (s : C × U) (k : C → C × U → Prop) (h : PyExc → C × U → Prop) : Tries (self_ s) k h ↔ k s.1 s := tries_ok _ _ _ _
/-- With a password that is not empty the first bytes are decrypted, and a RuntimeError is raised if the byte is not the one of the member. -/
def PwdSteps : Info × Option B → Ext O × U → XR U O Unit → Prop := fun a s R =>
  let z := { s.1 with decr := none }
  if a.2 = none ∨ a.2 = some [] then Ret R () (z, s.2) else
    (∀ e, checkByte a.1 = .error e → Err R e (z, s.2)) ∧ ∀ c, checkByte a.1 = .ok c → Then (initDecrypter W (z, s.2)) R fun h s => if (h : Int) = c then Ret R () s else Err R (.named "RuntimeError" ("Bad password for file " ++ str (UnicodeObj.unicodeRepr a.1.orig))) s
theorem pwd_only : Only (PwdSteps W) fun a => initPwd W a.1 a.2 := by
  intro a s R
  obtain ⟨i, pwd⟩ := a
  rw [then_run]
  simp only [initPwd, PwdSteps]
  ways [Wv.lift_iff]
  have : (pwd = none ∨ pwd = some []) ↔ ¬ (pwd.getD [] ≠ []) := by cases pwd <;> simp
  by_cases h : pwd.getD [] = []
  · rw [if_pos (this.2 (by simpa using h)), if_neg (by simpa using h)]
  · rw [if_neg (fun x => (this.1 x) h), if_pos h]
    refine and_congr Iff.rfl (forall_congr' fun c => forall_congr' fun _ => then_congr fun h s => ?_)
    by_cases h' : (h : Int) = c
    · simp only [h', if_true, ne_eq, not_true_eq_false, if_false]
    · simp only [h', if_false, ne_eq, not_false_eq_true, if_true]; rfl
/-- The file, the password and whether to close are the arguments. Every other attribute is from the entry of the member; then a decompressor for its method, whose refusal goes on. A member without a CRC has no check. If the file says that it can seek, its place, the sizes and the crc are kept and the object can seek too; it cannot without a CRC, or if one of the two calls is an AttributeError. The password comes last. -/
def ExtInitSteps : Nat × T × Info × Option B × Bool → Ext O × U → XR U O Unit → Prop := fun a s R =>
  let i := a.2.2.1
  let z : Ext O := { s.1 with file := some a.1, pwd := a.2.2.2.1, closeFile := a.2.2.2.2, ctype := i.ctype, cleft := i.csize, left := i.fsize }
  Sub (getDecompressor compressorNames W.mods W.make i.ctype) z s.2 R fun d u =>
    let z := { z with dec := d, eof := false, buf := [], off := 0, newlines := none, mode := a.2.1, name := i.name, ecrc := i.crc, rcrc := if i.crc.isSome = true then some (W.crc [] 0) else z.rcrc, seekable := false }
    let fin : Ext O → U → Prop := fun z u => Then (initPwd W i a.2.2.2.1 (z, u)) R fun _ s => Ret R () s
    let no : Ext O → PyExc → U → Prop := fun z e u => if W.isAttr e = true then fin z u else Err R e (z, u)
    Tries (W.seekable u) (fun b u => if b = true then Tries (W.tell u) (fun p u =>
      let z := { z with place := some (p, i.csize, i.fsize) }
      match z.rcrc with | none => fin z u | some c => fin { z with crc0 := some (c, i.crc), seekable := true } u) (no z) else fin z u) (no z)
theorem extInit_only : Only (ExtInitSteps W) fun a => extInit W a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2 := by
  intro a s R
  obtain ⟨file, mode, i, pwd, cf⟩ := a
  obtain ⟨z, u⟩ := s
  rw [then_run]
  simp only [extInit, ExtInitSteps, initSeek]
  ways [then_catch, tries_bind, low_tries, set_tries, self_tries]
  refine Wv.sub_congr fun d u => ?_
  have hno : ∀ (e : PyExc) (s : Ext O × U), (if W.isAttr e = true then Then (initPwd W i pwd s) R fun _ s => R = (.ok (), s) else R = (.error e, s)) ↔
      ((if W.isAttr e = true then some (pure ()) else none : Option (X U O Unit)).elim (R = (.error e, s)) fun c => Then (c s) R fun _ s => Then (initPwd W i pwd s) R fun a s => R = (.ok a, s)) := by
    intro e s
    by_cases h : W.isAttr e = true
    · simp only [h, if_true, Option.elim]; rw [then_pure]
    · simp only [h, if_false, Option.elim, Bool.false_eq_true]
  refine tries_congr (fun b u => ?_) (fun e u => hno e _)
  cases b with
  | false => simp only [Bool.false_eq_true, if_false]; rw [tries_pure]
  | true =>
    simp only [if_true]
    rw [tries_bind, low_tries]
    refine tries_congr (fun p u => ?_) (fun e u => hno e _)
    rw [tries_bind, set_tries, tries_bind, self_tries]
    dsimp only
    rcases (if i.crc.isSome = true then some (W.crc [] 0) else z.rcrc) with _ | c <;> dsimp only
    · rw [tries_pure]
    · rw [tries_bind, set_tries, set_tries]
/-- The text of a closed object has only the class. -/
def ExtReprSpec (f : T → Ext O → T) : Prop := ∀ c z, f c z = cs "<" ++ c ++ (if z.closed = true then cs " [closed]" else cs " name=" ++ UnicodeObj.unicodeRepr z.name ++ if z.ctype = 0 then [] else cs " compress_type=" ++ methodName z.ctype) ++ cs ">"
theorem extRepr_proven : ExtReprSpec (O := O) extRepr := by
  intro c z
  unfold extRepr
  cases z.closed <;> by_cases h : z.ctype = 0 <;> simp [h]
/-- Refused if the object is closed; else True, and whether the file could seek. -/
def AskSpec (r s : X U O Bool) : Prop := ∀ z u, (z.closed = true → r (z, u) = (.error (.valueError "I/O operation on closed file."), z, u) ∧ s (z, u) = (.error (.valueError "I/O operation on closed file."), z, u)) ∧
  (z.closed = false → r (z, u) = (.ok true, z, u) ∧ s (z, u) = (.ok z.seekable, z, u))
theorem ask_proven : AskSpec (U := U) (O := O) readable isSeekable := by
  refine fun z u => ⟨fun h => ⟨?_, ?_⟩, fun h => ⟨?_, ?_⟩⟩ <;> simp only [readable, isSeekable, bind_run, self_, h] <;> rfl
/-- The object is closed in every case; the file only if it is the object's own, and its exception goes on. -/
def ExtCloseSpec (f : X U O Unit) : Prop := ∀ z u, f (z, u) = if z.closeFile = true then ((W.close u).1, { z with closed := true }, (W.close u).2) else (.ok (), { z with closed := true }, u)
theorem extClose_proven : ExtCloseSpec W (extClose W) := by
  intro z u
  by_cases h : z.closeFile = true <;> simp [extClose, bind_run, self_, finallyX, set_, low, h, pure_run]
/-- The size of the member without what is still to come and what the buffer still has -/
def TellSpec (f : X U O Int) : Prop := ∀ z u, (z.closed = true → f (z, u) = (.error (.valueError "tell on closed file."), z, u)) ∧
  (z.closed = false → z.seekable = false → f (z, u) = (.error (.named "UnsupportedOperation" "underlying stream is not seekable"), z, u)) ∧
  (z.closed = false → z.seekable = true → ∀ a b n, z.place = some (a, b, n) → f (z, u) = (.ok (n - z.left - ((z.buf.length : Int) - z.off)), z, u))
theorem tell_proven : TellSpec (U := U) (O := O) extTell := by
  refine fun z u => ⟨fun h => ?_, fun h h' => ?_, fun h h' a b n hp => ?_⟩
  · simp only [extTell, bind_run, self_, h]; rfl
  · simp only [extTell, bind_run, self_, h, h']; rfl
  · simp only [extTell, bind_run, self_, h, h', hp, Bool.false_eq_true, Bool.true_eq_false, if_false]
    rw [show n - z.left - ((z.buf.length : Int) - z.off) = n - z.left - z.buf.length + z.off by omega]; rfl
/-- The lengths of the reads that pass over `n` bytes: 2**24 each, and the rest -/
def parts (n : Int) : List Int := List.replicate (n.toNat / 16777216) 16777216 ++ if n.toNat % 16777216 = 0 then [] else [((n.toNat % 16777216 : Nat) : Int)]
def skipAll (fuel : Nat) : List Int → X U O Unit
  | [] => pure ()
  | n :: r => do let _ ← extRead W fuel (some n); skipAll fuel r
theorem skip_parts (fuel : Nat) : ∀ (k : Nat) (n : Int), (parts n).length < k → skip W fuel k n = skipAll W fuel (parts n) := by
  intro k
  induction k with
  | zero => intro n h; omega
  | succ k ih =>
    intro n h
    by_cases h0 : n ≤ 0
    · have : parts n = [] := by unfold parts; rw [show n.toNat = 0 by omega]; rfl
      rw [this, skip, if_neg (by omega)]; rfl
    · by_cases h1 : n < 16777216
      · have hp : parts n = [n] := by
          unfold parts; rw [Nat.div_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), if_neg (by omega), show ((n.toNat : Nat) : Int) = n by omega]; rfl
        have hp0 : parts (n - min 16777216 n) = [] := by unfold parts; rw [show (n - min 16777216 n).toNat = 0 by omega]; rfl
        rw [hp] at h ⊢
        rw [skip, if_pos (by omega), ih _ (by rw [hp0]; simp at h ⊢; omega), hp0, show min 16777216 n = n by omega]; rfl
      · have hp : parts n = 16777216 :: parts (n - 16777216) := by
          unfold parts
          rw [show n.toNat = (n - 16777216).toNat + 16777216 by omega, Nat.add_div_right _ (by decide), Nat.add_mod_right, List.replicate_succ]; rfl
        rw [hp] at h ⊢
        rw [skip, if_pos (by omega), show min 16777216 n = 16777216 by omega, ih _ (by simp at h; omega)]; rfl
/-- Back to the start: the file goes to the kept place, crc, sizes and buffer are as at the start, a new decompressor is made, and an encrypted member gets a new decrypter. -/
def RewindSteps : Int × Int × Int → Ext O × U → XR U O Unit → Prop := fun a s R =>
  let z := s.1
  Sub (W.seek a.1 none) z s.2 R fun _ u => match z.crc0 with
    | none => Err R (extAttr "_orig_start_crc") (z, u)
    | some (c, e) =>
      let z := { z with rcrc := some c, ecrc := e, cleft := a.2.1, left := a.2.2, buf := [], off := 0 }
      Sub (getDecompressor compressorNames W.mods W.make z.ctype) z u R fun d u =>
        let z := { z with dec := d, eof := false }
        if z.decr.isSome = true then Then (initDecrypter W (z, u)) R fun _ s => Ret R () s else Ret R () (z, u)
theorem rewind_only : Only (RewindSteps W) fun a => rewind W a.1 a.2.1 a.2.2 := by
  intro a s R
  rw [then_run]
  simp only [rewind, RewindSteps]
  ways []
  refine Wv.sub_congr fun _ u => ?_
  rcases h : s.1.crc0 with _ | ⟨c, e⟩ <;> dsimp only <;> ways [h]
/-- The new place is `offset` from the start, the place or the end, and is moved into the member. If the buffer has it, only the place in the buffer changes. A stored member that is not encrypted moves the file by the difference, less what the buffer had ahead, and is not checked from then on. Else a place before goes back to the start; then the bytes up to the new place are read and dropped. The answer is `tell()`. -/
def SeekSteps (fuel : Nat) : Int × Int → Ext O × U → XR U O Int → Prop := fun a s R =>
  let z := s.1
  if z.closed = true then Err R (.valueError "seek on closed file.") s else if z.seekable = false then Err R (.named "UnsupportedOperation" "underlying stream is not seekable") s else match z.place with
  | none => Err R (extAttr "_orig_file_size") s
  | some (start, csize, fsize) =>
    if a.2 ∉ [0, 1, 2] then Err R (.valueError "whence must be os.SEEK_SET (0), os.SEEK_CUR (1), or os.SEEK_END (2)") s else
    let cur := fsize - z.left - z.buf.length + z.off
    let goal := (if a.2 = 0 then 0 else if a.2 = 1 then cur else fsize) + a.1
    let goal := if goal > fsize then max fsize 0 else max goal 0
    let fin : Ext O × U → Prop := fun s => Then (extTell s) R fun p s => Ret R p s
    let k := goal - cur + z.off
    if 0 ≤ k ∧ k < z.buf.length then fin ({ z with off := k.toNat }, s.2)
    else if z.ctype = 0 ∧ z.decr = none ∧ goal ≠ cur then let m := k - z.buf.length
      Sub (W.seek m (some 1)) { z with ecrc := none } s.2 R fun _ u => fin ({ z with ecrc := none, left := z.left - m, cleft := z.cleft - m, eof := decide (z.left - m ≤ 0), buf := [], off := 0 }, u)
    else if goal < cur then Then (rewind W start csize fsize s) R fun _ s => Then (skip W fuel fuel goal s) R fun _ s => fin s
    else Then (skip W fuel fuel (goal - cur) s) R fun _ s => fin s
theorem seek_only (fuel : Nat) : Only (SeekSteps W fuel) fun a => extSeek W fuel a.1 a.2 := by
  intro a s R
  obtain ⟨o, w⟩ := a
  rw [then_run]
  simp only [extSeek, SeekSteps, notSeekable]
  ways []
  by_cases hc : s.1.closed = true
  · rw [if_pos hc, if_pos hc]
  by_cases hs : s.1.seekable = false
  · rw [if_neg hc, if_neg hc, if_pos hs, if_pos hs]
  rw [if_neg hc, if_neg hc, if_neg hs, if_neg hs]
  have ht : ∀ (a b n : Int), s.1.place = some (a, b, n) → extTell s = (.ok (n - s.1.left - s.1.buf.length + s.1.off), s) := fun a b n h => by
    have := (tell_proven s.1 s.2).2.2 (by simpa using hc) (by simpa using hs) a b n h
    rw [show n - s.1.left - ((s.1.buf.length : Int) - s.1.off) = n - s.1.left - s.1.buf.length + s.1.off by omega] at this; exact this
  cases hp : s.1.place with
  | none =>
    have : extTell s = (.error (extAttr "_orig_file_size"), s) := by
      simp only [extTell, bind_run, self_, hc, hs, hp]; rfl
    rw [this, then_error]
  | some p =>
    obtain ⟨start, csize, fsize⟩ := p
    rw [ht start csize fsize hp, then_ok]
    dsimp only
    ways []
    by_cases hw : w ∈ [0, 1, 2]
    · have hw' : ¬(w ≠ 0 ∧ w ≠ 1 ∧ w ≠ 2) := by simp at hw; omega
      rw [if_neg (fun h => h hw), if_neg hw']
      generalize fsize - s.1.left - s.1.buf.length + s.1.off = cur
      have clamp : ∀ x : Int, max (min x fsize) 0 = if x > fsize then max fsize 0 else max x 0 := fun x => by split <;> omega
      have g : max (min (if w = 0 then o else if w = 1 then cur + o else fsize + o) fsize) 0 = if (if w = 0 then 0 else if w = 1 then cur else fsize) + o > fsize then max fsize 0 else max ((if w = 0 then 0 else if w = 1 then cur else fsize) + o) 0 := by
        rw [clamp]
        have : (if w = 0 then o else if w = 1 then cur + o else fsize + o) = (if w = 0 then 0 else if w = 1 then cur else fsize) + o := by split; omega; split <;> rfl
        rw [this]
      rw [g]
      generalize (if (if w = 0 then 0 else if w = 1 then cur else fsize) + o > fsize then max fsize 0 else max ((if w = 0 then 0 else if w = 1 then cur else fsize) + o) 0) = goal
      have e1 : (goal - cur ≠ 0) ↔ goal ≠ cur := by omega
      have e2 : (goal - cur < 0) ↔ goal < cur := by omega
      have e3 : goal - cur - ((s.1.buf.length : Int) - s.1.off) = goal - cur + s.1.off - s.1.buf.length := by omega
      have e4 : (s.1.decr.isSome = false) ↔ s.1.decr = none := by cases s.1.decr <;> simp
      simp only [e1, e2, e3, e4, hp]
    · have hw' : w ≠ 0 ∧ w ≠ 1 ∧ w ≠ 2 := by simp at hw; omega
      rw [if_pos hw, if_pos hw']
end
end PyLean.TextLibs.Zf
