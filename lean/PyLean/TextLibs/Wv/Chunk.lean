import PyLean.TextLibs.Wv.Base

/-! `_byteswap` and `_Chunk`, Lib/wave.py:107-225: the bodies, and what they do on every path. Each statement holds of exactly one function. -/

namespace PyLean.TextLibs.Wv

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Tb

/-- The inner loop, :111-112; none for an index that does not exist -/
def swapIn (data : B) (width i : Nat) : Nat → List Nat → Option (List Nat)
  | 0, out => some out
  | n + 1, out => do
    let j := width - (n + 1)
    let b ← data[i + j]?
    if i + width - 1 - j < out.length then swapIn data width i n (out.set (i + width - 1 - j) b) else none
/-- The outer loop, :110; `n` bounds its passes -/
def swapOut (data : B) (width : Nat) : Nat → Nat → List Nat → Option (List Nat)
  | 0, _, out => some out
  | n + 1, i, out => if i < data.length then do swapOut data width n (i + width) (← swapIn data width i width out) else some out
/-- `_byteswap(data, width)`, :107-114, for `data` of bytes and a width that is positive; ValueError of `range` for the width 0 -/
def byteswap (data : B) (width : Nat) : Py B := if width = 0 then .error (.valueError "range() arg 3 must not be zero") else
  match swapOut data width data.length 0 (List.replicate data.length 0) with
  | some r => .ok r
  | none => .error (.indexError "bytearray index out of range")

/-- The attributes of a `_Chunk` but `file`. `offset` is none if `seekable` is False. -/
structure Chunk where
  closed : Bool := false
  align : Bool := true
  name : B
  size : Int
  sizeRead : Int := 0
  offset : Option Int
  deriving DecidableEq, Repr

section
variable {U : Type} (F : In U)

/-- `struct.unpack_from(<n bytes>, read)` in a `try` whose `except struct.error` raises EOFError: at least `n` bytes, of which the first `n` are used -/
def need (n : Nat) (read : M U B) : M U B := do
  let d ← tryX read fun e => if F.isStruct e = true then some (raise eof) else none
  if d.length < n then raise eof else return d
/-- `_Chunk.__init__`, :118-141 -/
def chunkInit (align bigendian inclheader : Bool) : M U Chunk := do
  let name ← F.read 4
  if name.length < 4 then raise eof else
  let d ← need F 4 (F.read 4)
  let size : Int := if bigendian = true then (unle (d.take 4).reverse : Nat) else (unle (d.take 4) : Nat)
  let size := if inclheader = true then size - 8 else size
  let offset ← tryX (do return some (← F.tell)) fun e => if F.isAttr e = true ∨ F.isOS e = true then some (pure none) else none
  return { align, name, size, offset }
/-- `getname`, :143-145 -/
def chunkName : M (Chunk × U) B := do return (← self_).name
/-- `seek`, :154-171 -/
def chunkSeek (pos whence : Int) : M (Chunk × U) Unit := do
  let c ← self_
  if c.closed = true then raise closedErr else
  match c.offset with
  | none => raise (.named "OSError" "cannot seek")
  | some offset => do
    let pos := if whence = 1 then pos + c.sizeRead else if whence = 2 then pos + c.size else pos
    if pos < 0 ∨ pos > c.size then raise (.named "RuntimeError" "") else
    low (F.seek (some (offset + pos)) 0)
    set_ fun c => { c with sizeRead := pos }
/-- `tell`, :173-176 -/
def chunkTell : M (Chunk × U) Int := do
  let c ← self_
  if c.closed = true then raise closedErr else return c.sizeRead
/-- `read`, :178-199 -/
def chunkRead (size : Int) : M (Chunk × U) B := do
  let c ← self_
  if c.closed = true then raise closedErr else
  if c.sizeRead ≥ c.size then return [] else
  let size := if size < 0 then c.size - c.sizeRead else size
  let size := if size > c.size - c.sizeRead then c.size - c.sizeRead else size
  let data ← low (F.read size)
  set_ fun c => { c with sizeRead := c.sizeRead + data.length }
  let c ← self_
  if c.sizeRead = c.size ∧ c.align = true ∧ c.size % 2 = 1 then
    let dummy ← low (F.read 1)
    set_ fun c => { c with sizeRead := c.sizeRead + dummy.length }
    return data
  else return data
/-- The loop of `skip`, :221-225 -/
def skipLoop (n : Nat) : M (Chunk × U) Unit := whileX (fun (_ : Unit) => do
  let c ← self_
  if c.sizeRead < c.size then
    let dummy ← chunkRead F (min 8192 (c.size - c.sizeRead))
    if dummy = [] then raise eof else return .inl ()
  else return .inr ()) n ()
/-- `skip`, :201-225 -/
def chunkSkip (n : Nat) : M (Chunk × U) Unit := do
  let c ← self_
  if c.closed = true then raise closedErr else
  if c.offset.isSome = true then
    let k := c.size - c.sizeRead
    let k := if c.align = true ∧ c.size % 2 = 1 then k + 1 else k
    let done ← low (tryX (do F.seek (some k) 1; return true) fun e => if F.isOS e = true then some (pure false) else none)
    if done = true then set_ fun c => { c with sizeRead := c.sizeRead + k } else skipLoop F n
  else skipLoop F n
/-- `close`, :147-152 -/
def chunkClose (n : Nat) : M (Chunk × U) Unit := do
  let c ← self_
  if c.closed = false then finallyX (chunkSkip F n) (set_ fun c => { c with closed := true }) else return ()
/-- A chunk as the file of another chunk -/
def Chunk.asIn : In (Chunk × U) where
  read := chunkRead F
  tell := chunkTell
  seek pos whence := match pos with | some pos => chunkSeek F pos whence | none => raise (.typeError "~None")
  isOS := F.isOS
  isAttr := F.isAttr
  isStruct := F.isStruct
  isEOF := F.isEOF
  os_os := F.os_os
  eof_eof := F.eof_eof

/-! ### What they do -/

/-- At least `n` bytes come; fewer, or a struct.error of the read, is EOFError. -/
def NeedThen {β : Type} (n : Nat) (read : M U B) (u : U) (R : Res U β) (k : B → U → Prop) : Prop :=
  Tries (read u) (fun d u => if n ≤ d.length then k d u else Err R eof u) fun e u => if F.isStruct e = true then Err R eof u else Err R e u
theorem need_iff {β : Type} (n : Nat) (read : M U B) (u : U) (R : Res U β) (k : B → U → Prop) : NeedThen F n read u R k ↔ Then (need F n read u) R k := by
  unfold NeedThen need
  rw [then_bind, then_try]
  refine tries_congr (fun d u => ?_) fun e u => ?_
  · rw [then_ite]
    by_cases h : d.length < n
    · rw [if_pos h, if_neg (by omega), then_raise]; exact Iff.rfl
    · rw [if_neg h, if_pos (by omega), then_pure]
  · split <;> simp only [then_raise, Err]
structure ChunkArgs where
  align : Bool := true
  bigendian : Bool := true
  inclheader : Bool := false
/-- Four bytes are the name and four the size; fewer are EOFError, and then nothing more is read. The size counts the 8 bytes of the header if `inclheader`. The chunk starts where the file then is,
or nowhere if `tell` is missing or raises OSError. -/
def ChunkInitSteps (a : ChunkArgs) (u : U) (R : Res U Chunk) : Prop :=
  Then (F.read 4 u) R fun name u => if name.length < 4 then Err R eof u else NeedThen F 4 (F.read 4) u R fun d u =>
    ∀ b0 b1 b2 b3 r, d = b0 :: b1 :: b2 :: b3 :: r →
      let size : Int := (if a.bigendian = true then b0 * 2 ^ 24 + b1 * 2 ^ 16 + b2 * 2 ^ 8 + b3 else b0 + b1 * 2 ^ 8 + b2 * 2 ^ 16 + b3 * 2 ^ 24 : Nat)
      let made (offset : Option Int) (u : U) : Prop := Ret R { closed := false, align := a.align, name := name, size := if a.inclheader = true then size - 8 else size, sizeRead := 0, offset := offset } u
      Tries (F.tell u) (fun p u => made (some p) u) fun e u => if F.isAttr e = true ∨ F.isOS e = true then made none u else Err R e u
theorem chunkInit_only : Only (ChunkInitSteps F) fun a => chunkInit F a.align a.bigendian a.inclheader := by
  intro ⟨al, be, inc⟩ u R; rw [then_run]; unfold ChunkInitSteps chunkInit; dsimp only
  rw [then_bind]; refine then_congr fun name u => ?_
  rw [then_ite]; refine ite_iff (by rw [then_raise]; exact Iff.rfl) ?_
  rw [then_bind, ← need_iff]
  unfold NeedThen
  refine tries_congr (fun d u => ?_) fun _ _ => Iff.rfl
  by_cases h : 4 ≤ d.length
  · rw [if_pos h, if_pos h]
    match d, h with
    | b0 :: b1 :: b2 :: b3 :: r, _ =>
      simp only [List.cons.injEq, and_imp]
      have h1 : (unle ((b0 :: b1 :: b2 :: b3 :: r).take 4).reverse : Nat) = b0 * 2 ^ 24 + b1 * 2 ^ 16 + b2 * 2 ^ 8 + b3 := by simp [unle]; omega
      have h2 : (unle ((b0 :: b1 :: b2 :: b3 :: r).take 4) : Nat) = b0 + b1 * 2 ^ 8 + b2 * 2 ^ 16 + b3 * 2 ^ 24 := by simp [unle]; omega
      rw [then_bind, then_try, tries_bind, h1, h2]
      have hs : (if be = true then ((b0 * 2 ^ 24 + b1 * 2 ^ 16 + b2 * 2 ^ 8 + b3 : Nat) : Int) else ((b0 + b1 * 2 ^ 8 + b2 * 2 ^ 16 + b3 * 2 ^ 24 : Nat) : Int)) =
          ((if be = true then b0 * 2 ^ 24 + b1 * 2 ^ 16 + b2 * 2 ^ 8 + b3 else b0 + b1 * 2 ^ 8 + b2 * 2 ^ 16 + b3 * 2 ^ 24 : Nat) : Int) := by split <;> rfl
      rw [hs]
      constructor
      · intro h
        refine (tries_congr (fun p u => ?_) fun e u => ?_).1 (h b0 b1 b2 b3 r rfl rfl rfl rfl rfl)
        · rw [tries_pure, then_pure]; exact Iff.rfl
        · split <;> simp only [then_pure, Err, Ret]
      · rintro h _ _ _ _ _ rfl rfl rfl rfl rfl
        refine (tries_congr (fun p u => ?_) fun e u => ?_).2 h
        · rw [tries_pure, then_pure]; exact Iff.rfl
        · split <;> simp only [then_pure, Err, Ret]
  · rw [if_neg h, if_neg h]
def NameSteps (_ : Unit) (s : Chunk × U) (R : Res (Chunk × U) B) : Prop := Ret R s.1.name s
theorem chunkName_only : Only (NameSteps (U := U)) fun _ => chunkName := by intro a s R; rw [then_run]; unfold NameSteps chunkName; ways []
/-- ValueError for a closed chunk, OSError for one without a place in the file, RuntimeError for a place before the start or after the end. Else the file is asked to go there, from its start, and then
the place is remembered. -/
def SeekSteps (a : Int × Int) (s : Chunk × U) (R : Res (Chunk × U) Unit) : Prop :=
  if s.1.closed = true then Err R closedErr s else
  (s.1.offset = none → Err R (.named "OSError" "cannot seek") s) ∧ ∀ start, s.1.offset = some start →
    ∀ to : Int, to = a.1 + (if a.2 = 1 then s.1.sizeRead else if a.2 = 2 then s.1.size else 0) →
      if 0 ≤ to ∧ to ≤ s.1.size then Sub (F.seek (some (start + to)) 0) s.1 s.2 R fun _ u => Ret R () ({ s.1 with sizeRead := to }, u) else Err R (.named "RuntimeError" "") s
theorem chunkSeek_only : Only (SeekSteps F) fun a => chunkSeek F a.1 a.2 := by
  intro ⟨pos, wh⟩ ⟨⟨cl, al, nm, sz, sr, off⟩, u⟩ R; rw [then_run]; unfold SeekSteps chunkSeek; dsimp only
  have e : (if wh = 1 then pos + sr else if wh = 2 then pos + sz else pos) = pos + (if wh = 1 then sr else if wh = 2 then sz else 0) := by split <;> (try split) <;> omega
  cases off with
  | none => ways []; simp
  | some o =>
    ways [e]
    simp only [reduceCtorEq, false_implies, true_and, Option.some.injEq, forall_eq', forall_eq]
    refine ite_iff Iff.rfl ?_
    generalize pos + (if wh = 1 then sr else if wh = 2 then sz else 0) = q
    by_cases hp : 0 ≤ q ∧ q ≤ sz
    · rw [if_pos hp, if_neg (by omega)]
    · rw [if_neg hp, if_pos (by omega)]
def TellSteps (_ : Unit) (s : Chunk × U) (R : Res (Chunk × U) Int) : Prop := (s.1.closed = true → Err R closedErr s) ∧ (s.1.closed = false → Ret R s.1.sizeRead s)
theorem chunkTell_only : Only (TellSteps (U := U)) fun _ => chunkTell := by
  intro a ⟨c, u⟩ R; rw [then_run]; unfold TellSteps chunkTell; ways []
  cases h : c.closed <;> simp
theorem ite_congr_iff {p q P P' Q Q' : Prop} [Decidable p] [Decidable q] (hc : p ↔ q) (h : P ↔ P') (h' : Q ↔ Q') : (if p then P else Q) ↔ if q then P' else Q' := by
  by_cases hp : p
  · rw [if_pos hp, if_pos (hc.1 hp)]; exact h
  · rw [if_neg hp, if_neg fun h => hp (hc.2 h)]; exact h'
/-- Nothing at the end, and nothing is asked for. Else the file is asked for `size` bytes, or for all that are left if there are no more or `size` is negative; what it gives is counted, and is the
outcome. If that is just the rest of a chunk with an odd size, one byte more is read, counted, and dropped. -/
def ReadThen {β : Type} (size : Int) (s : Chunk × U) (R : Res (Chunk × U) β) (k : B → Chunk × U → Prop) : Prop :=
  let c := s.1
  let left := c.size - c.sizeRead
  if c.closed = true then Err R closedErr s else if left ≤ 0 then k [] s else
    Sub (F.read (if 0 ≤ size ∧ size ≤ left then size else left)) c s.2 R fun d u =>
      if (d.length : Int) = left ∧ c.align = true ∧ c.size % 2 = 1 then Sub (F.read 1) { c with sizeRead := c.size } u R fun x u => k d ({ c with sizeRead := c.size + x.length }, u)
      else k d ({ c with sizeRead := c.sizeRead + d.length }, u)
theorem read_iff {β : Type} (size : Int) (s : Chunk × U) (R : Res (Chunk × U) β) (k : B → Chunk × U → Prop) : ReadThen F size s R k ↔ Then (chunkRead F size s) R k := by
  obtain ⟨c, u⟩ := s
  unfold ReadThen chunkRead; dsimp only
  ways []
  refine ite_iff Iff.rfl (ite_congr_iff (by omega) Iff.rfl ?_)
  have e : (if 0 ≤ size ∧ size ≤ c.size - c.sizeRead then size else c.size - c.sizeRead) = if (if size < 0 then c.size - c.sizeRead else size) > c.size - c.sizeRead then c.size - c.sizeRead else if size < 0 then c.size - c.sizeRead else size := by
    split <;> split <;> split <;> omega
  rw [e]
  refine sub_congr fun d u => ?_
  by_cases h : c.sizeRead + (d.length : Int) = c.size
  · simp only [show (d.length : Int) = c.size - c.sizeRead by omega, show c.sizeRead + (c.size - c.sizeRead) = c.size by omega, true_and]
  · simp only [h, show ¬(d.length : Int) = c.size - c.sizeRead by omega, false_and, if_false]
def ReadSteps (size : Int) (s : Chunk × U) (R : Res (Chunk × U) B) : Prop := ReadThen F size s R (Ret R)
theorem chunkRead_only : Only (ReadSteps F) (chunkRead F) := by intro a s R; rw [then_run]; exact read_iff F a s R _
/-- As long as bytes are left, at most 8192 of them are read; EOFError if none come. -/
def SkipLoopThen {β : Type} (n : Nat) (s : Chunk × U) (R : Res (Chunk × U) β) (k : Chunk × U → Prop) : Prop :=
  WhileThen R (fun (_ : Unit) s k => if s.1.size ≤ s.1.sizeRead then k (.inr ()) s else ReadThen F (min 8192 (s.1.size - s.1.sizeRead)) s R fun d s => if d.length = 0 then Err R eof s else k (.inl ()) s) (fun _ s => k s) n () s
theorem skipLoop_iff {β : Type} (n : Nat) (s : Chunk × U) (R : Res (Chunk × U) β) (k : Chunk × U → Prop) : SkipLoopThen F n s R k ↔ Then (skipLoop F n s) R fun _ s => k s := by
  unfold SkipLoopThen skipLoop
  refine (while_iff R (fun _ s k => ?_) _ n () s).symm
  ways [read_iff]
  by_cases h : s.1.size ≤ s.1.sizeRead
  · rw [if_pos h, if_neg (by omega)]
  · rw [if_neg h, if_pos (by omega)]
    exact then_congr fun d s => by cases d <;> simp
/-- ValueError for a closed chunk. With a place in the file, the file goes forward by what is left, and by one more for an odd size, and that is counted. If this raises OSError, or without a place, the
rest is read. -/
def SkipThen {β : Type} (n : Nat) (s : Chunk × U) (R : Res (Chunk × U) β) (k : Chunk × U → Prop) : Prop :=
  if s.1.closed = true then Err R closedErr s else
  (s.1.offset = none → SkipLoopThen F n s R k) ∧ ∀ p, s.1.offset = some p → ∀ m : Int, m = s.1.size - s.1.sizeRead + (if s.1.align = true ∧ s.1.size % 2 = 1 then 1 else 0) →
    Tries (F.seek (some m) 1 s.2) (fun _ u => k ({ s.1 with sizeRead := s.1.sizeRead + m }, u)) fun e u => if F.isOS e = true then SkipLoopThen F n (s.1, u) R k else Err R e (s.1, u)
theorem skip_iff {β : Type} (n : Nat) (s : Chunk × U) (R : Res (Chunk × U) β) (k : Chunk × U → Prop) : SkipThen F n s R k ↔ Then (chunkSkip F n s) R fun _ s => k s := by
  obtain ⟨c, u⟩ := s
  unfold SkipThen chunkSkip; dsimp only
  ways [skipLoop_iff]
  refine ite_iff Iff.rfl ?_
  cases h : c.offset with
  | none => simp
  | some p =>
    simp only [reduceCtorEq, false_implies, true_and, Option.some.injEq, forall_eq', forall_eq, Option.isSome_some, if_true, sub_try, tries_bind, tries_pure]
    have e : (if c.align = true ∧ c.size % 2 = 1 then c.size - c.sizeRead + 1 else c.size - c.sizeRead) = c.size - c.sizeRead + if c.align = true ∧ c.size % 2 = 1 then 1 else 0 := by split <;> omega
    rw [e]
    refine tries_congr (fun _ u => by simp) fun e u => ?_
    split <;> simp [sub_pure, Err, *]
def SkipSteps (n : Nat) (_ : Unit) (s : Chunk × U) (R : Res (Chunk × U) Unit) : Prop := SkipThen F n s R (Ret R ())
theorem chunkSkip_only (n : Nat) : Only (SkipSteps F n) fun _ => chunkSkip F n := by intro a s R; rw [then_run]; exact skip_iff F n s R _
/-- Nothing for a closed chunk. Else the rest is skipped, and the chunk is closed after that, also after an exception, which goes out. -/
def CloseSteps (n : Nat) (_ : Unit) (s : Chunk × U) (R : Res (Chunk × U) Unit) : Prop :=
  if s.1.closed = true then Ret R () s else ∃ R1 : Res (Chunk × U) Unit, SkipSteps F n () s R1 ∧ R = (R1.1, { R1.2.1 with closed := true }, R1.2.2)
theorem chunkClose_only (n : Nat) : Only (CloseSteps F n) fun _ => chunkClose F n := by
  intro a ⟨c, u⟩ R; rw [then_run]; unfold CloseSteps chunkClose; ways []
  cases h : c.closed with
  | true => simp
  | false =>
    simp only [Bool.false_eq_true, if_false, if_true, then_finally, set_iff]
    have key : ∀ R1, SkipSteps F n () (c, u) R1 ↔ R1 = chunkSkip F n (c, u) := chunkSkip_only F n () (c, u)
    generalize chunkSkip F n (c, u) = X at key ⊢
    obtain ⟨e | a, c', u'⟩ := X
    · rw [then_error]; exact ⟨fun ⟨R1, h1, h2⟩ => by rw [(key R1).1 h1] at h2; exact h2, fun h => ⟨_, (key _).2 rfl, h⟩⟩
    · rw [then_ok]; exact ⟨fun ⟨R1, h1, h2⟩ => by rw [(key R1).1 h1] at h2; exact h2, fun h => ⟨_, (key _).2 rfl, h⟩⟩
end

/-! ### `_byteswap` -/

/-- For whole words, each of `width` bytes, each word backwards; IndexError if the last word is not whole; ValueError for the width 0. -/
def SwapSpec (f : B → Nat → Py B) : Prop := ∀ width, (0 < width → ∀ ws : List B, (∀ w ∈ ws, w.length = width) → f ws.flatten width = .ok (ws.map List.reverse).flatten) ∧
  (∀ d, 0 < width → d.length % width ≠ 0 → f d width = .error (.indexError "bytearray index out of range")) ∧ ∀ d, width = 0 → f d width = .error (.valueError "range() arg 3 must not be zero")
theorem swapIn_ok (data : B) (width : Nat) : ∀ (v Z D E : List Nat), Z.length = v.length → v.length ≤ width → (∀ t, t < v.length → data[D.length + (width - v.length) + t]? = v[t]?) →
    swapIn data width D.length v.length (D ++ Z ++ E) = some (D ++ v.reverse ++ E)
  | [], Z, D, E, hz, _, _ => by simp at hz; subst hz; simp [swapIn]
  | x :: v, Z, D, E, hz, hw, hd => by
    rcases List.eq_nil_or_concat Z with rfl | ⟨Z', z, rfl⟩
    · simp at hz
    · rw [List.concat_eq_append] at hz ⊢
      simp only [List.length_append, List.length_cons, List.length_nil] at hz hw hd
      have h0 := hd 0 (by omega)
      simp only [Nat.add_zero, List.getElem?_cons_zero] at h0
      rw [List.length_cons, swapIn]
      simp only [h0, bind, Option.bind]
      have hi : D.length + width - 1 - (width - (v.length + 1)) = (D ++ Z').length := by simp; omega
      rw [hi, if_pos (by simp <;> omega)]
      have hs : (D ++ (Z' ++ [z]) ++ E).set (D ++ Z').length x = D ++ Z' ++ (x :: E) := by
        rw [show D ++ (Z' ++ [z]) ++ E = (D ++ Z') ++ (z :: E) by simp, List.set_append_right _ _ (Nat.le_refl _)]; simp
      rw [hs, swapIn_ok data width v Z' D (x :: E) (by omega) (by omega) fun t ht => by
        have := hd (t + 1) (by omega)
        rw [List.getElem?_cons_succ] at this; rw [← this]; congr 1; omega]
      simp
theorem swapIn_length (data : B) (width i : Nat) : ∀ n out r, swapIn data width i n out = some r → r.length = out.length
  | 0, out, r, h => by simp [swapIn] at h; rw [h]
  | n + 1, out, r, h => by
    unfold swapIn at h
    simp only [bind, Option.bind] at h
    split at h
    · simp at h
    · split at h
      · rw [swapIn_length data width i n _ r h, List.length_set]
      · simp at h
theorem swapOut_ok (data : B) (width : Nat) (hw : 0 < width) : ∀ (ws : List B) (pre D : List Nat) (n : Nat), data = pre ++ ws.flatten → D.length = pre.length → ws.length ≤ n → (∀ w ∈ ws, w.length = width) →
    swapOut data width n D.length (D ++ List.replicate ws.flatten.length 0) = some (D ++ (ws.map List.reverse).flatten)
  | [], pre, D, n, hd, hl, _, _ => by
    subst hd; cases n with
    | zero => simp [swapOut]
    | succ n => rw [swapOut, if_neg (by simp [hl])]; simp
  | w :: ws, pre, D, n, hd, hl, hn, hs => by
    cases n with
    | zero => simp at hn
    | succ n =>
      have h1 := hs w (by simp)
      rw [swapOut, if_pos (by subst hd; simp; omega)]
      have hz : D ++ List.replicate (w :: ws).flatten.length 0 = D ++ List.replicate w.length 0 ++ List.replicate ws.flatten.length 0 := by
        rw [List.flatten_cons, List.length_append, List.append_assoc, List.replicate_append_replicate]
      have := swapIn_ok data width w (List.replicate w.length 0) D (List.replicate ws.flatten.length 0) (by simp) (by omega) fun t ht => by
        subst hd; rw [h1, Nat.sub_self, Nat.add_zero, hl, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.flatten_cons, List.getElem?_append_left ht]
      rw [h1] at this; rw [hz, h1, this]
      simp only [bind, Option.bind]
      have hl2 : D.length + width = (D ++ w.reverse).length := by simp [h1]
      rw [hl2, swapOut_ok data width hw ws (pre ++ w) (D ++ w.reverse) n (by rw [hd]; simp) (by simp [hl]) (by simpa using hn) fun x hx => hs x (by simp [hx])]
      simp
theorem swapOut_bad (data : B) (width : Nat) (hw : 0 < width) : ∀ (n i : Nat) (out : List Nat), out.length = data.length → i ≤ data.length → data.length - i ≤ n → (data.length - i) % width ≠ 0 → swapOut data width n i out = none
  | 0, i, out, _, h1, h2, h3 => by rw [show data.length - i = 0 by omega] at h3; simp at h3
  | n + 1, i, out, h0, h1, h2, h3 => by
    have hi : i < data.length := by
      by_cases h : i < data.length
      · exact h
      · rw [show data.length - i = 0 by omega] at h3; simp at h3
    rw [swapOut, if_pos hi]
    simp only [bind, Option.bind]
    cases h : swapIn data width i width out with
    | none => rfl
    | some r =>
      dsimp only
      by_cases hr : data.length - i < width
      · exfalso
        obtain ⟨m, rfl⟩ : ∃ m, width = m + 1 := ⟨width - 1, by omega⟩
        rw [swapIn] at h
        simp only [Nat.sub_self, Nat.add_zero, List.getElem?_eq_getElem hi, bind, Option.bind] at h
        rw [if_neg (by omega)] at h; simp at h
      · refine swapOut_bad data width hw n (i + width) r ((swapIn_length _ _ _ _ _ _ h).trans h0) (by omega) (by omega) ?_
        rwa [show data.length - i = data.length - (i + width) + width by omega, Nat.add_mod_right] at h3
theorem swap_proven : SwapSpec byteswap := by
  intro width
  refine ⟨fun hw ws h => ?_, fun d hw h => ?_, fun d h => ?_⟩
  · have hl : ws.length ≤ ws.flatten.length := by
      revert h; induction ws with
      | nil => simp
      | cons w ws ih =>
        intro h
        have h1 := h w (by simp); have h2 := ih fun x hx => h x (by simp [hx])
        rw [List.flatten_cons, List.length_append, List.length_cons]; omega
    have := swapOut_ok ws.flatten width hw ws [] [] ws.flatten.length rfl rfl hl h
    unfold byteswap; rw [if_neg (by omega)]
    simp only [List.length_nil, List.nil_append] at this
    rw [this]
  · unfold byteswap; rw [if_neg (by omega), swapOut_bad d width hw d.length 0 _ (by simp) (by omega) (by omega) (by simpa using h)]
  · subst h; rfl
end PyLean.TextLibs.Wv
