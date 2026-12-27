import PyLean.TextLibs.Wv.Law

/-! Which exceptions `wave.open` can raise for any file, what happens at the limits of the 32-bit fields, and four refuted statements. -/

namespace PyLean.TextLibs.Wv

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Tb

/-- From a state with `I`, `m` ends in one with `I`, and each exception of it has `P`. -/
def Tr {U α : Type} (I : U → Prop) (P : PyExc → Prop) (m : M U α) : Prop := ∀ s, I s → I (m s).2 ∧ ∀ e, (m s).1 = .error e → P e
section
variable {U α β γ : Type} {I : U → Prop} {P : PyExc → Prop}
theorem tr_bind {m : M U α} {f : α → M U β} (h : Tr I P m) (h' : ∀ a, Tr I P (f a)) : Tr I P (m >>= f) := by
  intro s hs
  have := h s hs
  rw [bind_run]
  rcases hm : m s with ⟨e | a, s'⟩ <;> rw [hm] at this
  · exact ⟨this.1, fun e' he => by cases he; exact this.2 e rfl⟩
  · exact h' a s' this.1
theorem tr_pure (a : α) : Tr I P (pure a) := fun s hs => ⟨hs, fun e he => by cases he⟩
theorem tr_raise {e : PyExc} (h : P e) : Tr (α := α) I P (raise e) := fun s hs => ⟨hs, fun e' he => by cases he; exact h⟩
theorem tr_ite {p : Prop} [Decidable p] {a b : M U α} (h : p → Tr I P a) (h' : ¬p → Tr I P b) : Tr I P (if p then a else b) := by
  by_cases hp : p
  · rw [if_pos hp]; exact h hp
  · rw [if_neg hp]; exact h' hp
theorem tr_try {m : M U α} {f : PyExc → Option (M U α)} {P' : PyExc → Prop} (h : Tr I P' m) (hs : ∀ e k, P' e → f e = some k → Tr I P k) (hn : ∀ e, P' e → f e = none → P e) : Tr I P (tryX m f) := by
  intro s hI
  have := h s hI
  rcases hm : m s with ⟨e | a, s'⟩ <;> rw [hm] at this
  · cases hf : f e with
    | none =>
      have e1 : tryX m f s = (.error e, s') := by unfold tryX; rw [hm]; simp only [hf]
      rw [e1]; exact ⟨this.1, fun e' he => by cases he; exact hn e (this.2 e rfl) hf⟩
    | some k => rw [try_err hm hf]; exact hs e k (this.2 e rfl) hf s' this.1
  · rw [try_ok hm]; exact ⟨this.1, fun e he => by cases he⟩
theorem tr_while {body : β → M U (β ⊕ γ)} (hf : P .modelFuel) (h : ∀ b, Tr I P (body b)) : ∀ n b, Tr I P (whileX body n b)
  | 0, _ => tr_raise hf
  | n + 1, b => tr_bind (h b) fun x => by cases x with
    | inl b => exact tr_while hf h n b
    | inr c => exact tr_pure c
theorem tr_mono {P' : PyExc → Prop} {m : M U α} (h : Tr I P m) (hp : ∀ e, P e → P' e) : Tr I P' m := fun s hs => ⟨(h s hs).1, fun e he => hp e ((h s hs).2 e he)⟩
/-- The chunk is open. -/
def Op (I : U → Prop) (s : Chunk × U) : Prop := s.1.closed = false ∧ I s.2
theorem tr_low {m : M U α} (h : Tr I P m) : Tr (Op I) P (low m) := fun s hs => ⟨⟨hs.1, (h s.2 hs.2).1⟩, (h s.2 hs.2).2⟩
theorem tr_set {f : Chunk → Chunk} (h : ∀ c, c.closed = false → (f c).closed = false) : Tr (Op I) P (set_ f) := fun s hs => ⟨⟨h _ hs.1, hs.2⟩, fun e he => by cases he⟩
theorem tr_within {m : M (Chunk × U) α} {c : Chunk} (hc : c.closed = false) (h : Tr (Op I) P m) : Tr (fun u => I u) P (within c m) := by
  intro u hu
  have := h (c, u) ⟨hc, hu⟩
  unfold within
  generalize m (c, u) = X at this
  obtain ⟨e | a, d, v⟩ := X
  · exact ⟨this.1.2, fun e' he => by cases he; exact this.2 e rfl⟩
  · exact ⟨this.1.2, fun e' he => by cases he⟩
/-- The first line of the methods of a chunk -/
theorem tr_open {f : Chunk → M (Chunk × U) α} (h : ∀ c, Tr (Op I) P (f c)) : Tr (Op I) P (do let c ← self_; if c.closed = true then raise closedErr else f c) := by
  intro s hs
  rw [bind_run, self_run]; dsimp only
  rw [if_neg (by rw [hs.1]; simp)]
  exact h s.1 s hs
/-- `P` is so for every exception that a step of the file raises, and for what the module raises itself. -/
structure Outside (F : In U) (I : U → Prop) (P : PyExc → Prop) : Prop where
  read : ∀ n, Tr I P (F.read n)
  tell : Tr I (fun e => P e ∨ F.isAttr e = true ∨ F.isOS e = true) F.tell
  seek : ∀ (p w : Int), Tr I (fun e => P e ∨ F.isOS e = true) (F.seek (some p) w)
  err : ∀ m, P (werr m)
  eof : P eof
  run : P (.named "RuntimeError" "")
  fuel : P .modelFuel
variable {F : In U}
theorem tr_need (h : Outside F I P) (n : Nat) {read : M U B} (hr : Tr I P read) : Tr I P (need F n read) :=
  tr_bind (tr_try hr (fun e k hp hk => by split at hk <;> cases hk; exact tr_raise h.eof) (fun e he _ => he)) fun d => tr_ite (fun _ => tr_raise h.eof) fun _ => tr_pure d
theorem tr_chunkInit (h : Outside F I P) (a b c : Bool) : Tr I P (chunkInit F a b c) :=
  tr_bind (h.read 4) fun name => tr_ite (fun _ => tr_raise h.eof) fun _ => tr_bind (tr_need h 4 (h.read 4)) fun d =>
    tr_bind (tr_try (tr_bind h.tell fun p => tr_pure _) (fun e k hp hk => by split at hk <;> cases hk; exact tr_pure _) (fun e he hn => he.resolve_right fun hc => by rw [if_pos hc] at hn; cases hn)) fun o => tr_pure _
theorem bind_ok {m : M U α} {f : α → M U β} {s s2 : U} {b : β} (h : (m >>= f) s = (.ok b, s2)) : ∃ a s1, m s = (.ok a, s1) ∧ f a s1 = (.ok b, s2) := by
  rw [bind_run] at h
  rcases hm : m s with ⟨e | a, s1⟩ <;> rw [hm] at h
  · cases h
  · exact ⟨a, s1, rfl, h⟩
/-- A chunk made by `_Chunk` is open. -/
theorem init_open (F : In U) (a b c : Bool) (u u' : U) (x : Chunk) (h : chunkInit F a b c u = (.ok x, u')) : x.closed = false := by
  unfold chunkInit at h
  obtain ⟨nm, u1, _, h⟩ := bind_ok h
  by_cases hl : nm.length < 4
  · rw [if_pos hl] at h; cases h
  rw [if_neg hl] at h
  obtain ⟨d, u2, _, h⟩ := bind_ok h
  obtain ⟨o, u3, _, h⟩ := bind_ok h
  cases h; rfl
theorem tr_chunkRead (h : Outside F I P) (n : Int) : Tr (Op I) P (chunkRead F n) := by
  unfold chunkRead
  refine tr_open fun c => tr_ite (fun _ => tr_pure _) fun _ => tr_bind (tr_low (h.read _)) fun d => tr_bind (tr_set fun _ h => h) fun _ => ?_
  refine tr_bind (fun s hs => ⟨hs, fun e he => by cases he⟩) fun c => tr_ite (fun _ => tr_bind (tr_low (h.read 1)) fun _ => tr_bind (tr_set fun _ h => h) fun _ => tr_pure _) fun _ => tr_pure _
theorem tr_chunkSeek (h : Outside F I P) (p w : Int) : Tr (Op I) (fun e => P e ∨ F.isOS e = true) (chunkSeek F p w) := by
  unfold chunkSeek
  refine tr_open fun c => ?_
  cases c.offset with
  | none => exact tr_raise (.inr F.os_os)
  | some o => exact tr_ite (fun _ => tr_raise (.inl h.run)) fun _ => tr_bind (tr_low (h.seek _ _)) fun _ => tr_set fun _ h => h
theorem tr_chunkTell {P : PyExc → Prop} : Tr (Op I) P (chunkTell (U := U)) := by unfold chunkTell; exact tr_open fun c => tr_pure _
theorem tr_chunkSkip (h : Outside F I P) (n : Nat) : Tr (Op I) P (chunkSkip F n) := by
  have loop : Tr (Op I) P (skipLoop F n) := by
    unfold skipLoop
    refine tr_while h.fuel (fun _ => tr_bind (fun s hs => ⟨hs, fun e he => by cases he⟩) fun c => tr_ite (fun _ => tr_bind (tr_chunkRead h _) fun d => tr_ite (fun _ => tr_raise h.eof) fun _ => tr_pure _) fun _ => tr_pure _) n ()
  unfold chunkSkip
  refine tr_open fun c => tr_ite (fun _ => tr_bind (tr_low (tr_try (tr_bind (h.seek _ _) fun _ => tr_pure _) (fun e k hp hk => by split at hk <;> cases hk; exact tr_pure _) fun e he hn => ?_)) fun d => tr_ite (fun _ => tr_set fun _ h => h) fun _ => loop) fun _ => loop
  exact he.resolve_right fun hc => by rw [if_pos hc] at hn; cases hn
/-- A chunk is a file with the same exceptions, and RuntimeError. -/
theorem chunk_outside (h : Outside F I P) : Outside (Chunk.asIn F) (Op I) P where
  read := tr_chunkRead h
  tell := tr_chunkTell
  seek p w := tr_chunkSeek h p w
  err := h.err
  eof := h.eof
  run := h.run
  fuel := h.fuel
theorem tr_readFmt (h : Outside F I P) : Tr I P (readFmt F) := by
  have rest : ∀ d w, Tr I P (readFmt.rest (U := U) d w) := fun d w => tr_ite (fun _ => tr_raise (h.err _)) fun _ => tr_ite (fun _ => tr_raise (h.err _)) fun _ => tr_pure _
  exact tr_bind (tr_need h 14 (h.read 14)) fun d => tr_ite (fun _ => tr_raise (h.err _)) fun _ => tr_bind (tr_need h 2 (h.read 2)) fun w =>
    tr_ite (fun _ => tr_bind (tr_need h 8 (h.read 8)) fun _ => tr_bind (tr_need h 16 (h.read 16)) fun sub => tr_ite (fun _ => tr_raise (h.err _)) fun _ => rest d w) fun _ => rest d w
/-- A step that gives an open chunk, and what follows it -/
theorem tr_bind_open {m : M U Chunk} {f : Chunk → M U β} (h : Tr I P m) (ho : ∀ u u' x, m u = (.ok x, u') → x.closed = false) (h' : ∀ c, c.closed = false → Tr I P (f c)) : Tr I P (m >>= f) := by
  intro s hs
  have := h s hs
  rw [bind_run]
  rcases hm : m s with ⟨e | a, s'⟩ <;> rw [hm] at this
  · exact ⟨this.1, fun e' he => by cases he; exact this.2 e rfl⟩
  · exact h' a (ho s s' a hm) s' this.1
/-- `_read_fmt_chunk` leaves the chunk open. -/
theorem within_open {m : M (Chunk × U) α} {c : Chunk} (hc : c.closed = false) {P' : PyExc → Prop} (h : Tr (Op fun _ => True) P' m) (u u' : U) (x : α × Chunk) (hx : within c m u = (.ok x, u')) : x.2.closed = false := by
  have := (h (c, u) ⟨hc, trivial⟩).1.1
  unfold within at hx
  generalize m (c, u) = X at this hx
  obtain ⟨e | a, d, v⟩ := X
  · cases hx
  · cases hx; exact this
theorem all_outside (F : In U) : Outside F (fun _ => True) (fun _ => True) :=
  ⟨fun _ _ _ => ⟨trivial, fun _ _ => trivial⟩, fun _ _ => ⟨trivial, fun _ _ => .inl trivial⟩, fun _ _ _ _ => ⟨trivial, fun _ _ => .inl trivial⟩, fun _ => trivial, trivial, trivial, trivial⟩
theorem tr_initPass (h : Outside F I P) (n : Nat) (fmt : Option Fmt) : Tr I P (initPass n F fmt) := by
  intro s hs
  unfold initPass
  have t1 : Tr I P (tryX (do return some (← chunkInit F true false false)) fun e => if F.isEOF e = true then some (pure none) else none) :=
    tr_try (tr_bind (tr_chunkInit h _ _ _) fun c => tr_pure _) (fun e k hp hk => by split at hk <;> cases hk; exact tr_pure _) fun e he _ => he
  have := t1 s hs
  rw [bind_run]
  rcases hm : tryX (do return some (← chunkInit F true false false)) (fun e => if F.isEOF e = true then some (pure none) else none) s with ⟨e | o, s'⟩ <;> rw [hm] at this
  · exact ⟨this.1, fun e' he => by cases he; exact this.2 e rfl⟩
  dsimp only
  cases o with
  | none => exact tr_pure _ s' this.1
  | some c =>
    have hc : c.closed = false := by
      rcases hi : chunkInit F true false false s with ⟨e | x, s1⟩
      · have e1 : (do return some (← chunkInit F true false false) : M U (Option Chunk)) s = (.error e, s1) := by rw [bind_run, hi]
        cases he : F.isEOF e with
        | true => rw [try_err (k := pure none) e1 (by simp [he])] at hm; cases hm
        | false => unfold tryX at hm; rw [e1] at hm; simp [he] at hm
      · rw [try_ok (a := some x) (v := s1) (by rw [bind_run, hi]; rfl)] at hm
        cases hm; exact init_open F _ _ _ _ _ _ hi
    refine tr_ite (I := I) (P := P) (fun _ => ?_) (fun _ => tr_ite (fun _ => tr_ite (fun _ => tr_raise (h.err _)) fun _ => tr_pure _) fun _ => ?_) s' this.1
    · intro u hu
      have t2 := tr_within hc (tr_readFmt (chunk_outside h)) u hu
      rw [bind_run]
      rcases hw : within c (readFmt (Chunk.asIn F)) u with ⟨e | ⟨f, d⟩, v⟩ <;> rw [hw] at t2
      · exact ⟨t2.1, fun e' he => by cases he; exact t2.2 e rfl⟩
      · have hd := within_open hc (tr_readFmt (chunk_outside (all_outside F))) u v _ hw
        exact tr_bind (tr_within hd (tr_chunkSkip h n)) (fun _ => tr_pure _) v t2.1
    · exact tr_bind (tr_within hc (tr_chunkSkip h n)) fun _ => tr_pure _
theorem tr_readInit (h : Outside F I P) (n : Nat) : Tr I P (readInit n F) := by
  unfold readInit
  refine tr_bind_open (tr_chunkInit h _ _ _) (fun u u' x => init_open F _ _ _ u u' x) fun riff hr => tr_ite (fun _ => tr_raise (h.err _)) fun _ => ?_
  refine tr_bind (tr_within hr (tr_bind (tr_chunkRead h 4) fun w => tr_ite (fun _ => tr_raise (h.err _)) fun _ => tr_while h.fuel (fun b => tr_initPass (chunk_outside h) n b) n none)) fun x => ?_
  obtain ⟨⟨f, c⟩, r⟩ := x
  cases f <;> cases c <;> first | exact tr_raise (h.err _) | exact tr_pure _
end
/-- An exception of `wave.open(f, 'rb')`, for an open file `f` and whatever is in it, is `wave.Error`, EOFError without a text, RuntimeError without a text, or one that a step of the file has raised, and then not
one that `except AttributeError` or `except OSError` takes if `tell` has raised it, nor one that `except OSError` takes if `seek` has. (`modelFuel` stands for a loop that goes on for more than `n` passes.) -/
def LeakLaw : Prop := ∀ (U : Type) (F : Fl U) (n : Nat) (P : PyExc → Prop), (∀ u k e, (F.read k u).1 = .error e → P e) → (∀ u e, (F.tell u).1 = .error e → P e ∨ F.isAttr e = true ∨ F.isOS e = true) →
  (∀ u p w e, (F.seek (some p) w u).1 = .error e → P e ∨ F.isOS e = true) →
  ∀ u e, (readNew n F false u).1 = .error e → P e ∨ (∃ m, e = werr m) ∨ e = eof ∨ e = .named "RuntimeError" "" ∨ e = .modelFuel
theorem leak_law : LeakLaw := by
  intro U F n P h1 h2 h3 u e he
  let Q : PyExc → Prop := fun e => P e ∨ (∃ m, e = werr m) ∨ e = eof ∨ e = .named "RuntimeError" "" ∨ e = .modelFuel
  have o : Outside F.toIn (fun _ => True) Q :=
    ⟨fun k s _ => ⟨trivial, fun e he => .inl (h1 s k e he)⟩, fun s _ => ⟨trivial, fun e he => (h2 s e he).imp .inl id⟩, fun p w s _ => ⟨trivial, fun e he => (h3 s p w e he).imp .inl id⟩,
      fun m => .inr (.inl ⟨m, rfl⟩), .inr (.inr (.inl rfl)), .inr (.inr (.inr (.inl rfl))), .inr (.inr (.inr (.inr rfl)))⟩
  have t : Tr (fun _ => True) Q (readNew n F false) := by
    unfold readNew orClose
    simp only [Bool.false_eq_true, if_false]
    exact tr_try (tr_bind (tr_readInit o n) fun r => tr_pure _) (fun e k hp hk => by cases hk; exact tr_raise hp) fun e he _ => he
  exact (t u trivial).2 e he

/-! ### The 32-bit fields -/

theorem pack_big (o : Int) (l : List Fld) (h : ¬(0 ≤ o ∧ o < 2 ^ 32)) : pack (.L o :: l) = .error (.named "error" "'L' format requires 0 <= number <= 4294967295") := by
  have : (Fld.L o).pack = .error (.named "error" "'L' format requires 0 <= number <= 4294967295") := if_neg h
  rw [pack, this]; rfl
theorem puts_err {U β : Type} (F : Fl U) (l : List Fld) (s : Wr × U) {e : PyExc} (h : pack l = .error e) (R : Res (Wr × U) β) (k : Wr × U → Prop) : Puts F l s R k = (R = (.error e, s)) := by
  unfold Puts; rw [h]; rfl
/-- If the size of the first header does not fit into 32 bits, the first call that writes the header raises struct.error, and the file has got RIFF and nothing else. -/
def LimitLaw : Prop := ∀ (can : Bool) (f c r k n0 init : Nat) (pre : B) (s : Wr × Mem), Good f c r k → Fresh f c r k n0 pre s → ¬Fits f (firstN n0 (c * k) init * (c * k)) →
  ∃ w, ensureHeader (mem can) init s = (.error (.named "error" "'L' format requires 0 <= number <= 4294967295"), w, atEnd (pre ++ cs "RIFF")) ∧ w.header = false
theorem limit_law : LimitLaw := by
  intro can f c r k n0 init pre s g h hf
  rw [ensure_first can g h]
  obtain ⟨w, m⟩ := s
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h8', h9⟩ := h
  dsimp only at h1 h2 h3 h4 h5 h6 h7 h8 h8' h9
  subst h9
  have hck := g.pos
  have hck' : (c : Int) * k ≠ 0 := by exact_mod_cast hck
  generalize hN : firstN n0 (c * k) init = N at hf
  have hNi : (if w.nframes = 0 then (init : Int).fdiv (w.nch * w.width) else w.nframes) = N := by
    rw [h7, h4, h5, ← hN]; unfold firstN
    by_cases hz : n0 = 0
    · simp only [hz, if_true]; rw [← Int.natCast_mul, Int.fdiv_eq_ediv_of_nonneg _ (by omega)]; rfl
    · rw [if_neg (by omega), if_neg hz]
  have hs : (N : Int) * w.nch * w.width = ((N * (c * k) : Nat) : Int) := by rw [h4, h5]; push_cast; rw [Int.mul_assoc]
  generalize N * (c * k) = D at hf hs
  have run := (writeHeader_only (mem can) init (w, atEnd pre) _).2 rfl
  generalize writeHeader (mem can) init (w, atEnd pre) = R at run ⊢
  unfold HeaderSteps HeaderThen at run
  simp only [h1, h2, Bool.false_eq_true, if_false] at run
  rw [sub_ok (write_end _ _ _)] at run
  rw [if_neg (by rw [h4, h5]; exact fun h => hck' h.2)] at run
  simp only [hNi, hs] at run
  rw [place_end] at run
  have h3' : (w.format = 3) = (f = 3) := by rw [h3]; exact propext (by omega)
  rw [puts_err _ _ _ (pack_big _ _ (by
    unfold Fits at hf
    simp only [h3', decide_eq_true_eq]
    by_cases h33 : f = 3
    · rw [if_pos h33] at hf ⊢; omega
    · rw [if_neg h33] at hf ⊢; omega))] at run
  subst run
  exact ⟨_, rfl, rfl⟩

/-! ### Refuted -/

/-- "Note that it is invalid to set any parameters after calling writeframes() or writeframesraw(), and any attempt to do so will raise wave.Error." -/
def NoChangeAfterWrite : Prop := ∀ (can x : Bool) (b : B) (s s' : Wr × Mem) (n : Int), wr1 can (x, b) s = (.ok (), s') → ∃ m, (setnchannels n s').1 = .error (werr m)
/-- Two bytes a sample, one channel, 8000 frames a second -/
def wEx : Wr × Mem := ({ nch := 1, width := 2, rate := 8000, comptype := some (cs "NONE"), compname := some (cs "x") }, ⟨[], 0⟩)
theorem noChange_refuted : ¬NoChangeAfterWrite := by
  intro h
  obtain ⟨m, hm⟩ := h true true [] wEx (wr1 true (true, []) wEx).2 2 (Prod.ext (by decide +kernel) rfl)
  have : (setnchannels 2 (wr1 true (true, []) wEx).2).1 = .ok () := by decide +kernel
  rw [this] at hm; cases hm
/-- Parameters that a new object takes are taken by one that has other parameters, as long as no audio is written. -/
def ParamsFree : Prop := ∀ (p : PArg) (s : Wr × Mem), s.1.dataW = 0 → (setparams p (({} : Wr), s.2)).1 = .ok () → (setparams p s).1 = .ok ()
theorem paramsFree_refuted : ¬ParamsFree := by
  intro h
  have := h (.seven ⟨1, 4, 8000, 0, cs "NONE", cs "x"⟩ 3) wEx rfl (by decide +kernel)
  revert this; decide +kernel
/-- `getparams` raises nothing but `wave.Error`. -/
def ParamsError : Prop := ∀ (s : Wr × Mem) (e : PyExc), (wGetparams s).1 = .error e → e.className = "Error"
theorem paramsError_refuted : ¬ParamsError := by
  intro h
  have := h ({ nch := 1, width := 2, rate := 8000 }, ⟨[], 0⟩) (noAttr "_comptype") (by decide +kernel)
  revert this; decide
/-- `wave.open` of any bytes gives an object, or raises `wave.Error` or, for a file that ends too early, EOFError. -/
def OnlyWaveError : Prop := ∀ (d : B) (n : Nat) (e : PyExc), d.length < n → (readNew n (mem true) false ⟨d, 0⟩).1 = .error e → e.className = "Error" ∨ e = eof
/-- A chunk LIST that says it has 100 bytes in a RIFF chunk of 36 -/
def badFile : B := cs "RIFF" ++ le 4 36 ++ cs "WAVE" ++ cs "fmt " ++ le 4 16 ++ [1, 0, 1, 0, 64, 31, 0, 0, 64, 31, 0, 0, 1, 0, 8, 0] ++ cs "LIST" ++ le 4 100
theorem onlyWaveError_refuted : ¬OnlyWaveError := by
  intro h
  have := h badFile 99 (.named "RuntimeError" "") (by decide) (by decide +kernel)
  revert this; decide
end PyLean.TextLibs.Wv
