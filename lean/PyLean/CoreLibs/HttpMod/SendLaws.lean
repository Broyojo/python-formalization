import PyLean.CoreLibs.HttpMod.LengthLaws

/-! What a request writes: a head that can be read in one way only, and a body in chunks that is one by the grammar of the RFC. -/

namespace PyLean.CoreLibs.HttpMod

open PyLean PyLean.CoreLibs.Cli
set_option linter.unusedSectionVars false

/-! ### Numbers to the base 16 -/

def hexDigit (d : Nat) : Nat := (Nat.digitChar d).toUpper.toNat
def isHexUp (c : Nat) : Prop := (48 ≤ c ∧ c ≤ 57) ∨ (65 ≤ c ∧ c ≤ 70)
theorem hexDigit_ok : ∀ d < 16, isHexUp (hexDigit d) ∧ digitVal (hexDigit d) = d := by unfold isHexUp; decide +kernel
theorem hexText_eq (n : Nat) : hexText n = if n < 16 then [hexDigit n] else hexText (n / 16) ++ [hexDigit (n % 16)] := by
  unfold hexText; rw [Nat.toDigits_eq_if (by decide)]; split <;> simp [hexDigit]
theorem hexText_ne (n : Nat) : hexText n ≠ [] := by rw [hexText_eq]; split <;> simp
theorem hexText_up (n : Nat) : ∀ c ∈ hexText n, isHexUp c := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    rw [hexText_eq]; split
    · rename_i h; simpa using (hexDigit_ok n h).1
    · intro c hc
      rcases List.mem_append.1 hc with h | h
      · exact ih (n / 16) (by omega) c h
      · rw [List.mem_singleton.1 h]; exact (hexDigit_ok _ (Nat.mod_lt _ (by decide))).1
theorem hexText_val (n : Nat) : (hexText n).foldl (fun a c => a * 16 + digitVal c) 0 = n := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    rw [hexText_eq]; split
    · rename_i h; simp [(hexDigit_ok n h).2]
    · rw [List.foldl_append, ih (n / 16) (by omega)]
      simp only [List.foldl_cons, List.foldl_nil, (hexDigit_ok _ (Nat.mod_lt n (by decide : 0 < 16))).2]; omega
theorem digits_up : ∀ (l : PStr) (b : Bool) (n : Nat), (∀ c ∈ l, isHexUp c) → (l ≠ [] ∨ b = true) → digits 16 b n l = some (l.foldl (fun a c => a * 16 + digitVal c) n)
  | [], b, n, _, h => by simp at h; simp [digits, h]
  | c :: l, b, n, h, _ => by
    have hc := h c (by simp)
    unfold isHexUp at hc
    have h1 : c ≠ 95 := by omega
    have h2 : digitVal c < 16 := by
      unfold digitVal; rcases hc with x | x
      · rw [if_pos x]; omega
      · rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]; omega
    unfold digits; rw [if_neg h1, if_pos h2, digits_up l true _ (fun c' h' => h c' (by simp [h'])) (.inr rfl)]; rfl
theorem strip_line {l : PStr} (h : ∀ c ∈ l, asciiWs c = false) (h0 : l ≠ []) : stripBy asciiWs (l ++ [13, 10]) = l := by
  have key : ∀ r : PStr, (∀ c ∈ r, asciiWs c = false) → r ≠ [] → ∀ t, (r ++ t).dropWhile asciiWs = r ++ t := by
    intro r hr h0 t
    cases r with
    | nil => exact absurd rfl h0
    | cons c r => rw [List.cons_append, List.dropWhile_cons_of_neg (by simp [hr c (by simp)])]
  unfold stripBy; rw [key l h h0, List.reverse_append]
  have : ([13, 10] : PStr).reverse = [10, 13] := rfl
  rw [this]
  show (((10 :: 13 :: l.reverse).dropWhile asciiWs)).reverse = l
  rw [List.dropWhile_cons_of_pos (by decide), List.dropWhile_cons_of_pos (by decide)]
  have := key l.reverse (fun c hc => h c (by simpa using hc)) (by simpa using h0) []
  rw [List.append_nil] at this; rw [this, List.reverse_reverse]
/-- The line that a chunk of `n` bytes begins with is read back as `n`. -/
theorem size_line (n : Nat) : sizeOf (hexText n ++ [13, 10]) = some (n : Int) := by
  have up := hexText_up n
  have h59 : (hexText n ++ [13, 10]).takeWhile (· ≠ 59) = hexText n ++ [13, 10] := by
    rw [List.takeWhile_append_of_pos]
    · rfl
    · intro c hc; have := up c hc; unfold isHexUp at this; simp; omega
  unfold sizeOf; rw [h59]; unfold intOf
  rw [strip_line (fun c hc => by have := up c hc; unfold isHexUp at this; simp [asciiWs]; omega) (hexText_ne n)]
  dsimp only
  have sg : signOf (hexText n) = (false, hexText n) := by
    unfold signOf; split
    · rename_i l h; have := up 43 (by rw [h]; simp); unfold isHexUp at this; omega
    · rename_i l h; have := up 45 (by rw [h]; simp); unfold isHexUp at this; omega
    · rfl
  rw [sg]; dsimp only
  have np : noPrefix 16 (hexText n) = hexText n := by
    unfold noPrefix; split
    · rename_i x l h
      have := up x (by rw [h]; simp); unfold isHexUp at this
      rw [if_neg (by omega)]
    · rfl
  rw [np, if_neg (by simp), digits_up _ _ _ up (.inl (hexText_ne n)), hexText_val]; rfl

/-! ### The body in chunks -/

/-- One item as a chunk: nothing for an empty one. -/
def chunkOf (b : Bytes) : Bytes := if b = [] then [] else hexText b.length ++ [13, 10] ++ b ++ [13, 10]
/-- The chunks of the items and the last chunk are a body by the grammar, for a reader that takes lines of `m` bytes. -/
theorem chunks_enc (m h : Nat) (hm : 3 ≤ m) : ∀ items : List Bytes, (∀ b ∈ items, (hexText b.length).length + 2 ≤ m) → Enc m h ((items.map chunkOf).flatten ++ cs "0\r\n\r\n") items.flatten []
  | [], _ => by
    have := Enc.last (m := m) (h := h) (cs "0\r\n") [] [] ⟨⟨[48, 13], by decide, by decide⟩, by simpa [cs] using hm⟩ (by decide +kernel) (by simp) (by simp)
    simpa [cs] using this
  | b :: l, hl => by
    have ih := chunks_enc m h hm l fun c hc => hl c (by simp [hc])
    by_cases hb : b = []
    · subst hb; simpa [chunkOf] using ih
    · have := Enc.chunk (m := m) (h := h) (hexText b.length ++ [13, 10]) b [13, 10] _ _ _ ⟨⟨hexText b.length ++ [13], by simp, by
        intro x; rcases List.mem_append.1 x with x | x
        · have := hexText_up _ _ x; unfold isHexUp at this; omega
        · simp at x⟩, by simpa using hl b (by simp)⟩ (size_line _) hb rfl ih
      simpa [chunkOf, hb, List.append_assoc] using this

/-- A connection to a socket `u` that takes all it is given: `out` is what it has got. `items` are the items that the iterator `it` of a body will give, which are bytes. -/
structure Sink {ω U : Type} (W : World ω U) (u it : U) (out : ω → Bytes) (items : ω → List Bytes) : Prop where
  send : ∀ (b : Bytes) (e : ω), ∃ e', W.sendall u (.bytes b) e = (.ok (), e') ∧ out e' = out e ++ b ∧ items e' = items e
  audit : ∀ (v : V U) (e : ω), ∃ e', W.auditSend v e = (.ok (), e') ∧ out e' = out e ∧ items e' = items e
  next : ∀ e : ω, ∃ e', W.next it e = (.ok ((items e).head?.map V.bytes), e') ∧ out e' = out e ∧ items e' = (items e).tail
section
variable {ω U α : Type} {W : World ω U} {u it : U} {out : ω → Bytes} {items : ω → List Bytes}
theorem ev_call {σ : Type} [HasExt σ ω] {f : Op ω U α} {s : σ} {a : α} {e : ω} (h : f (HasExt.ext s) = (.ok a, e)) : (call f : XM (Exc U) σ α) s = (.ok a, HasExt.setExt e s) := by unfold call; rw [h]
theorem sendBytes_ev (S : Sink W u it out items) {s : CS ω U} (hu : s.c.sock = some u) (hd : ¬ s.c.debug > 0) (b : Bytes) :
    ∃ e, sendC W (.bytes b) s = (.ok (), { s with ext := e }) ∧ out e = out s.ext ++ b ∧ items e = items s.ext := by
  obtain ⟨e1, g1, g2, g3⟩ := S.audit (.bytes b) s.ext
  obtain ⟨e2, k1, k2, k3⟩ := S.send b e1
  refine ⟨e2, ?_, by rw [k2, g2], by rw [k3, g3]⟩
  unfold sendC send; rw [bind_run]; dsimp only [getH]
  rw [if_neg (by simp [hu]), bind_run]; dsimp only [getH]
  rw [if_neg hd, if_neg (by simp [V.hasRead]), ev_bind (ev_call (s := s) g1)]
  refine ev_try ?_
  unfold onSock; rw [bind_run]; dsimp only [getH]
  show (match s.c.sock with | some u => call (W.sendall u (.bytes b)) | none => errH "AttributeError" (cs "'NoneType' object has no attribute '" ++ cs "sendall" ++ cs "'") : C ω U Unit) { s with ext := e1 } = _
  rw [hu]; exact ev_call (s := ({ s with ext := e1 } : CS ω U)) k1
theorem chunk_ev (S : Sink W u it out items) {s : CS ω U} (hu : s.c.sock = some u) (hd : ¬ s.c.debug > 0) (hv : s.c.vsn = 11) (b : Bytes) :
    ∃ e, sendChunk W true (.bytes b) s = (.ok (), { s with ext := e }) ∧ out e = out s.ext ++ chunkOf b ∧ items e = items s.ext := by
  unfold sendChunk chunkOf
  by_cases hb : b = []
  · refine ⟨s.ext, ?_, by simp [hb], rfl⟩
    show ((do let t ← (pure (decide (b ≠ [])) : C ω U Bool); _ : C ω U Unit)) s = _
    rw [bind_run, pure_run]; dsimp only; rw [if_neg (by simp [hb])]
    unfold debugC; rw [bind_run]; dsimp only [getH]; rw [if_neg hd]; rfl
  · obtain ⟨e, g1, g2, g3⟩ := sendBytes_ev S hu hd (hexText b.length ++ [13, 10] ++ b ++ [13, 10])
    refine ⟨e, ?_, by rw [if_neg hb]; exact g2, g3⟩
    show ((do let t ← (pure (decide (b ≠ [])) : C ω U Bool); _ : C ω U Unit)) s = _
    rw [bind_run, pure_run]; dsimp only; rw [if_pos (by simp [hb]), bind_run]; dsimp only [getH]
    rw [if_pos ⟨rfl, hv⟩, bind_run]
    show sendC W (.bytes (hexText b.length ++ [13, 10] ++ b ++ [13, 10])) s = _
    exact g1
theorem items_ev (S : Sink W u it out items) : ∀ (n : Nat) (s : CS ω U), s.c.sock = some u → ¬ s.c.debug > 0 → s.c.vsn = 11 → (items s.ext).length < n →
    ∃ e, iterX (call (W.next it)) (sendChunk W true) (.py "modelFuel" []) n s = (.ok (), { s with ext := e }) ∧ out e = out s.ext ++ ((items s.ext).map chunkOf).flatten
  | 0, _, _, _, _, h => by omega
  | n + 1, s, hu, hd, hv, h => by
    obtain ⟨e1, g1, g2, g3⟩ := S.next s.ext
    unfold iterX; rw [ev_bind (ev_call (s := s) g1)]
    cases hi : items s.ext with
    | nil => rw [hi] at *; exact ⟨e1, rfl, by simpa using g2⟩
    | cons b l =>
      rw [hi] at g3 h
      obtain ⟨e2, k1, k2, k3⟩ := chunk_ev S (s := { s with ext := e1 }) hu hd hv b
      obtain ⟨e3, m1, m2⟩ := items_ev S n { s with ext := e2 } hu hd hv (by show (items e2).length < n; rw [k3]; show (items e1).length < n; rw [g3]; simpa using h)
      refine ⟨e3, ?_, ?_⟩
      · show (sendChunk W true (.bytes b) >>= fun _ => iterX (call (W.next it)) (sendChunk W true) (.py "modelFuel" []) n) { s with ext := e1 } = _
        rw [ev_bind k1]; exact m1
      · rw [m2]; show out e2 ++ ((items e2).map chunkOf).flatten = _
        rw [k2, k3]; show out e1 ++ chunkOf b ++ ((items e1).map chunkOf).flatten = _
        rw [g2, g3]; simp
end
/-- What `_send_output` writes for a chunked body that is an iterable of bytes, on an open connection of HTTP/1.1 without a debug level: the lines, each with its CR LF, an empty line, and a body of which every reader that follows the grammar gets the items, one after the other; the empty ones are left out. By `ChunkedLaw` an HTTPResponse is such a reader, in all its ways to read. -/
def WritesLaw : Prop := ∀ (ω U : Type) (W : World ω U) (u it body : U) (out : ω → Bytes) (items : ω → List Bytes), Sink W u it out items → W.hasRead body = false → W.nbytes body = none → (∀ e, W.iter (.other body) e = (.ok it, e)) →
  ∀ s : CS ω U, s.c.sock = some u → ¬ s.c.debug > 0 → s.c.vsn = 11 → (items s.ext).length < W.fuel → ∃ w s', sendOutput W (.other body) true s = (.ok (), s') ∧
    out s'.ext = out s.ext ++ ((s.c.buffer.map (· ++ [13, 10])).flatten ++ [13, 10]) ++ w ∧ s'.c.buffer = [] ∧ ∀ m h, 3 ≤ m → (∀ b ∈ items s.ext, (hexText b.length).length + 2 ≤ m) → Enc m h w (items s.ext).flatten []
theorem join_lines : ∀ l : List Bytes, join [13, 10] (l ++ [[], []]) = (l.map (· ++ [13, 10])).flatten ++ [13, 10]
  | [] => rfl
  | [x] => by simp [join]
  | x :: y :: l => by
    have ih := join_lines (y :: l)
    rw [List.cons_append] at ih
    show x ++ [13, 10] ++ join [13, 10] (y :: (l ++ [[], []])) = _
    rw [ih]; simp
theorem writesLaw : WritesLaw := by
  intro ω U W u it body out items S h1 h2 h3 s hu hd hv hf
  obtain ⟨e1, g1, g2, g3⟩ := sendBytes_ev S (s := { s with c := { s.c with buffer := [] } }) hu hd (join [13, 10] (s.c.buffer ++ [[], []]))
  obtain ⟨e2, k1, k2⟩ := items_ev S W.fuel { s with c := { s.c with buffer := [] }, ext := e1 } hu hd hv (by show (items e1).length < _; rw [g3]; exact hf)
  obtain ⟨e3, m1, m2, _⟩ := sendBytes_ev S (s := { s with c := { s.c with buffer := [] }, ext := e2 }) hu hd (cs "0\r\n\r\n")
  have i3 (f) : tryX (call (W.iter (.other body)) : C ω U U) f { s with c := { s.c with buffer := [] }, ext := e1 } = (.ok it, { s with c := { s.c with buffer := [] }, ext := e1 }) := ev_try (ev_call (h3 e1))
  refine ⟨((items s.ext).map chunkOf).flatten ++ cs "0\r\n\r\n", { s with c := { s.c with buffer := [] }, ext := e3 }, ?_, ?_, rfl, fun m h hm hb => chunks_enc m h hm _ hb⟩
  · unfold sendOutput; rw [bind_run]; dsimp only [getH]; rw [bind_run]; dsimp only [setC, setH]
    rw [ev_bind g1, if_neg (by simp [V.isNone]), if_neg (by simp [V.hasRead, h1]), if_neg (by simp [V.nbytes, h2])]
    rw [ev_bind (i3 _), ev_bind k1, bind_run]; dsimp only [getH]
    rw [if_pos ⟨rfl, hv⟩]; exact m1
  · rw [m2]; show out e2 ++ _ = _
    rw [k2]; show out e1 ++ ((items e1).map chunkOf).flatten ++ _ = _
    rw [g3, g2, join_lines]; simp [List.append_assoc]

/-! ### The head -/

/-- A line of a head: not empty, no white space at its start, and after each line feed in it a space or a tab. -/
def HeadLine (l : Bytes) : Prop := (∃ c t, l = c :: t ∧ c ≠ 32 ∧ c ≠ 9 ∧ c ≠ 13 ∧ c ≠ 10) ∧ ∀ x y, l = x ++ 10 :: y → ∃ c t, y = c :: t ∧ (c = 32 ∨ c = 9)
/-- The lines and the body as they are sent. -/
def wire (lines : List Bytes) (body : Bytes) : Bytes := (lines.map (· ++ [13, 10])).flatten ++ [13, 10] ++ body
theorem wire_cons (l : Bytes) (ls : List Bytes) (b : Bytes) : wire (l :: ls) b = l ++ (13 :: 10 :: wire ls b) := by simp [wire]
theorem wire_head (ls : List Bytes) (h : ∀ l ∈ ls, HeadLine l) (b : Bytes) : ∃ c t, wire ls b = c :: t ∧ c ≠ 32 ∧ c ≠ 9 := by
  cases ls with
  | nil => exact ⟨13, 10 :: b, by simp [wire], by decide, by decide⟩
  | cons l ls =>
    obtain ⟨c, t, h1, h2, h3, _⟩ := (h l (by simp)).1
    exact ⟨c, t ++ (13 :: 10 :: wire ls b), by rw [wire_cons, h1]; rfl, h2, h3⟩
/-- Two texts, each with CR LF and something that does not begin with a space or tab after it, are equal if one is the start of the other. -/
theorem line_end {a b x y : Bytes} (hb : ∀ x y, b = x ++ 10 :: y → ∃ c t, y = c :: t ∧ (c = 32 ∨ c = 9)) (hx : ∃ c t, x = c :: t ∧ c ≠ 32 ∧ c ≠ 9) (h : a ++ (13 :: 10 :: x) = b ++ (13 :: 10 :: y)) (hl : a.length ≤ b.length) : a = b ∧ x = y := by
  obtain ⟨t, rfl⟩ : ∃ t, b = a ++ t := by
    have := congrArg (List.take a.length) h
    rw [List.take_left, List.take_append_of_le_length hl] at this
    exact ⟨b.drop a.length, by conv => rhs; lhs; rw [this]
                               rw [List.take_append_drop]⟩
  rw [List.append_assoc, List.append_cancel_left_eq] at h
  rcases t with _ | ⟨c, _ | ⟨d, t⟩⟩
  · simp at h; exact ⟨by simp, h⟩
  · simp at h
  · simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, rfl, h⟩ := h
    obtain ⟨c, r, h1, h2⟩ := hb (a ++ [13]) t (by simp)
    obtain ⟨c', r', h3, h4, h5⟩ := hx
    subst h1; subst h3
    simp only [List.cons_append, List.cons.injEq] at h
    omega
/-- A head can be read in one way only. -/
theorem wire_inj : ∀ (l1 l2 : List Bytes) (b1 b2 : Bytes), (∀ l ∈ l1, HeadLine l) → (∀ l ∈ l2, HeadLine l) → wire l1 b1 = wire l2 b2 → l1 = l2 ∧ b1 = b2
  | [], [], b1, b2, _, _, h => by simpa [wire] using h
  | [], l :: ls, b1, b2, _, h2, h => by
    obtain ⟨c, t, h3, _, _, h4, _⟩ := (h2 l (by simp)).1
    rw [wire_cons, h3] at h; simp [wire] at h; exact absurd h.1.symm h4
  | l :: ls, [], b1, b2, h1, _, h => by
    obtain ⟨c, t, h3, _, _, h4, _⟩ := (h1 l (by simp)).1
    rw [wire_cons, h3] at h; simp [wire] at h; exact absurd h.1 h4
  | a :: l1, b :: l2, b1, b2, h1, h2, h => by
    have ha := h1 a (by simp); have hb := h2 b (by simp)
    have t1 : ∀ l ∈ l1, HeadLine l := fun l m => h1 l (by simp [m])
    have t2 : ∀ l ∈ l2, HeadLine l := fun l m => h2 l (by simp [m])
    rw [wire_cons, wire_cons] at h
    have : a = b ∧ wire l1 b1 = wire l2 b2 := by
      rcases Nat.le_total a.length b.length with g | g
      · exact line_end hb.2 (wire_head l1 t1 b1) h g
      · have := line_end ha.2 (wire_head l2 t2 b2) h.symm g; exact ⟨this.1.symm, this.2.symm⟩
    obtain ⟨e1, e2⟩ := wire_inj l1 l2 b1 b2 t1 t2 this.2
    exact ⟨by rw [this.1, e1], e2⟩
/-- The same for a head whose first line has no line feed, but may begin with a space, as `putrequest` lets it. -/
def UniqueLaw : Prop := ∀ (r1 r2 : Bytes) (l1 l2 : List Bytes) (b1 b2 : Bytes), 10 ∉ r1 → 10 ∉ r2 → (∀ l ∈ l1, HeadLine l) → (∀ l ∈ l2, HeadLine l) → wire (r1 :: l1) b1 = wire (r2 :: l2) b2 → r1 = r2 ∧ l1 = l2 ∧ b1 = b2
theorem uniqueLaw : UniqueLaw := by
  intro r1 r2 l1 l2 b1 b2 n1 n2 h1 h2 h
  rw [wire_cons, wire_cons] at h
  have : r1 = r2 ∧ wire l1 b1 = wire l2 b2 := by
    rcases Nat.le_total r1.length r2.length with g | g
    · exact line_end (fun x y e => absurd (by rw [e]; simp) n2) (wire_head l1 h1 b1) h g
    · have := line_end (fun x y e => absurd (by rw [e]; simp) n1) (wire_head l2 h2 b2) h.symm g; exact ⟨this.1.symm, this.2.symm⟩
  exact ⟨this.1, wire_inj l1 l2 b1 b2 h1 h2 this.2⟩

end PyLean.CoreLibs.HttpMod
