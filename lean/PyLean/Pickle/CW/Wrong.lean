import PyLean.Pickle.CW.Dump

/-! Wrong functions that the laws of the C pickler's memo, buffer and attributes refuse. -/

namespace PyLean.Pickle.CW
open PyLean

instance (t : Table) (k v) : Decidable (Has t k v) := inferInstanceAs (Decidable (_ ∈ _))
instance (t : Table) : Decidable (Sound t) := inferInstanceAs (Decidable (_ ∧ _))
/-- `n` objects 1..n with the indices 0.. -/
def tab (n : Nat) : Table := (List.range n).foldl (fun t i => setTable first t (i + 1) i) newTable
/-! ### The memo table -/
/-- An index for an object that is not there -/
def wGet1 : Look → Table → Nat → Option Int := fun L t k => some ((getTable L t k).getD 0)
/-- The entry of any object that is in the slot -/
def wGet2 : Look → Table → Nat → Option Int := fun _ t _ => (entries t.slots).head?.map (·.2)
/-- Index 0 is taken for NULL. -/
def wGet3 : Look → Table → Nat → Option Int := fun L t k => match getTable L t k with | some 0 => none | r => r
/-- An object that is there is counted again. -/
def wSet1 : Look → Table → Nat → Int → Table := fun L t k v => { setTable L t k v with used := t.used + 1 }
/-- The first index stays. -/
def wSet2 : Look → Table → Nat → Int → Table := fun L t k v => if (getTable L t k).isSome then t else setTable L t k v
/-- The table never grows. -/
def wSet3 : Look → Table → Nat → Int → Table := fun L t k v => { slots := t.slots.set (L t.slots k) (some (k, v)), used := if (getTable L t k).isSome then t.used else t.used + 1 }
/-- Two times the count in place of four -/
def wSet4 : Look → Table → Nat → Int → Table := fun L t k v =>
  let u := { slots := t.slots.set (L t.slots k) (some (k, v)), used := if (getTable L t k).isSome then t.used else t.used + 1 }
  if u.used * 3 < u.slots.length * 2 then u else resize L u (2 * u.used)
def wClr1 : Table → Table := fun t => { t with slots := List.replicate t.slots.length none }
def wClr2 : Table → Table := fun _ => newTable
def wClr3 : Table → Table := fun t => { t with used := 0 }
theorem wGet1_no : ¬GetLaw wGet1 := fun h => absurd ((h first first_good newTable (by decide) 1).2 (by intro v; simp [Has, newTable, entries])) (by decide)
theorem wGet2_no : ¬GetLaw wGet2 := fun h => absurd ((h first first_good (tab 2) (by decide +kernel) 2).1 1 (by decide +kernel)) (by decide +kernel)
theorem wGet3_no : ¬GetLaw wGet3 := fun h => absurd ((h first first_good (tab 1) (by decide +kernel) 1).1 0 (by decide +kernel)) (by decide +kernel)
theorem wSet1_no : ¬SetLaw wSet1 := fun h => absurd ((h first first_good (tab 1) (by decide +kernel) 1 5).2.2.1 ⟨0, by decide +kernel⟩).1 (by decide +kernel)
theorem wSet2_no : ¬SetLaw wSet2 := fun h => absurd (((h first first_good (tab 1) (by decide +kernel) 1 5).2.1 1 5).2 (.inl ⟨rfl, rfl⟩)) (by decide +kernel)
theorem wSet3_no : ¬SetLaw wSet3 := fun h => absurd (h first first_good (tab 5) (by decide +kernel) 6 5).1 (by decide +kernel)
theorem wSet4_no : ¬SetLaw wSet4 := by
  intro h
  obtain ⟨want, j, a, -, b, c, -⟩ := ((h first first_good (tab 5) (by decide +kernel) 6 5).2.2.2 (by intro w hw; have := mem_key hw; exact absurd this (by decide +kernel))).2.2 (by decide +kernel)
  have a := a (by decide +kernel)
  have e : (wSet4 first (tab 5) 6 5).slots.length = 16 := by decide +kernel
  have u : (tab 5).used = 5 := by decide +kernel
  rw [e] at b; rw [u] at a; omega
theorem wClr1_no : ¬ClearLaw wClr1 := fun h => absurd (h (tab 1) (by decide +kernel)).2.2.1 (by decide +kernel)
theorem wClr2_no : ¬ClearLaw wClr2 := fun h => absurd (h (tab 6) (by decide +kernel)).2.2.2 (by decide +kernel)
theorem wClr3_no : ¬ClearLaw wClr3 := fun h => absurd (h (tab 1) (by decide +kernel)).1 (by decide +kernel)

/-! ### The buffer -/
def w0 : W := { newPickler with write := some 7, proto := 4 }
def wFr (body : Bytes) : W := { w0 with framing := true, frame := some 0, out := some (List.replicate 9 0xFE ++ body) }
theorem wFr_open (body) : Open (wFr body) [] body := ⟨rfl, rfl, _, List.length_replicate, rfl⟩
def cLog : Call (List Arg) := fun _ a p s => (.ok 0, p, s ++ [a])
def cErr : Call Unit := fun _ _ p s => (.error (.user 1), p, s)
def wCb1 : W → W := fun w => { w with out := some [] }
def wCb2 : W → W := fun w => { clearBuffer w with framing := false }
def wCb3 : W → W := fun w => { w with out := none, frame := none }
/-- The open frame is not closed. -/
def wGs1 : W → Option Bytes × W := fun w => (w.out, { w with out := none, frame := noFrame w })
/-- The buffer stays. -/
def wGs2 : W → Option Bytes × W := fun w => ((getString w).1, commit w)
/-- A frame of three bytes too -/
def wGs3 : W → Option Bytes × W := fun w => match w.framing, w.frame, w.out with
  | true, some f, some b => (some (b.take f ++ 0x95 :: leBytes (b.length - f - 9) 8 ++ b.drop (f + 9)), { w with out := none, frame := none })
  | _, _, _ => getString w
/-- No header for a frame of four bytes -/
def wGs4 : W → Option Bytes × W := fun w => match w.framing, w.frame, w.out with
  | true, some f, some b => if b.length - f - 9 ≤ 4 then (some (b.take f ++ b.drop (f + 9)), { w with out := none, frame := none }) else getString w
  | _, _, _ => getString w
/-- The exception of `write` is dropped. -/
def wFl1 : Flush := fun call w s => let r := flush call w s; (.ok (), r.2)
/-- `write` is not called. -/
def wFl2 : Flush := fun _ w s => (.ok (), (getString w).2, s)
/-- The frame is not closed before. -/
def wFl3 : Flush := fun call w s => flush call { w with framing := false } s
def wBo1 : Flush := fun _ w s => (.ok (), w, s)
/-- Every boundary closes the frame. -/
def wBo2 : Flush := fun _ w s => (.ok (), commit w, s)
/-- With a file the closed frame stays in the buffer. -/
def wBo3 : Flush := fun _ w s => match w.framing, w.frame, w.out with
  | true, some f, some b => if 65536 ≤ b.length - f - 9 then (.ok (), commit w, s) else (.ok (), w, s)
  | _, _, _ => (.ok (), w, s)
/-- Always through the buffer -/
def wWb1 : WriteB := fun _ h d _ w s => (.ok (), wr d (wr h w), s)
/-- The payload is always a new object. -/
def wWb2 : WriteB := fun c h d _ w s => writeBytes c h d none w s
/-- Framing is on again after an exception. -/
def wWb3 : WriteB := fun c h d p w s => let r := writeBytes c h d p w s; (r.1, { r.2.1 with framing := w.framing }, r.2.2)
/-- The header is lost. -/
def wWb4 : WriteB := fun c _ d p w s => writeBytes c [] d p w s
theorem wCb1_no : ¬ClearBufferLaw wCb1 := fun h => absurd (h (wFr [])) (by decide)
theorem wCb2_no : ¬ClearBufferLaw wCb2 := fun h => absurd (h (wFr [])) (by decide)
theorem wCb3_no : ¬ClearBufferLaw wCb3 := fun h => absurd (h (wFr [])) (by decide)
theorem wGs1_no : ¬GetStringLaw wGs1 := fun h => absurd (h (wFr [1]) _ (.inr ⟨_, _, wFr_open _, rfl⟩)) (by decide)
theorem wGs2_no : ¬GetStringLaw wGs2 := fun h => absurd (h (wFr [1]) _ (.inr ⟨_, _, wFr_open _, rfl⟩)) (by decide)
theorem wGs3_no : ¬GetStringLaw wGs3 := fun h => absurd (h (wFr [1, 2, 3]) _ (.inr ⟨_, _, wFr_open _, rfl⟩)) (by decide)
theorem wGs4_no : ¬GetStringLaw wGs4 := fun h => absurd (h (wFr [1, 2, 3, 4]) _ (.inr ⟨_, _, wFr_open _, rfl⟩)) (by decide)
theorem wFl1_no : ¬FlushLaw wFl1 := fun h => absurd (congrArg Prod.fst (h Unit cErr (wFr [1]) () _ 7 (.inr ⟨_, _, wFr_open _, rfl⟩) rfl)) (by decide)
theorem wFl2_no : ¬FlushLaw wFl2 := fun h => absurd (congrArg (·.2.2) (h _ cLog (wFr [1]) [] _ 7 (.inr ⟨_, _, wFr_open _, rfl⟩) rfl)) (by decide)
theorem wFl3_no : ¬FlushLaw wFl3 := fun h => absurd (congrArg (·.2.2) (h _ cLog (wFr [1]) [] _ 7 (.inr ⟨_, _, wFr_open _, rfl⟩) rfl)) (by decide)
def big : Bytes := List.replicate 65536 0
theorem big_len : big.length = 65536 := List.length_replicate
theorem wBo1_no : ¬BoundaryLaw wBo1 := by
  intro h
  have := (((h Unit (fun _ _ p s => (.ok 0, p, s)) (wFr big) ()).2 [] big (wFr_open _)).2 (by rw [big_len]; omega)).2 7 rfl |>.1 _ _ _ rfl
  have := congrArg (·.2.1.frame) this
  simp [wBo1, wFr] at this
theorem wBo2_no : ¬BoundaryLaw wBo2 := fun h => absurd (congrArg (·.2.1.frame) (((h Unit cErr (wFr [1]) ()).2 [] [1] (wFr_open _)).1 (by decide))) (by decide)
theorem wBo3_no : ¬BoundaryLaw wBo3 := by
  intro h
  have := (((h _ cLog (wFr big) []).2 [] big (wFr_open _)).2 (by rw [big_len]; omega)).2 7 rfl |>.1 _ _ _ rfl
  have := congrArg (·.2.2) this
  simp only [wBo3] at this
  split at this
  · split at this <;> simp at this
  · simp at this
def w0r : Reads w0 [] := .inl ⟨.inl rfl, rfl⟩
theorem wWb1_no : ¬WriteBytesLaw wWb1 := by
  intro h
  have := congrArg (·.2.2) (((h _ cLog [1] big none w0 [] [] w0r).2 (by rw [big_len]; omega)).2 7 rfl |>.2 _ _ _ rfl _ (fun _ => rfl) (fun _ h => by cases h) |>.2 _ _ _ rfl)
  simp [wWb1] at this
theorem wWb2_no : ¬WriteBytesLaw wWb2 := by
  intro h
  have := congrArg (·.2.2) (((h _ cLog [1] big (some 3) w0 [] [] w0r).2 (by rw [big_len]; omega)).2 7 rfl |>.2 _ _ _ rfl (.same 3 big) (fun h => by cases h) (fun _ h => by cases h; rfl) |>.2 _ _ _ rfl)
  have k := congrArg (·.2.2) (((writeBytes_law _ cLog [1] big none w0 [] [] w0r).2 (by rw [big_len]; omega)).2 7 rfl |>.2 _ _ _ rfl _ (fun _ => rfl) (fun _ h => by cases h) |>.2 _ _ _ rfl)
  dsimp only [wWb2] at this k
  rw [k] at this
  simp at this
theorem wWb3_no : ¬WriteBytesLaw wWb3 := by
  intro h
  have := congrArg (·.2.1.framing) (((h _ cErr [1] big none (wFr []) () _ (.inr ⟨_, _, wFr_open _, rfl⟩)).2 (by rw [big_len]; omega)).2 7 rfl |>.1 _ _ _ rfl)
  simp [wWb3, wFr] at this
theorem wWb4_no : ¬WriteBytesLaw wWb4 := by
  intro h
  have := ((h _ cLog [1] [] none w0 [] [] w0r).1 (by decide)).2.2 [] rfl
  exact absurd (this.2 (.inl rfl)) (by decide)
/-- `fast` is ignored. -/
def wPu1 : Look → Nat → W → Except Exc Unit × W := fun L o w => let r := memoPut L o { w with pub := { w.pub with fast := 0 } }; (r.1, { r.2 with pub := { r.2.pub with fast := w.pub.fast } })
/-- Indices from 1 -/
def wPu2 : Look → Nat → W → Except Exc Unit × W := fun L o w => if w.pub.fast ≠ 0 then (.ok (), w) else
  let w' := { w with pub := { w.pub with memo := setTable L w.pub.memo o w.pub.memo.used } }
  match putOp w.proto w.pub.bin (w.pub.memo.used + 1) with | .ok d => (.ok (), wr d w') | .error e => (.error e, w')
/-- MEMOIZE from protocol 5 on only -/
def wPu3 : Look → Nat → W → Except Exc Unit × W := fun L o w => let r := memoPut L o { w with proto := if w.proto = 4 then 3 else w.proto }; (r.1, { r.2 with proto := w.proto })
/-- The opcode without the entry in the memo -/
def wPu4 : Look → Nat → W → Except Exc Unit × W := fun L o w => let r := memoPut L o w; (r.1, { r.2 with pub := w.pub })
/-- The protocol in place of `bin` decides about the digits. -/
def wPu5 : Look → Nat → W → Except Exc Unit × W := fun L o w => let r := memoPut L o { w with pub := { w.pub with bin := w.proto } }; (r.1, { r.2 with pub := { r.2.pub with bin := w.pub.bin } })
def wP (proto : Nat) (bin fast : Int) : W := { w0 with proto := proto, pub := { w0.pub with bin := bin, fast := fast } }
theorem wPu1_no : ¬MemoPutLaw wPu1 := fun h => absurd ((h first first_good (wP 4 1 1) (by decide +kernel) 5).1 (by decide)) (by decide +kernel)
theorem out_of {w u : W} {d : Bytes} (h : Adds w d u) (hf : w.framing = false) (ho : w.out = some []) : u.out = some d := by rw [(h [] ho).2 (.inl hf)]; rfl
theorem wPu2_no : ¬MemoPutLaw wPu2 := fun h => by
  obtain ⟨t, -, -, k⟩ := (h first first_good (wP 2 1 0) (by decide +kernel) 5).2 rfl rfl
  exact absurd (out_of ((k.2.2 (by decide) (by decide)).1 (by decide)).2 rfl rfl) (by decide +kernel)
theorem wPu3_no : ¬MemoPutLaw wPu3 := fun h => by
  obtain ⟨t, -, -, k⟩ := (h first first_good (wP 4 1 0) (by decide +kernel) 5).2 rfl rfl
  exact absurd (out_of (k.1 (by decide)).2 rfl rfl) (by decide +kernel)
theorem wPu4_no : ¬MemoPutLaw wPu4 := fun h => by
  obtain ⟨t, -, a, k⟩ := (h first first_good (wP 4 1 0) (by decide +kernel) 5).2 rfl rfl
  have e := ((k.1 (by decide)).2 [] rfl).2 (.inl rfl)
  have e := congrArg (·.pub.memo) e
  have : t = newTable := e.symm.trans (by decide +kernel)
  subst this
  exact absurd ((a 5 0).2 (.inl ⟨rfl, rfl⟩)) (by decide +kernel)
theorem wPu5_no : ¬MemoPutLaw wPu5 := fun h => by
  obtain ⟨t, -, -, k⟩ := (h first first_good (wP 3 0 0) (by decide +kernel) 5).2 rfl rfl
  exact absurd (out_of (k.2.1 (by decide) rfl).2 rfl rfl) (by decide +kernel)

/-! ### `protocol` and `file` -/
def ixT : Nat → Pub → Unit → Except Exc Int × Pub × Unit := fun _ p s => (.ok 2, p, s)
/-- The default is the highest protocol of an older version. -/
def wPr1 : SetProto := fun ix a fix w s => setProtocol ix (if a = .none then .int 4 else a) fix w s
/-- Any negative number raises. -/
def wPr2 : SetProto := fun ix a fix w s => match a with | .int i => if i < 0 then (.error (.py (.valueError "pickle protocol must be <= 5")), w, s) else setProtocol ix a fix w s | _ => setProtocol ix a fix w s
/-- `fix_imports` is dropped. -/
def wPr3 : SetProto := fun ix a _ w s => setProtocol ix a true w s
/-- `fix_imports` holds for protocol 3 too. -/
def wPr4 : SetProto := fun ix a fix w s => let r := setProtocol ix a fix w s; (r.1, { r.2.1 with fix := fix }, r.2.2)
/-- An object with `__index__` is refused. -/
def wPr5 : SetProto := fun ix a fix w s => match a with | .obj _ => (.error (.py (.typeError "an integer is required")), w, s) | _ => setProtocol ix a fix w s
/-- No limit above -/
def wPr6 : SetProto := fun ix a fix w s => match a with | .int i => if 6 ≤ i then (.ok (), { w with proto := i.toNat }, s) else setProtocol ix a fix w s | _ => setProtocol ix a fix w s
theorem took_ok {w fix p u} (h : Took w fix (.ok p) u) : u.1 = .ok () ∧ u.2.proto = p ∧ u.2.fix = if p ≤ 2 then fix else false := by rw [h.2 p rfl]; exact ⟨rfl, rfl, rfl⟩
theorem wPr1_no : ¬SetProtocolLaw wPr1 := fun h => by
  obtain ⟨u, a, b⟩ := (h Unit ixT true w0 ()).1
  have := (took_ok a).2.1; rw [← congrArg (·.2.1.proto) b] at this; exact absurd this (by decide)
theorem proto_n {n : Nat} {r} (h : Proto n r) (k : n ≤ 5) : r = .ok n := h.2.2.1 n rfl k
theorem wPr2_no : ¬SetProtocolLaw wPr2 := fun h => by
  obtain ⟨r, u, p, a, b⟩ := (h Unit ixT true w0 ()).2.1 (-1)
  rw [p.2.1 (by decide) (by decide)] at a
  have := (took_ok a).1; rw [← congrArg (·.1) b] at this; exact absurd this (by decide)
theorem wPr3_no : ¬SetProtocolLaw wPr3 := fun h => by
  obtain ⟨r, u, p, a, b⟩ := (h Unit ixT false w0 ()).2.1 2
  rw [proto_n (n := 2) p (by decide)] at a
  have := (took_ok a).2.2; rw [← congrArg (·.2.1.fix) b] at this; exact absurd this (by decide)
theorem wPr4_no : ¬SetProtocolLaw wPr4 := fun h => by
  obtain ⟨r, u, p, a, b⟩ := (h Unit ixT true w0 ()).2.1 3
  rw [proto_n (n := 3) p (by decide)] at a
  have := (took_ok a).2.2; rw [← congrArg (·.2.1.fix) b] at this; exact absurd this (by decide)
theorem wPr5_no : ¬SetProtocolLaw wPr5 := fun h => by
  obtain ⟨r, u, p, a, b⟩ := (h Unit ixT true w0 ()).2.2.1 1 2 _ _ rfl
  rw [proto_n (n := 2) p (by decide)] at a
  have := (took_ok a).1; rw [← congrArg (·.1) b] at this; exact absurd this (by decide)
theorem wPr6_no : ¬SetProtocolLaw wPr6 := fun h => by
  obtain ⟨r, u, p, a, b⟩ := (h Unit ixT true w0 ()).2.1 6
  rw [p.2.2.2 (by decide) (by decide)] at a
  have := a.1 _ rfl; rw [this] at b; exact absurd (congrArg (·.1) b) (by decide)
/-- A missing `write` is no error yet. -/
def wSs1 : SetStream := fun look f w s => let r := look f w.pub s; match r.1 with | .ok m => (.ok (), { w with pub := r.2.1, write := m }, r.2.2) | .error e => (.error e, { w with pub := r.2.1 }, r.2.2)
/-- Every failure is the missing method. -/
def wSs2 : SetStream := fun look f w s => let r := look f w.pub s; match r.1 with | .ok (some m) => (.ok (), { w with pub := r.2.1, write := some m }, r.2.2) | _ => (.error (.py (.typeError "file must have a 'write' attribute")), { w with pub := r.2.1, write := none }, r.2.2)
/-- The file itself is kept. -/
def wSs3 : SetStream := fun look f w s => let r := setStream look f w s; (r.1, { r.2.1 with write := r.2.1.write.map fun _ => f }, r.2.2)
theorem wSs1_no : ¬SetStreamLaw wSs1 := fun h => absurd (congrArg (·.1) ((h Unit (fun _ p s => (.ok none, p, s)) 1 w0 ()).2.1 _ _ rfl)) (by decide)
theorem wSs2_no : ¬SetStreamLaw wSs2 := fun h => absurd (congrArg (·.1) ((h Unit (fun _ p s => (.error (.user 1), p, s)) 1 w0 ()).1 _ _ _ rfl)) (by decide)
theorem wSs3_no : ¬SetStreamLaw wSs3 := fun h => absurd (congrArg (·.2.1.write) ((h Unit (fun _ p s => (.ok (some 9), p, s)) 1 w0 ()).2.2 _ _ _ rfl)) (by decide)

/-! ### `memo` and the attributes -/
def hm : Memos := fun p => if p = 1 then some (tab 2) else if p = 2 then some (tab 3) else none
/-- Nothing is cleared. -/
def wMc1 : Memos → Nat → Memos := fun h _ => h
/-- All memos are cleared. -/
def wMc2 : Memos → Nat → Memos := fun h _ q => (h q).map clearTable
/-- The memo is NULL after it. -/
def wMc3 : Memos → Nat → Memos := fun h p => upd h p none
theorem wMc1_no : ¬MemoClearLaw wMc1 := fun h => by
  obtain ⟨u, a, -, b, -⟩ := (h hm 1).2.2 (tab 2) (by decide +kernel) (by decide +kernel)
  have : u = tab 2 := Option.some.inj (a.symm.trans (by decide +kernel)); subst this
  exact b 1 0 (by decide +kernel)
theorem wMc2_no : ¬MemoClearLaw wMc2 := fun h => absurd ((h hm 1).1 2 (by decide)) (by decide +kernel)
theorem wMc3_no : ¬MemoClearLaw wMc3 := fun h => by
  obtain ⟨u, a, -⟩ := (h hm 1).2.2 (tab 2) (by decide +kernel) (by decide +kernel)
  exact absurd ((show wMc3 hm 1 1 = none by decide +kernel).symm.trans a) (by simp)
/-- The key is the index, as in the unpickler. -/
def wCo1 : Table → MemoDict := fun t => (proxyCopy t).map fun e => (e.2.1, e.2)
/-- The first entry is lost. -/
def wCo2 : Table → MemoDict := fun t => (proxyCopy t).tail
/-- Indices from 1 -/
def wCo3 : Table → MemoDict := fun t => (proxyCopy t).map fun e => (e.1, (e.2.1 + 1, e.2.2))
theorem wCo1_no : ¬CopyLaw wCo1 := fun h => absurd (((h (tab 2) (by decide +kernel)).2.2 0 0 1).1 (by decide +kernel)).1 (by decide)
theorem wCo2_no : ¬CopyLaw wCo2 := fun h => absurd (h (tab 2) (by decide +kernel)).1 (by decide +kernel)
theorem wCo3_no : ¬CopyLaw wCo3 := fun h => absurd (((h (tab 2) (by decide +kernel)).2.2 1 1 1).1 (by decide +kernel)).2 (by decide +kernel)
def wRd1 : Table → String × List MemoDict := fun t => ("PicklerMemoProxy", [proxyCopy t])
def wRd2 : Table → String × List MemoDict := fun _ => ("dict", [])
def wRd3 : Table → String × List MemoDict := fun _ => ("dict", [[]])
theorem wRd1_no : ¬ReduceLaw wRd1 := fun h => absurd (h (tab 2) (by decide +kernel)).1 (by decide)
theorem wRd2_no : ¬ReduceLaw wRd2 := fun h => by obtain ⟨-, d, a, -⟩ := h (tab 2) (by decide +kernel); cases a
theorem wRd3_no : ¬ReduceLaw wRd3 := fun h => by
  obtain ⟨-, d, a, b, -⟩ := h (tab 2) (by decide +kernel)
  cases a; exact absurd b (by decide +kernel)
/-- The proxy's pickler loses its memo. -/
def wSm1 : Look → Memos → Nat → MemoArg → Except Exc Unit × Memos := fun L h p a => match a with | .proxy x => (.ok (), upd (upd h p (h x.pickler)) x.pickler none) | _ => setMemo L h p a
/-- The first index of an object counts. -/
def wSm2 : Look → Memos → Nat → MemoArg → Except Exc Unit × Memos := fun L h p a => match a with | .dict l => setMemo L h p (.dict l.reverse) | _ => setMemo L h p a
/-- What came before the bad value stays. -/
def wSm3 : Look → Memos → Nat → MemoArg → Except Exc Unit × Memos := fun L h p a => let r := setMemo L h p a; match a, r.1 with | .dict _, .error e => (.error e, upd h p (some newTable)) | _, _ => r
/-- The name is not cut. -/
def wSm4 : Look → Memos → Nat → MemoArg → Except Exc Unit × Memos := fun L h p a => match a with | .other n => (.error (.py (.typeError ("'memo' attribute must be a PicklerMemoProxy object or dict, not " ++ n))), h) | _ => setMemo L h p a
/-- A deletion is allowed. -/
def wSm5 : Look → Memos → Nat → MemoArg → Except Exc Unit × Memos := fun L h p a => match a with | .delete => (.ok (), upd h p none) | _ => setMemo L h p a
theorem wSm1_no : ¬SetMemoLaw wSm1 := fun h => by
  obtain ⟨u, a, -⟩ := (h first first_good hm 1).2.1 ⟨2⟩ (tab 3) (by decide +kernel)
  have := congrFun (congrArg Prod.snd a) 2
  exact absurd (this.trans (upd_other hm (p := 1) (q := 2) (some u) (by decide))) (by decide +kernel)
theorem wSm2_no : ¬SetMemoLaw wSm2 := fun h => by
  obtain ⟨u, a, -, b⟩ := (h first first_good hm 1).2.2.2.1 [some (some 3, 9), some (some 4, 9)] (by
    intro v hv e; simp at hv
    rcases hv with rfl | rfl <;> · rintro (⟨a, _⟩ | ⟨_, a, _⟩ | ⟨_, _, a, c, _⟩) <;> cases a <;> omega)
  have c := (b 9 4).2 ⟨[some (some 3, 9)], [], rfl, by simp⟩
  have d := (congrFun (congrArg Prod.snd a) 1).trans (upd_self hm 1 (some u))
  have : u = (fromDict first [some (some 4, 9), some (some 3, 9)] newTable).toOption.get (by decide +kernel) := Option.some.inj (d.symm.trans (by decide +kernel))
  subst this; exact absurd c (by decide +kernel)
theorem wSm3_no : ¬SetMemoLaw wSm3 := fun h => by
  have := (h first first_good hm 1).2.2.2.2 [] none [] _ (by simp) (.inl ⟨rfl, rfl⟩)
  exact absurd (congrFun (congrArg Prod.snd this) 1) (by decide +kernel)
theorem wSm4_no : ¬SetMemoLaw wSm4 := fun h => absurd (congrArg Prod.fst ((h first first_good hm 1).2.2.1 (String.ofList (List.replicate 201 'x')))) (by decide +kernel)
theorem wSm5_no : ¬SetMemoLaw wSm5 := fun h => absurd (congrArg Prod.fst (h first first_good hm 1).1) (by decide +kernel)
def wId : W := { w0 with pub := { w0.pub with idAttr := some 5 } }
def gN : Name → W → Unit → Except Exc Nat × Pub × Unit := fun _ w s => (.ok 1, w.pub, s)
def gS : Name → Option Nat → W → Unit → R Unit := fun _ _ w s => (.error (.user 1), w, s)
/-- The assigned `persistent_id` is ignored. -/
def wGa1 : GetAttr := fun g w n s => g n w s
/-- It is the answer for every name. -/
def wGa2 : GetAttr := fun g w n s => match w.pub.idAttr with | some v => (.ok v, w.pub, s) | none => g n w s
/-- Without one there is an exception. -/
def wGa3 : GetAttr := fun g w n s => if n = .str "persistent_id" ∧ w.pub.idAttr = none then (.error (.user 1), w.pub, s) else getattr g w n s
theorem wGa1_no : ¬GetAttrLaw wGa1 := fun h => absurd (congrArg (·.1) ((h Unit gN wId ()).1 5 rfl)) (by decide)
theorem wGa2_no : ¬GetAttrLaw wGa2 := fun h => absurd (congrArg (·.1) ((h Unit gN wId ()).2 (.str "memo") (by decide))) (by decide)
theorem wGa3_no : ¬GetAttrLaw wGa3 := fun h => absurd (congrArg (·.1) ((h Unit gN w0 ()).2 (.str "persistent_id") (fun _ => rfl))) (by decide)
def wSa1 : SetAttr := fun g w n v s => g n v w s
/-- The deletion of an attribute that is not there raises, as for a Python class. -/
def wSa2 : SetAttr := fun g w n v s => if n = .str "persistent_id" ∧ v = none ∧ w.pub.idAttr = none then (.error (.user 1), w, s) else setattr g w n v s
/-- A deletion is dropped. -/
def wSa3 : SetAttr := fun g w n v s => if v = none then (.ok (), w, s) else setattr g w n v s
theorem wSa1_no : ¬SetAttrLaw wSa1 := fun h => absurd (congrArg (·.1) (h Unit gS w0 (some 1) ()).1) (by decide)
theorem wSa2_no : ¬SetAttrLaw wSa2 := fun h => absurd (congrArg (·.1) (h Unit gS w0 none ()).1) (by decide)
theorem wSa3_no : ¬SetAttrLaw wSa3 := fun h => absurd (congrArg (·.2.1) (h Unit gS wId none ()).1) (by decide)
def wPi1 : Nat → Nat → Option Nat := fun _ o => some o
def wPi2 : Nat → Nat → Option Nat := fun s _ => some s
def wPi3 : Nat → Nat → Option Nat := fun s o => if s = o then some o else none
theorem wPi1_no : ¬PersistentIdLaw wPi1 := fun h => absurd (h 0 0) (by decide)
theorem wPi2_no : ¬PersistentIdLaw wPi2 := fun h => absurd (h 0 0) (by decide)
theorem wPi3_no : ¬PersistentIdLaw wPi3 := fun h => absurd (h 0 0) (by decide)
/-- Any exception counts as a missing attribute. -/
def wOa1 : OptAttr := fun own g f _ n s => optionalAttr own g f (fun _ => true) n s
/-- An AttributeError goes on. -/
def wOa2 : OptAttr := fun own g f _ n s => optionalAttr own g f (fun _ => false) n s
/-- The generic lookup for every type -/
def wOa3 : OptAttr := fun _ g f ae n s => optionalAttr ⟨[], []⟩ g f ae n s
/-- Only a `__getattribute__` of its own counts, not a `__getattr__`. -/
def wOa4 : OptAttr := fun c g f ae n s => optionalAttr ⟨c.before.map fun d => (d.1, false), []⟩ g f ae n s
/-- Only the class of the pickler itself is looked at. -/
def wOa5 : OptAttr := fun c g f ae n s => optionalAttr ⟨c.before.take 1, []⟩ g f ae n s
/-- Without `suppress` -/
def wOa6 : OptAttr := fun c g f ae n s => optionalAttr c (fun n d _ => g n d false) f ae n s
/-- Only the classes before `Pickler` are looked at. -/
def wOa7 : OptAttr := fun c g f ae n s => optionalAttr ⟨c.before, []⟩ g f ae n s
/-- A `__getattribute__` behind `Pickler` counts too. -/
def wOa8 : OptAttr := fun c g f ae n s => optionalAttr ⟨c.before ++ c.behind, []⟩ g f ae n s
def oG : String → Option Nat → Bool → Unit → Except Exc (Option Nat) × Unit := fun _ _ b s => (if b then .ok none else .error (.user 2), s)
def oE : String → Unit → Except Exc Nat × Unit := fun _ s => (.error (.user 1), s)
def oK : String → Unit → Except Exc Nat × Unit := fun _ s => (.ok 3, s)
theorem wOa1_no : ¬OptionalAttrLaw wOa1 := fun h => absurd (congrArg (·.1) (((h Unit ⟨[(true, false)], []⟩ oG oE (fun _ => false) "x" ()).2 (.inl ⟨_, .head _, rfl⟩)).2 _ _ rfl)) (by decide)
theorem wOa2_no : ¬OptionalAttrLaw wOa2 := fun h => absurd (congrArg (·.1) (((h Unit ⟨[(true, false)], []⟩ oG oE (fun _ => true) "x" ()).2 (.inl ⟨_, .head _, rfl⟩)).2 _ _ rfl)) (by decide)
theorem wOa3_no : ¬OptionalAttrLaw wOa3 := fun h => absurd (congrArg (·.1) (((h Unit ⟨[(true, false)], []⟩ oG oK (fun _ => true) "x" ()).2 (.inl ⟨_, .head _, rfl⟩)).1 _ _ rfl)) (by decide)
theorem wOa4_no : ¬OptionalAttrLaw wOa4 := fun h => absurd (congrArg (·.1) (((h Unit ⟨[(false, true)], []⟩ oG oK (fun _ => true) "x" ()).2 (.inr ⟨_, .head _, rfl⟩)).1 _ _ rfl)) (by decide)
theorem wOa5_no : ¬OptionalAttrLaw wOa5 := fun h => absurd (congrArg (·.1) (((h Unit ⟨[(false, false), (false, true)], []⟩ oG oK (fun _ => true) "x" ()).2 (.inr ⟨_, .tail _ (.head _), rfl⟩)).1 _ _ rfl)) (by decide)
theorem wOa6_no : ¬OptionalAttrLaw wOa6 := fun h => absurd (congrArg (·.1) ((h Unit ⟨[], []⟩ oG oK (fun _ => true) "x" ()).1 (by simp) (by simp))) (by decide)
theorem wOa7_no : ¬OptionalAttrLaw wOa7 := fun h => absurd (congrArg (·.1) (((h Unit ⟨[(false, false)], [(false, true), (true, false)]⟩ oG oK (fun _ => true) "x" ()).2 (.inr ⟨_, .tail _ (.head _), rfl⟩)).1 _ _ rfl)) (by decide)
theorem wOa8_no : ¬OptionalAttrLaw wOa8 := fun h => absurd (congrArg (·.1) ((h Unit ⟨[(false, false)], [(true, false)]⟩ oG oK (fun _ => true) "x" ()).1 (by simp) (by simp))) (by decide)

/-! ### `dump`, `__init__`, `pickle.dump`, `pickle.dumps` -/
def okS {ω} : Step ω := fun w s => (.ok (), w, s)
def erS {ω} : Step ω := fun w s => (.error (.user 1), w, s)
def H0 (g : Got) : Hooks Unit := ⟨1, fun n p s => (if n = "persistent_id" then .ok g else .ok (.obj 77), p, s), fun n p s => (.ok (if n = "reducer_override" then some 8 else none), p, s), fun _ _ => okS⟩
/-- No full stop -/
def wDu1 : DumpF := fun H o w s => let r := dump H o w s; (r.1, { r.2.1 with out := r.2.1.out.map List.dropLast }, r.2.2)
/-- The hooks stay after an exception. -/
def wDu2 : DumpF := fun H o w s => let r := dump H o w s; match r.1 with | .error _ => (r.1, { r.2.1 with redOv := some 8 }, r.2.2) | _ => r
/-- A header also in protocol 1 -/
def wDu3 : DumpF := fun H o w s => let r := dump H o w s; if w.proto = 1 then (r.1, { r.2.1 with out := r.2.1.out.map ([0x80, 1] ++ ·) }, r.2.2) else r
/-- Framing stays on. -/
def wDu4 : DumpF := fun H o w s => let r := dump H o w s; (r.1, { r.2.1 with framing := decide (4 ≤ w.proto) }, r.2.2)
/-- `pers_save` is 1. -/
def wDu5 : DumpF := fun H o w s => dump { H with save := fun o _ => H.save o true } o w s
/-- Another object is saved. -/
def wDu6 : DumpF := fun H o w s => dump H (o + 1) w s
/-- The method of the type counts as none also if it is bound to another pickler. -/
def wDu7 : DumpF := fun H o w s => dump { H with getAttr := fun n p s => let r := H.getAttr n p s; (r.1.map fun g => match g with | .method _ n => .method H.self n | g => g, r.2) } o w s
/-- The other lookup has another name. -/
def wDu8 : DumpF := fun H o w s => dump { H with optAttr := fun _ => H.optAttr "dispatch_table" } o w s
/-- A `persistent_id` that cannot be found is none. -/
def wDu9 : DumpF := fun H o w s => dump { H with getAttr := fun n p s => match H.getAttr n p s with | (.error _, p, s) => (.ok (.method H.self 0), p, s) | r => r } o w s
def start0 (n : Nat) : W := { w0 with proto := n, persId := none, redOv := some 8, out := some (if n < 2 then [] else [0x80, n.toUInt8]), framing := decide (4 ≤ n) }
def H1 (sv : Nat → Bool → Step Unit) : Hooks Unit := { H0 (.method 1 4) with save := sv }
theorem dump0 {f : DumpF} (h : DumpLaw f) (sv : Nat → Bool → Step Unit) (n : Nat) :
    (∀ e u s3, sv 6 false (start0 n) () = (.error e, u, s3) → f (H1 sv) 6 { w0 with proto := n } () = (.error e, { u with framing := false, persId := none, redOv := none }, s3)) ∧
    (∀ u s3, sv 6 false (start0 n) () = (.ok (), u, s3) → ∀ b, Shut u b → f (H1 sv) 6 { w0 with proto := n } () = (.ok (), { u with out := some (b ++ [0x2e]), framing := false, persId := none, redOv := none }, s3)) :=
  have k := ((h Unit (H1 sv) 6 { w0 with proto := n } () rfl rfl rfl rfl).2 (.method 1 4) _ _ rfl).2 _ _ _ rfl none (fun _ _ => rfl) (fun _ _ h c => by cases h; exact absurd rfl c) (fun _ h => by cases h) (start0 n) rfl
  ⟨k.1, fun u s3 a b c => (k.2 u s3 a).1 b c⟩
theorem wDu1_no : ¬DumpLaw wDu1 := fun h => absurd (congrArg (·.2.1.out) ((dump0 h (fun _ _ => okS) 1).2 _ _ rfl [] ⟨.inl rfl, rfl⟩)) (by decide +kernel)
theorem wDu2_no : ¬DumpLaw wDu2 := fun h => absurd (congrArg (·.2.1.redOv) ((dump0 h (fun _ _ => erS) 1).1 _ _ _ rfl)) (by decide +kernel)
theorem wDu3_no : ¬DumpLaw wDu3 := fun h => absurd (congrArg (·.2.1.out) ((dump0 h (fun _ _ => okS) 1).2 _ _ rfl [] ⟨.inl rfl, rfl⟩)) (by decide +kernel)
theorem wDu4_no : ¬DumpLaw wDu4 := fun h => absurd (congrArg (·.2.1.framing) ((dump0 h (fun _ _ => okS) 4).2 _ _ rfl _ ⟨.inr rfl, rfl⟩)) (by decide +kernel)
theorem wDu5_no : ¬DumpLaw wDu5 := fun h => absurd (congrArg (·.1) ((dump0 h (fun _ b => if b then erS else okS) 1).2 _ _ rfl [] ⟨.inl rfl, rfl⟩)) (by decide +kernel)
theorem wDu6_no : ¬DumpLaw wDu6 := fun h => absurd (congrArg (·.1) ((dump0 h (fun o _ => if o = 6 then okS else erS) 1).2 _ _ rfl [] ⟨.inl rfl, rfl⟩)) (by decide +kernel)
/-- `save` raises the hook that it finds. -/
def shS : Nat → Bool → Step Unit := fun _ _ w s => (.error (.user ((w.persId.getD 0) * 100 + w.redOv.getD 0)), w, s)
theorem wDu7_no : ¬DumpLaw wDu7 := fun h => absurd (congrArg (·.1) ((((h Unit { H0 (.method 2 4) with save := shS } 6 { w0 with proto := 1 } () rfl rfl rfl rfl).2 (.method 2 4) _ _ rfl).2 _ _ _ rfl (some 4) (fun _ h => by cases h) (fun _ _ h _ => by cases h; rfl) (fun _ h => by cases h) _ rfl).1 _ _ _ rfl)) (by decide +kernel)
theorem wDu8_no : ¬DumpLaw wDu8 := fun h => absurd (congrArg (·.1) ((dump0 h shS 1).1 _ _ _ rfl)) (by decide +kernel)
theorem wDu9_no : ¬DumpLaw wDu9 := fun h => absurd (congrArg (·.1) ((h Unit { H0 (.obj 1) with getAttr := fun _ p s => (.error (.user 1), p, s) } 6 { w0 with proto := 1 } () rfl rfl rfl rfl).1 _ _ _ rfl)) (by decide +kernel)
/-- No check of the mark -/
def wDm1 : DumpMethod := fun d c n w s => dumpMethod d c n { w with running := false } s
/-- The mark stays after an exception. -/
def wDm2 : DumpMethod := fun d c n w s => let r := dumpMethod d c n w s; match r.1 with | .error _ => (r.1, { r.2.1 with running := true }, r.2.2) | _ => r
/-- The buffer is not emptied before. -/
def wDm3 : DumpMethod := fun d c n w s => dumpMethod (fun w' s => d { w' with out := w.out } s) c n w s
/-- The name of the type is dropped. -/
def wDm4 : DumpMethod := fun d c _ w s => dumpMethod d c "Pickler" w s
theorem wDm1_no : ¬DumpMethodLaw wDm1 := fun h => absurd (congrArg (·.1) ((h Unit okS cErr "P" { w0 with running := true } () (fun _ => rfl)).2.1 (by decide) rfl)) (by decide +kernel)
theorem wDm2_no : ¬DumpMethodLaw wDm2 := fun h => absurd (congrArg (·.2.1.running) (((h Unit erS cErr "P" w0 () (fun _ => rfl)).2.2 (by decide) rfl _ rfl).1 _ _ _ rfl)) (by decide +kernel)
theorem wDm3_no : ¬DumpMethodLaw wDm3 := fun h => absurd (congrArg (·.2.2) (((h _ okS cLog "P" { w0 with out := some [1] } [] (fun _ => rfl)).2.2 (by decide) rfl _ rfl).2 _ _ [] 7 rfl (.inl ⟨.inl rfl, rfl⟩) rfl |>.2 _ _ _ rfl)) (by decide +kernel)
theorem wDm4_no : ¬DumpMethodLaw wDm4 := fun h => absurd (congrArg (·.1) ((h Unit okS cErr "Q" { w0 with write := none } () (fun _ => rfl)).1 rfl)) (by decide +kernel)
def tbl : Pub → Unit → Except Exc (Option Nat) × Pub × Unit := fun p s => (.ok (some 4), p, s)
/-- `persistent_id` stays from the call before. -/
def wIn1 : Init := fun a b c t w s => let r := init a b c t w s; (r.1, { r.2.1 with pub := { r.2.1.pub with idAttr := w.pub.idAttr } }, r.2.2)
/-- The file is looked at before the protocol. -/
def wIn2 : Init := fun a b c t w s => init b a c t w s
/-- `dispatch_table` is looked up also if it is set. -/
def wIn3 : Init := fun a b c t w s => init a b (fun w s => let r := c w s; (r.1, { r.2.1 with pub := { r.2.1.pub with dispatch := none } }, r.2.2)) t w s
/-- `fast` stays. -/
def wIn4 : Init := fun a b c t w s => let r := init a b c t w s; (r.1, { r.2.1 with pub := { r.2.1.pub with fast := w.pub.fast } }, r.2.2)
/-- What the failed lookup of `dispatch_table` has set stays. -/
def wIn5 : Init := fun a b c t w s => let r := init a b c (fun p s => match t p s with | (.error e, p, s) => (.ok (some 1000), p, s) | r => r) w s
  if r.2.1.pub.dispatch = some 1000 then (.error (.user 1), { r.2.1 with pub := { r.2.1.pub with dispatch := some 6 } }, r.2.2) else init a b c t w s
/-- The objects that a run with `fast` was in stay. -/
def wIn6 : Init := fun a b c t w s => let r := init a b c t w s; (r.1, { r.2.1 with fastMemo := w.fastMemo }, r.2.2)
def wNew : W := { newPickler with pub := { newPickler.pub with dispatch := some 3, fast := 1 } }
def wOld : W := { w0 with pub := { w0.pub with idAttr := some 5 } }
theorem fresh_new : Fresh wNew { wNew with running := true } := ⟨fun _ => rfl, fun h => absurd rfl h⟩
theorem wIn1_no : ¬InitLaw wIn1 := fun h => by
  have := ((((h Unit okS okS okS tbl wOld ()).2 rfl _ ⟨fun h => absurd h (by decide), fun _ => rfl⟩).2 _ _ rfl).2 _ _ rfl).2 _ _ rfl _ (fun h => absurd h (by decide)) (fun _ => rfl)
  exact absurd (congrArg (·.2.1.pub.idAttr) ((this.2 rfl).2 _ _ _ rfl)) (by decide +kernel)
theorem wIn2_no : ¬InitLaw wIn2 := fun h => absurd (congrArg (·.1) (((h Unit erS (fun w s => (.error (.user 2), w, s)) okS tbl wNew ()).2 rfl _ fresh_new).1 _ _ _ rfl)) (by decide +kernel)
theorem wIn3_no : ¬InitLaw wIn3 := fun h => by
  have := ((((h Unit okS okS okS tbl wNew ()).2 rfl _ fresh_new).2 _ _ rfl).2 _ _ rfl).2 _ _ rfl _ (fun _ => rfl) (fun h => absurd h (by decide))
  exact absurd (congrArg (·.2.1.pub.dispatch) (this.1 3 rfl)) (by decide +kernel)
theorem wIn4_no : ¬InitLaw wIn4 := fun h => by
  have := ((((h Unit okS okS okS tbl wNew ()).2 rfl _ fresh_new).2 _ _ rfl).2 _ _ rfl).2 _ _ rfl _ (fun _ => rfl) (fun h => absurd h (by decide))
  exact absurd (congrArg (·.2.1.pub.fast) (this.1 3 rfl)) (by decide +kernel)
def wNo : W := { newPickler with fastMemo := [8] }
/-- A lookup that sets `dispatch_table` to the object 6 and then raises -/
def tblE : Pub → Unit → Except Exc (Option Nat) × Pub × Unit := fun p s => (.error (.user 1), { p with dispatch := some 6 }, s)
theorem wIn5_no : ¬InitLaw wIn5 := fun h => by
  have := ((((h Unit okS okS okS tblE wNo ()).2 rfl _ ⟨fun _ => rfl, fun h => absurd rfl h⟩).2 _ _ rfl).2 _ _ rfl).2 _ _ rfl _ (fun _ => rfl) (fun h => absurd h (by decide))
  exact absurd (congrArg (·.2.1.pub.dispatch) ((this.2 rfl).1 _ _ _ rfl)) (by decide +kernel)
theorem wIn6_no : ¬InitLaw wIn6 := fun h => by
  have := ((((h Unit okS okS okS tbl wNo ()).2 rfl _ ⟨fun _ => rfl, fun h => absurd rfl h⟩).2 _ _ rfl).2 _ _ rfl).2 _ _ rfl _ (fun _ => rfl) (fun h => absurd h (by decide))
  exact absurd (congrArg (·.2.1.fastMemo) ((this.2 rfl).2 _ _ _ rfl)) (by decide +kernel)
def stW : Step (List Arg) := fun w s => (.ok (), { w with write := some 7 }, s)
def duW (b : Bytes) {ω : Type} : Step ω := fun w s => (.ok (), { w with out := some b }, s)
/-- Nothing is written out at the end. -/
def wMd1 : ModDump := fun a b c d _ s => moduleDump a b c d (fun _ _ p s => (.ok 0, p, s)) s
/-- The exception of `write` is dropped. -/
def wMd2 : ModDump := fun a b c d call s => moduleDump a b c d (fun o x p s => let r := call o x p s; (.ok 0, r.2)) s
/-- The callback is checked before the file. -/
def wMd3 : ModDump := fun a b c d call s => moduleDump a c b d call s
theorem wMd1_no : ¬ModuleDumpLaw wMd1 := fun ⟨n, hn, h⟩ => by
  have := ((((((h _ okS stW okS (duW [1]) cLog []).2 _ _ rfl).2 _ _ rfl).2 _ _ rfl).2 _ _ [1] 7 rfl (.inl ⟨.inl (by obtain ⟨-, -, -, -, -, -, -, -, h, -⟩ := hn; exact h), rfl⟩) rfl).2 _ _ _ rfl)
  exact absurd (congrArg (·.2) this) (by decide +kernel)
theorem wMd2_no : ¬ModuleDumpLaw wMd2 := fun ⟨n, hn, h⟩ => by
  have := ((((((h _ okS (fun w s => (.ok (), { w with write := some 7 }, s)) okS (duW [1]) cErr ()).2 _ _ rfl).2 _ _ rfl).2 _ _ rfl).2 _ _ [1] 7 rfl (.inl ⟨.inl (by obtain ⟨-, -, -, -, -, -, -, -, h, -⟩ := hn; exact h), rfl⟩) rfl).1 _ _ _ rfl)
  exact absurd (congrArg (·.1) this) (by decide +kernel)
theorem wMd3_no : ¬ModuleDumpLaw wMd3 := fun ⟨n, _, h⟩ => absurd (congrArg (·.1) (((h Unit okS erS (fun w s => (.error (.user 2), w, s)) okS cErr ()).2 _ _ rfl).1 _ _ _ rfl)) (by decide +kernel)
/-- The bytes without the last frame -/
def wMs1 : ModDumps := fun a c d s => let r := moduleDumps a c d s; (r.1.map List.dropLast, r.2)
/-- The callback is not checked. -/
def wMs2 : ModDumps := fun a _ d s => moduleDumps a okS d s
/-- An exception of `dump` gives what is there. -/
def wMs3 : ModDumps := fun a c d s => moduleDumps a c (fun w s => let r := d w s; (.ok (), r.2)) s
theorem wMs1_no : ¬ModuleDumpsLaw wMs1 := fun ⟨n, hn, h⟩ => by
  have := ((((h Unit okS okS (duW [1]) ()).2 _ _ rfl).2 _ _ rfl).2 _ _ [1] rfl (.inl ⟨.inl (by obtain ⟨-, -, -, -, -, -, -, -, h, -⟩ := hn; exact h), rfl⟩))
  exact absurd (congrArg (·.1) this) (by decide +kernel)
theorem wMs2_no : ¬ModuleDumpsLaw wMs2 := fun ⟨n, _, h⟩ => absurd (congrArg (·.1) (((h Unit okS erS okS ()).2 _ _ rfl).1 _ _ _ rfl)) (by decide +kernel)
theorem wMs3_no : ¬ModuleDumpsLaw wMs3 := fun ⟨n, _, h⟩ => absurd (congrArg (·.1) ((((h Unit okS okS erS ()).2 _ _ rfl).2 _ _ rfl).1 _ _ _ rfl)) (by decide +kernel)
end PyLean.Pickle.CW
