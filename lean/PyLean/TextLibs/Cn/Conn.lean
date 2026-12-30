import PyLean.TextLibs.Cn.Base

/-! Lib/multiprocessing/connection.py, CPython 3.15.2, the class Connection on a system without _winapi (:396-463), with its laws -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-! ### Numbers as bytes, the first byte the greatest -/
def beVal : T → Nat := fun t => t.foldl (fun n b => n * 256 + b) 0
def be : Nat → Nat → T | 0, _ => [] | k + 1, n => be k (n / 256) ++ [n % 256]
/-- t is the number n in k bytes. -/
def IsBe (k n : Nat) (t : T) : Prop := t.length = k ∧ (∀ b ∈ t, b < 256) ∧ beVal t = n
theorem beVal_snoc (t : T) (b : Nat) : beVal (t ++ [b]) = beVal t * 256 + b := by simp [beVal]
theorem be_is : ∀ {k n}, n < 256 ^ k → IsBe k n (be k n)
  | 0, n, h => ⟨rfl, (by intro b m; cases m), (by simp at h; subst h; rfl)⟩
  | k + 1, n, h => by
    have d : n / 256 < 256 ^ k := Nat.div_lt_of_lt_mul (by rw [Nat.pow_succ, Nat.mul_comm] at h; exact h)
    obtain ⟨a, b, c⟩ := be_is d
    refine ⟨by simp [be, a], fun x m => ?_, by rw [be, beVal_snoc, c]; omega⟩
    rcases List.mem_append.1 m with m | m
    · exact b x m
    · rw [List.mem_singleton.1 m]; exact Nat.mod_lt _ (by decide)
theorem be_one : ∀ {k n t}, IsBe k n t → t = be k n
  | 0, _, t, h => List.length_eq_zero_iff.1 h.1
  | k + 1, n, t, ⟨a, b, c⟩ => by
    rcases List.eq_nil_or_concat t with rfl | ⟨l, x, rfl⟩
    · cases a
    · rw [List.concat_eq_append] at *; rw [beVal_snoc] at c
      have hx : x < 256 := b x (by simp)
      have q : l = be k (n / 256) := be_one ⟨by simpa using a, fun y m => b y (by simp [m]), by omega⟩
      rw [be, ← q, show n % 256 = x by omega]
theorem be_iff {β : Type} {k n : Nat} {K : T → Prop} (h : n < 256 ^ k) : (∀ t, IsBe k n t → K t) ↔ K (be k n) := ⟨fun g => g _ (be_is h), fun g t q => by rw [be_one q]; exact g⟩

/-! ### _close, _send and _recv (:397-426) -/
/-- `f(...)` for a parameter f whose default is the function d of the outside, as it was when the class was made -/
def useOr (d : String) (f : Option V) (l : List V) : L V := match f with | none => fn d l | some f => app f l
def UseOr (d : String) (f : Option V) (l : List V) (w : World) (s : S) (y : R V) : Prop := (∀ g, f = some g → Called g l [] w s y fun v s => y = (.ok v, s)) ∧ (f = none → On (w.ask d l s) y fun v s => y = (.ok v, s))
theorem useOr_iff {d f l w s y} : UseOr d f l w s y ↔ Gives (useOr d f l) w s y := by unfold UseOr useOr; rw [opt_two]; cases f <;> cq
/-- a is self and _close; d is its default, os.close or, with _winapi, _multiprocessing.closesocket. -/
def shutC (d : String) (a : V × Option V) : L V := do let h ← rd a.1 "_handle"; let _ ← useOr d a.2 [h]; return .none
def ShutCAt (d : String) (a : V × Option V) (w : World) (s : S) (y : R V) : Prop := ReadP a.1 "_handle" w s y fun h s => Behind (UseOr d a.2 [h] w s) y fun _ s => y = (.ok .none, s)
theorem shutC_iff {d a w s y} : ShutCAt d a w s y ↔ Gives (shutC d a) w s y := by unfold ShutCAt shutC; exact step_iff (fun _ h => readP_iff h) fun _ _ => behind_iff (fun _ => useOr_iff) fun _ _ => gives_pure
/-- `buf[n:]`: bytes lose the first n of them, an object is asked. -/
def restOfBuf (b : V) (n : Int) : L V := match rawIn b with
  | some t => if kindName b = cs "bytes" ∧ 0 ≤ n then return bytesV (t.drop n.toNat) else fail badShape
  | none => fn "[]" [b, V.list [cls "slice", .int n, .none, .none]]
def RestOfBuf (b : V) (n : Int) (w : World) (s : S) (y : R V) : Prop := (∀ t, rawIn b = some t → (kindName b = cs "bytes" ∧ 0 ≤ n → y = (.ok (bytesV (t.drop n.toNat)), s)) ∧ (¬(kindName b = cs "bytes" ∧ 0 ≤ n) → y = (.error badShape, s))) ∧
  (rawIn b = none → On (w.ask "[]" [b, V.list [.meth (cs "slice"), .int n, .none, .none]] s) y fun v s => y = (.ok v, s))
theorem restOfBuf_iff {b n w s y} : RestOfBuf b n w s y ↔ Gives (restOfBuf b n) w s y := by
  unfold RestOfBuf restOfBuf; rw [opt_two]; cases rawIn b with
  | some t => exact gives_if gives_pure gives_raise
  | none => cq
structure SendAll where
  self : V
  buf : V
  write : Option V := none
/-- One turn of `while True:`; p is remaining and buf. -/
def sendTurn (a : SendAll) (p : Int × V) : L ((Int × V) ⊕ V) := do
  let h ← rd a.self "_handle"; let r ← useOr "os.write" a.write [h, p.2]; let n ← lift (intL r)
  if p.1 - n = 0 then return .inr .none else do let b ← restOfBuf p.2 n; return .inl (p.1 - n, b)
def SendTurn (a : SendAll) (w : World) (p : Int × V) (s : S) (y : R ((Int × V) ⊕ V)) : Prop := ReadP a.self "_handle" w s y fun h s => Behind (UseOr "os.write" a.write [h, p.2] w s) y fun r s => IntIs r s y fun n s =>
  (p.1 - n = 0 → y = (.ok (.inr .none), s)) ∧ (¬p.1 - n = 0 → Behind (RestOfBuf p.2 n w s) y fun b s => y = (.ok (.inl (p.1 - n, b)), s))
theorem sendTurn_iff {a w} (p s y) : SendTurn a w p s y ↔ Gives (sendTurn a p) w s y := by
  unfold SendTurn sendTurn; refine step_iff (fun _ h => readP_iff h) fun _ _ => behind_iff (fun _ => useOr_iff) fun _ _ => ?_
  cq; exact behind_iff (fun _ => restOfBuf_iff) fun _ _ => gives_pure
def sendAll (a : SendAll) : L V := do let n ← lift (lenZ a.buf); loop (sendTurn a) (n, a.buf)
def SendAllAt (a : SendAll) (w : World) (s : S) (y : R V) : Prop := LenZ a.buf w s y fun n s => Runs (SendTurn a w) (n, a.buf) s y
theorem sendAll_iff {a w s y} : SendAllAt a w s y ↔ Gives (sendAll a) w s y := by unfold SendAllAt sendAll; cq; exact gives_loop sendTurn_iff
structure RecvAll where
  self : V
  size : Int
  read : Option V := none
/-- One turn of `while remaining > 0:` for the buffer b and the handle h; m is remaining. -/
def recvTurn (a : RecvAll) (b h : V) (m : Int) : L (Int ⊕ V) := do
  if m ≤ 0 then return .inr b else do
    let c ← useOr "os.read" a.read [h, .int (if m < 65536 then m else 65536)]; let n ← lift (lenZ c)
    if n = 0 then do if m = a.size then fail (builtinX "EOFError" [] []) else fail (osErr "got end of file during message") else do let _ ← me b "write" [c]; return .inl (m - n)
def RecvTurn (a : RecvAll) (b h : V) (w : World) (m : Int) (s : S) (y : R (Int ⊕ V)) : Prop := (m ≤ 0 → y = (.ok (.inr b), s)) ∧ (¬m ≤ 0 → Behind (UseOr "os.read" a.read [h, .int (if m < 65536 then m else 65536)] w s) y fun c s => LenZ c w s y fun n s =>
  (n = 0 → (m = a.size → y = (.error (builtinX "EOFError" [] []), s)) ∧ (¬m = a.size → y = (.error (osErr "got end of file during message"), s))) ∧ (¬n = 0 → MethK b "write" [c] [] w s y fun _ s => y = (.ok (.inl (m - n)), s)))
theorem recvTurn_iff {a b h w} (m s y) : RecvTurn a b h w m s y ↔ Gives (recvTurn a b h m) w s y := by
  unfold RecvTurn recvTurn; refine gives_if gives_pure (behind_iff (fun _ => useOr_iff) fun _ _ => ?_); cq
def recvAll (a : RecvAll) : L V := do let b ← fn "io.BytesIO"; let h ← rd a.self "_handle"; loop (recvTurn a b h) a.size
def RecvAllAt (a : RecvAll) (w : World) (s : S) (y : R V) : Prop := On (w.ask "io.BytesIO" [] s) y fun b s => ReadP a.self "_handle" w s y fun h s => Runs (RecvTurn a b h w) a.size s y
theorem recvAll_iff {a w s y} : RecvAllAt a w s y ↔ Gives (recvAll a) w s y := by unfold RecvAllAt recvAll; cq; exact gives_loop recvTurn_iff

/-! ### _send_bytes, _recv_bytes, _poll (:428-463) -/
/-- a is self and buf. -/
def frameOut (a : V × V) : L V := do
  let n ← lift (lenZ a.2)
  if 0x7fffffff < n then do let _ ← me a.1 "_send" [bytesV [255, 255, 255, 255]]; let _ ← me a.1 "_send" [bytesV (be 8 n.toNat)]; let _ ← me a.1 "_send" [a.2]; return .none else do
    if 16384 < n then do let _ ← me a.1 "_send" [bytesV (be 4 n.toNat)]; let _ ← me a.1 "_send" [a.2]; return .none else do
      let p ← rd a.1 "_send"; let b ← lift (plusM "+" (bytesV (be 4 n.toNat)) a.2); let _ ← app p [b]; return .none
/-- The head of a frame of n bytes is `!i` or, behind -1, `!Q`; a length is no negative number and below 2**64. -/
def FrameOutAt (a : V × V) (w : World) (s : S) (y : R V) : Prop := LenZ a.2 w s y fun n s =>
  (0x7fffffff < n → MethK a.1 "_send" [bytesV [255, 255, 255, 255]] [] w s y fun _ s => MethK a.1 "_send" [bytesV (be 8 n.toNat)] [] w s y fun _ s => MethK a.1 "_send" [a.2] [] w s y fun _ s => y = (.ok .none, s)) ∧
  (¬0x7fffffff < n → (16384 < n → MethK a.1 "_send" [bytesV (be 4 n.toNat)] [] w s y fun _ s => MethK a.1 "_send" [a.2] [] w s y fun _ s => y = (.ok .none, s)) ∧
    (¬16384 < n → ReadP a.1 "_send" w s y fun p s => PlusAt "+" (bytesV (be 4 n.toNat)) a.2 w s y fun b s => Called p [b] [] w s y fun _ s => y = (.ok .none, s)))
theorem frameOut_iff {a w s y} : FrameOutAt a w s y ↔ Gives (frameOut a) w s y := by unfold FrameOutAt frameOut; cq
/-- What be is: for a length that fits, the one row of k bytes whose number is n. -/
def HeadLaw : Prop := ∀ k n t, n < 256 ^ k → (t = be k n ↔ IsBe k n t)
theorem headLaw : HeadLaw := fun _ _ _ h => ⟨fun e => by rw [e]; exact be_is h, be_one⟩
/-- `struct.unpack('!i', v)` or '!Q' for bytes v; k is 4 or 8. -/
def headM (k : Nat) (v : V) : M Int := match rawIn v with
  | some t => if t.length = k then return (if k = 4 ∧ 2 ^ 31 ≤ beVal t then (beVal t : Int) - 2 ^ 32 else beVal t) else raise (builtinX "error" [] (cs "unpack requires a buffer of " ++ (Bd.num k ++ cs " bytes")))
  | none => raise badShape
def HeadIs {β : Type} (k : Nat) (v : V) (s : S) (y : R β) (K : Int → S → Prop) : Prop := (∀ t, rawIn v = some t → (t.length = k → (k = 4 ∧ 2 ^ 31 ≤ beVal t → K ((beVal t : Int) - 2 ^ 32) s) ∧ (¬(k = 4 ∧ 2 ^ 31 ≤ beVal t) → K (beVal t) s)) ∧
  (¬t.length = k → y = (.error (builtinX "error" [] (cs "unpack requires a buffer of " ++ (Bd.num k ++ cs " bytes"))), s))) ∧ (rawIn v = none → y = (.error badShape, s))
theorem head_iff {β : Type} {k v} {w : World} {s} {y : R β} {K} {k' : Int → S → R β} (h : ∀ i s, K i s ↔ y = k' i s) : HeadIs k v s y K ↔ y = Then (headM k v w s) k' := by
  unfold HeadIs headM; rw [opt_two]; cases rawIn v with
  | none => exact Iff.rfl
  | some t =>
    dsimp only; rw [ite_run, then_ite]; refine if_iff ?_ Iff.rfl
    by_cases e : k = 4 ∧ 2 ^ 31 ≤ beVal t
    · rw [ite_eq_left e]; exact Iff.trans ⟨fun g => g.1 e, fun g => ⟨fun _ => g, fun n => absurd e n⟩⟩ (h _ _)
    · rw [ite_eq_right e]; exact Iff.trans ⟨fun g => g.2 e, fun g => ⟨fun n => absurd n e, fun _ => g⟩⟩ (h _ _)
/-- `n > v` -/
def overM (n : Int) (v : V) : M Bool := rightM ">" "<" (fun q => decide (q < (n : Rat))) true n v
def OverAt {β : Type} (n : Int) (v : V) (w : World) (s : S) (y : R β) (K : Bool → S → Prop) : Prop := Right ">" "<" (fun q => decide (q < (n : Rat))) true n v w s y K
def frameRest (o m : V) (z : Int) : L V := do
  if m = .none then do let v ← me o "_recv" [.int z]; return v else do if (← lift (overM z m)) = true then return .none else do let v ← me o "_recv" [.int z]; return v
def FrameRest (o m : V) (z : Int) (w : World) (s : S) (y : R V) : Prop := (m = .none → MethK o "_recv" [.int z] [] w s y fun v s => y = (.ok v, s)) ∧
  (¬m = .none → OverAt z m w s y fun b s => (b = true → y = (.ok .none, s)) ∧ (¬b = true → MethK o "_recv" [.int z] [] w s y fun v s => y = (.ok v, s)))
theorem frameRest_iff {o m z w s y} : FrameRest o m z w s y ↔ Gives (frameRest o m z) w s y := by unfold FrameRest frameRest OverAt overM; cq
/-- a is self and maxsize. -/
def frameIn (a : V × Option V) : L V := do
  let z ← lift (headM 4 (← me (← me a.1 "_recv" [.int 4]) "getvalue"))
  if z = -1 then do let z ← lift (headM 8 (← me (← me a.1 "_recv" [.int 8]) "getvalue")); frameRest a.1 (dflt a.2 .none) z else frameRest a.1 (dflt a.2 .none) z
def FrameInAt (a : V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ m, Arg a.2 .none m → MethK a.1 "_recv" [.int 4] [] w s y fun b s => MethK b "getvalue" [] [] w s y fun v s => HeadIs 4 v s y fun z s =>
  (z = -1 → MethK a.1 "_recv" [.int 8] [] w s y fun b s => MethK b "getvalue" [] [] w s y fun v s => HeadIs 8 v s y fun z s => FrameRest a.1 m z w s y) ∧ (¬z = -1 → FrameRest a.1 m z w s y)
theorem frameIn_iff {a w s y} : FrameInAt a w s y ↔ Gives (frameIn a) w s y := by
  unfold FrameInAt frameIn; rw [one_iff fun _ => arg_iff]
  repeat' first | cp1 | exact frameRest_iff | with_reducible refine step_iff (fun _ h => head_iff h) fun _ _ => ?_
/-- a is self and timeout. -/
def pollW (a : V × V) : L V := do let l ← lift (newOf [a.1]); let r ← fn "wait" [l, a.2]; if (← is r) = true then return .bool true else return .bool false
def PollWAt (a : V × V) (w : World) (s : S) (y : R V) : Prop := NewOf [a.1] s y fun l s => On (w.ask "wait" [l, a.2] s) y fun r s => Truth r w s y fun b s => (b = true → y = (.ok (.bool true), s)) ∧ (¬b = true → y = (.ok (.bool false), s))
theorem pollW_iff {a w s y} : PollWAt a w s y ↔ Gives (pollW a) w s y := by unfold PollWAt pollW; refine step_iff (fun _ h => newOf_iff h) fun _ _ => ?_; cq
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn
