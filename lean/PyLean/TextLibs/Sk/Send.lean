import PyLean.TextLibs.Sk.Net

/-! Lib/socket.py:352-420, 434-468: _sendfile_zerocopy and _sendfile_use_send. Each is a loop of any length, so its law is one of what a turn does, `LoopFrom`; what stands before the loop is the first turn. -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)
open PyLean.Binary64 (F64)

/-! ### Numbers, and the `finally:` of a loop -/
def noPlusX (op : String) (v u : V) : X := match v with | .str _ => typeX (cs "can only concatenate str (not \"" ++ (kindName u ++ cs "\") to str")) | v => typeX (cs ("unsupported operand type(s) for " ++ op ++ ": '") ++ (kindName v ++ (cs "' and '" ++ (kindName u ++ cs "'"))))
/-- `v + u` or `v += u`, by op, for an int or a bool u with the number n. -/
def plusBy (op : String) (v u : V) (n : Int) : M V := if isObj v = true then call op [v, u] else match numOf v with | some i => return .int (i + n) | none => match fltOf v with | some x => return fltV (F64.add x (F64.ofInt n)) | none => raise (noPlusX op v u)
def PlusBy {β : Type} (op : String) (v u : V) (n : Int) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop := (isObj v = true → On (w.ask op [v, u] s) y K) ∧ (¬isObj v = true →
  (∀ i, numOf v = some i → K (.int (i + n)) s) ∧ (numOf v = none → (∀ x, fltOf v = some x → K (fltV (F64.add x (F64.ofInt n))) s) ∧ (fltOf v = none → y = (.error (noPlusX op v u), s))))
theorem plusBy_iff {β : Type} {op v u n w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : PlusBy op v u n w s y K ↔ y = Then (plusBy op v u n w s) k := by
  unfold PlusBy plusBy; rw [ite_run, then_ite]; refine if_iff (on_iff h) ?_
  rw [opt_two, opt_two]; cases numOf v with
  | some i => exact h _ _
  | none => cases fltOf v with | some x => exact h _ _ | none => exact Iff.rfl
/-- A turn m of a loop inside `try: … finally: f`: f runs when the loop is over and when the turn raises, not between two turns. The end gives v. -/
def settle {σ : Type} (f : M V) (v : V) (m : M (Option σ)) : M (σ ⊕ V) := fun w s => match m w s with
  | (.ok (some a), s) => (.ok (.inl a), s)
  | (.ok none, s) => Then (f w s) fun _ s => (.ok (.inr v), s)
  | (.error e, s) => Then (f w s) fun _ s => (.error e, s)
def Settle {σ : Type} (F : S → (S → Prop) → Prop) (v : V) (A : R (Option σ) → Prop) (r : R (σ ⊕ V)) : Prop := ∀ x, A x → (∀ a s, x = (.ok (some a), s) → r = (.ok (.inl a), s)) ∧
  (∀ s, x = (.ok none, s) → F s fun s => r = (.ok (.inr v), s)) ∧ (∀ e s, x = (.error e, s) → F s fun s => r = (.error e, s))
theorem settle_iff {σ : Type} {F : S → (S → Prop) → Prop} {f : M V} {v : V} {A : R (Option σ) → Prop} {m : M (Option σ)} {w s} {r : R (σ ⊕ V)} (hA : ∀ x, A x ↔ x = m w s)
    (hF : ∀ s K (k : S → R (σ ⊕ V)), (∀ s, K s ↔ r = k s) → (F s K ↔ r = Then (f w s) fun _ s => k s)) : Settle F v A r ↔ r = settle f v m w s := by
  unfold Settle settle; rw [one_iff hA]; rcases m w s with ⟨e | a | _, s⟩
  · exact Iff.trans ⟨fun g => g.2.2 e s rfl, fun g => ⟨fun _ _ q => (by cases q), fun _ q => (by cases q), fun _ _ q => by cases q; exact g⟩⟩ (hF _ _ _ fun _ => Iff.rfl)
  · exact Iff.trans ⟨fun g => g.2.1 s rfl, fun g => ⟨fun _ _ q => (by cases q), fun _ q => (by cases q; exact g), fun _ _ q => by cases q⟩⟩ (hF _ _ _ fun _ => Iff.rfl)
  · exact ⟨fun g => g.1 _ s rfl, fun g => ⟨fun _ _ q => (by cases q; exact g), fun _ q => (by cases q), fun _ _ q => by cases q⟩⟩
/-- `min(count - total, block)` for a count that is not 0; without a count the block stays. -/
def nextBlock (c : Int) (total block : Int) : Int := if c = 0 then block else if c - total ≤ block then c - total else block
def Block (c total block b : Int) : Prop := (c = 0 → b = block) ∧ (¬c = 0 → (c - total ≤ block → b = c - total) ∧ (¬c - total ≤ block → b = block))
theorem block_iff {c t b u} : Block c t b u ↔ u = nextBlock c t b := by unfold Block nextBlock; by_cases h : c = 0 <;> by_cases g : c - t ≤ b <;> simp [h, g]
/-- count is None or an int; None counts as 0, which is no limit either. -/
def countOf (v : V) : Option Int := if v = .none then some 0 else numOf v
structure SendArgs where
  self : V
  file : V
  offset : Option V := none
  count : Option V := none

/-! ### _sendfile_use_send (:434-468) -/
/-- What the loop goes with: file.read and self.send as they were read before, the block, the bytes sent, and the memoryview that is not sent yet -/
structure Going where
  read : V
  send : V
  block : Int
  total : Int := 0
  data : Option T := none
deriving DecidableEq
def viewV (t : T) : V := .dict (V.list [.meth (cs "memoryview"), .str t])
def noBlockX : X := valueX (cs "non-blocking sockets are not supported")
/-- The last steps before the loop: file.read and self.send are looked up once. -/
def begins (a : SendArgs) (count : V) : M (Option Going ⊕ V) := match countOf count with
  | none => raise badShape
  | some c => do let r ← readP a.file "read"; let g ← readP a.self "send"; return .inl (some { read := r, send := g, block := if c = 0 then 8192 else min c 8192 })
def BeginsAt (a : SendArgs) (count : V) (w : World) (r : R (Option Going ⊕ V)) (s : S) : Prop := (countOf count = none → r = (.error badShape, s)) ∧ ∀ c, countOf count = some c → ReadP a.file "read" w s r fun f s => ReadP a.self "send" w s r fun g s =>
  ∀ b : Int, (c = 0 → b = 8192) ∧ (¬c = 0 → b = min c 8192) → r = (.ok (.inl (some { read := f, send := g, block := b, total := 0, data := none })), s)
theorem opt_one {α : Type} {o : Option α} {A : Prop} {B : α → Prop} : ((o = none → A) ∧ ∀ a, o = some a → B a) ↔ (match o with | none => A | some a => B a) := by cases o <;> simp
theorem begins_iff {a c w r s} : BeginsAt a c w r s ↔ r = begins a c w s := by
  unfold BeginsAt begins; rw [opt_one]; cases countOf c with
  | none => exact Iff.rfl
  | some c =>
    dsimp only; simp only [bind_run]; refine readP_iff fun f _ => readP_iff fun g s => ?_
    exact one_iff (P := fun b => b = if c = 0 then 8192 else min c 8192) (Q := fun b => r = (.ok (.inl (some { read := f, send := g, block := b, total := 0, data := none })), s)) (fun _ => Iff.rfl) |> fun h => (forall_congr' fun b => imp_congr pick_iff Iff.rfl).trans h
def useStart (P : Plat) (a : SendArgs) : M (Option Going ⊕ V) := do
  let offset := dflt a.offset (.int 0); let count := dflt a.count .none
  let _ ← meth a.self "_check_sendfile_params" [a.file, offset, count]
  if (← eqP P (← meth a.self "gettimeout") (.int 0)) = true then raise noBlockX
  else if (← truthM offset) = true then do let _ ← meth a.file "seek" [offset]; begins a count else begins a count
def UseStart (P : Plat) (a : SendArgs) (w : World) (s : S) (r : R (Option Going ⊕ V)) : Prop := ∀ offset, Arg a.offset (.int 0) offset → ∀ count, Arg a.count .none count →
  Meth a.self "_check_sendfile_params" [a.file, offset, count] w s r fun _ s => Meth a.self "gettimeout" [] w s r fun t s => EqP P t (.int 0) w s r fun b s => (b = true → r = (.error (valueX (cs "non-blocking sockets are not supported")), s)) ∧ (¬b = true →
    Truth offset w s r fun b s => (b = true → Meth a.file "seek" [offset] w s r fun _ s => BeginsAt a count w r s) ∧ (¬b = true → BeginsAt a count w r s))
theorem useStart_iff {P a w s r} : UseStart P a w s r ↔ r = useStart P a w s := by
  unfold UseStart useStart; rw [one_iff fun _ => arg_iff, one_iff fun _ => arg_iff]; simp only [bind_run, ite_run]
  exact meth_iff fun _ _ => meth_iff fun _ _ => eqP_iff fun _ _ => if_iff Iff.rfl (truth_iff fun _ _ => if_iff (meth_iff fun _ _ => begins_iff) begins_iff)
def noViewX (k : Kinds) (v : V) : X := typeX (cs "memoryview: a bytes-like object is required, not '" ++ (k.of v ++ cs "'"))
/-- `d[n:]` -/
def from_ (d : T) (n : Int) : T := if 0 ≤ n then d.drop n.toNat else d.drop (d.length + n).toNat
/-- One read, or one send() of what is not sent yet; none: the loop is over. -/
def useTurn (k : Kinds) (c : Int) (g : Going) : M (Option Going) := match g.data with
  | none =>
    let b := nextBlock c g.total g.block
    if ¬c = 0 ∧ b ≤ 0 then return none else do
      let v ← callV g.read [.int b]
      match rawIn v with | none => raise (noViewX k v) | some t => if t = [] then return none else return some { g with block := b, data := some t }
  | some d => do match ← tryE (callV g.send [viewV d]) ["BlockingIOError"] with
    | .inl _ => return some g
    | .inr v => match numOf v with | none => raise badShape | some n => return some { g with total := g.total + n, data := if n < d.length then some (from_ d n) else none }
def UseTurn (k : Kinds) (c : Int) (g : Going) (w : World) (s : S) (x : R (Option Going)) : Prop :=
  (g.data = none → ∀ b, Block c g.total g.block b → (¬c = 0 ∧ b ≤ 0 → x = (.ok none, s)) ∧ (¬(¬c = 0 ∧ b ≤ 0) → Called g.read [.int b] [] w s x fun v s =>
    (rawIn v = none → x = (.error (typeX (cs "memoryview: a bytes-like object is required, not '" ++ (k.of v ++ cs "'"))), s)) ∧ ∀ t, rawIn v = some t → (t = [] → x = (.ok none, s)) ∧ (¬t = [] → x = (.ok (some { g with block := b, data := some t }), s)))) ∧
  ∀ d, g.data = some d → Attempt (fun r => Called g.send [viewV d] [] w s r fun v s => r = (.ok v, s)) ["BlockingIOError"] x (fun _ s => x = (.ok (some g), s)) fun v s => (numOf v = none → x = (.error badShape, s)) ∧
    ∀ n, numOf v = some n → ((n < d.length → x = (.ok (some { g with total := g.total + n, data := some (from_ d n) }), s)) ∧ (¬n < d.length → x = (.ok (some { g with total := g.total + n, data := none }), s)))
theorem useTurn_iff {k c g w s x} : UseTurn k c g w s x ↔ x = useTurn k c g w s := by
  unfold UseTurn useTurn; rw [opt_one]; cases g.data with
  | none =>
    dsimp only; rw [one_iff fun _ => block_iff, ite_run]; refine if_iff Iff.rfl ?_; rw [bind_run]; refine called_iff fun v s => ?_
    rw [opt_one]; cases rawIn v with | none => exact Iff.rfl | some t => dsimp only; rw [ite_run]; exact if_iff Iff.rfl Iff.rfl
  | some d =>
    dsimp only; simp only [bind_run, tryE_run]; refine attempt_iff (fun _ => called_end) (fun _ _ => Iff.rfl) fun v s => ?_
    rw [opt_one]; cases numOf v with | none => exact Iff.rfl | some n => dsimp only; by_cases h : n < d.length <;> simp [h] <;> exact Iff.rfl
/-- The `finally:` -/
def useEnd (file offset : V) (total : Int) : M V := if 0 < total then do if (← hasM file "seek") = true then do let f ← readP file "seek"; callV f [← plusBy "+" offset (.int total) total] else return .none else return .none
def UseEnd {β : Type} (file offset : V) (total : Int) (w : World) (y : R β) (s : S) (K : S → Prop) : Prop := (0 < total → Ut.Has file "seek" w s y fun b s => (b = true → ReadP file "seek" w s y fun f s => PlusBy "+" offset (.int total) total w s y fun v s => Called f [v] [] w s y fun _ s => K s) ∧ (¬b = true → K s)) ∧ (¬0 < total → K s)
theorem useEnd_iff {β : Type} {f o t w} {y : R β} (s K) (k : S → R β) (h : ∀ s, K s ↔ y = k s) : UseEnd f o t w y s K ↔ y = Then (useEnd f o t w s) fun _ s => k s := by
  unfold UseEnd useEnd; simp only [bind_run, ite_run, then_then, then_ite, pure_run, then_ok]
  exact if_iff (has_iff fun _ _ => if_iff (readP_iff fun _ _ => plusBy_iff fun _ _ => called_iff fun _ _ => h _) (h _)) (h _)
def useStep (P : Plat) (k : Kinds) (a : SendArgs) : Option Going → M (Option Going ⊕ V)
  | none => useStart P a
  | some g => settle (useEnd a.file (dflt a.offset (.int 0)) g.total) (.int g.total) (do match ← useTurn k ((countOf (dflt a.count .none)).getD 0) g with | none => return none | some g => return some (some g))
def UseAt (P : Plat) (k : Kinds) (a : SendArgs) (w : World) : Option Going → S → R (Option Going ⊕ V) → Prop
  | none, s, r => UseStart P a w s r
  | some g, s, r => ∀ offset, Arg a.offset (.int 0) offset → ∀ count, Arg a.count .none count → ∀ c, c = (countOf count).getD 0 → Settle (UseEnd a.file offset g.total w r) (.int g.total)
      (fun x => ∀ z, UseTurn k c g w s z → (∀ e s, z = (.error e, s) → x = (.error e, s)) ∧ (∀ s, z = (.ok none, s) → x = (.ok none, s)) ∧ ∀ g s, z = (.ok (some g), s) → x = (.ok (some (some g)), s)) r
theorem useStep_iff {P k a} : ∀ w g s r, UseAt P k a w g s r ↔ r = useStep P k a g w s
  | _, none, _, _ => useStart_iff
  | w, some g, s, r => by
    unfold UseAt useStep; dsimp only; rw [one_iff fun _ => arg_iff, one_iff fun _ => arg_iff, one_iff fun _ => Iff.rfl]
    refine settle_iff (fun x => ?_) fun s K k h => useEnd_iff s K k h
    rw [one_iff fun _ => useTurn_iff, bind_run]; rcases useTurn k _ g w s with ⟨e | _ | g, s⟩
    · exact ⟨fun l => l.1 _ _ rfl, fun l => ⟨fun _ _ q => (by cases q; exact l), fun _ q => (by cases q), fun _ _ q => by cases q⟩⟩
    · exact ⟨fun l => l.2.1 _ rfl, fun l => ⟨fun _ _ q => (by cases q), fun _ q => (by cases q; exact l), fun _ _ q => by cases q⟩⟩
    · exact ⟨fun l => l.2.2 _ _ rfl, fun l => ⟨fun _ _ q => (by cases q), fun _ q => (by cases q), fun _ _ q => by cases q; exact l⟩⟩
/-- `_sendfile_use_send` with a bound for the number of its turns -/
def useSend (a : Plat × Kinds × SendArgs) (n : Nat) : World → S → Option (R V) := loopM (useStep a.1 a.2.1 a.2.2) n none

/-! ### _sendfile_zerocopy (:352-420) -/
structure ZeroArgs extends SendArgs where
  func : V
  giveUp : V
structure Zero where
  fileno : V
  select : V
  timeout : V
  offset : V
  block : Int
  total : Int := 0
deriving DecidableEq
/-- `raise giveup_exc_type(err)` -/
def give (g : V) (e : X) {α : Type} : M α := do raiseV (← callV g [excObj e])
def GiveUp {β : Type} (g : V) (e : X) (w : World) (s : S) (y : R β) : Prop := Called g [excObj e] [] w s y fun x s => Raised x s y
theorem giveUp_iff {β : Type} {g e w s} {y : R β} : GiveUp g e w s y ↔ y = (give g e : M β) w s := by unfold GiveUp give; rw [bind_run]; exact called_iff fun _ _ => raised_iff
theorem give_then {α β : Type} {g e w s} {k : α → S → R β} : Then ((give g e : M α) w s) k = (give g e : M β) w s := by unfold give; simp only [bind_run, then_then, raiseV_then]
/-- The selector l is told of the socket, and its select is looked up once. -/
def watch (a : ZeroArgs) (m sockno n t l : V) (b : Int) : M (Option Zero ⊕ V) := do
  let r ← readP l "register"; let _ ← callV r [sockno, ← readP m "EVENT_WRITE"]; let q ← readP l "select"
  return .inl (some { fileno := n, select := q, timeout := t, offset := dflt a.offset (.int 0), block := b })
def Watch (offset m sockno n t : V) (b : Int) (w : World) (r : R (Option Zero ⊕ V)) (l : V) (s : S) : Prop := ReadP l "register" w s r fun g s => ReadP m "EVENT_WRITE" w s r fun e s => Called g [sockno, e] [] w s r fun _ s => ReadP l "select" w s r fun q s =>
  r = (.ok (.inl (some { fileno := n, select := q, timeout := t, offset := offset, block := b, total := 0 })), s)
theorem watch_iff {a m q n t b w r l s} : Watch (dflt a.offset (.int 0)) m q n t b w r l s ↔ r = watch a m q n t l b w s := by
  unfold Watch watch; simp only [bind_run]; exact readP_iff fun _ _ => readP_iff fun _ _ => called_iff fun _ _ => readP_iff fun _ _ => Iff.rfl
/-- The first block for a count c and a size z: at most 1 GiB -/
def firstBlock (c z : Int) : Int := min (if c = 0 then z else c) (2 ^ 30)
theorem first_iff {c z b : Int} : ((c = 0 → b = min z 1073741824) ∧ (¬c = 0 → b = min c 1073741824)) ↔ b = firstBlock c z := by unfold firstBlock; by_cases h : c = 0 <;> simp [h]
/-- What stands behind the look at the file: n is its descriptor, size what os.fstat() says and m the module selectors. -/
def zeroReady (P : Plat) (a : ZeroArgs) (m sockno n size : V) : M (Option Zero ⊕ V) := do
  match countOf (dflt a.count .none), numOf size with
  | some c, some z => do
    let t ← meth a.self "gettimeout"
    if (← eqP P t (.int 0)) = true then raise noBlockX
    else if (← hasM m "PollSelector") = true then do watch a m sockno n t (← meth m "PollSelector") (firstBlock c z) else do watch a m sockno n t (← meth m "SelectSelector") (firstBlock c z)
  | _, _ => raise badShape
def ZeroReady (P : Plat) (offset count self m sockno n size : V) (w : World) (s : S) (r : R (Option Zero ⊕ V)) : Prop :=
  (∀ c z, countOf count = some c → numOf size = some z → ∀ b, (c = 0 → b = min z 1073741824) ∧ (¬c = 0 → b = min c 1073741824) →
    Meth self "gettimeout" [] w s r fun t s => EqP P t (.int 0) w s r fun e s => (e = true → r = (.error (valueX (cs "non-blocking sockets are not supported")), s)) ∧ (¬e = true →
      Ut.Has m "PollSelector" w s r fun h s => (h = true → Meth m "PollSelector" [] w s r (Watch offset m sockno n t b w r)) ∧ (¬h = true → Meth m "SelectSelector" [] w s r (Watch offset m sockno n t b w r)))) ∧
  (countOf count = none ∨ numOf size = none → r = (.error badShape, s))
theorem zeroReady_iff {P a m q n z w s r} : ZeroReady P (dflt a.offset (.int 0)) (dflt a.count .none) a.self m q n z w s r ↔ r = zeroReady P a m q n z w s := by
  unfold ZeroReady zeroReady; cases countOf (dflt a.count .none) with
  | none => exact ⟨fun g => g.2 (.inl rfl), fun g => ⟨fun _ _ e => (by cases e), fun _ => g⟩⟩
  | some c => cases numOf z with
    | none => exact ⟨fun g => g.2 (.inr rfl), fun g => ⟨fun _ _ _ e => (by cases e), fun _ => g⟩⟩
    | some i =>
      refine Iff.trans ⟨fun g => g.1 c i rfl rfl, fun g => ⟨fun _ _ a b => (by cases a; cases b; exact g), fun e => by rcases e with e | e <;> cases e⟩⟩ ?_
      rw [one_iff fun _ => first_iff]; dsimp only; simp only [bind_run, ite_run]
      exact meth_iff fun _ _ => eqP_iff fun _ _ => if_iff Iff.rfl (has_iff fun _ _ => if_iff (meth_iff fun _ _ => watch_iff) (meth_iff fun _ _ => watch_iff))
def zeroStart (P : Plat) (a : ZeroArgs) : M (Option Zero ⊕ V) := do
  let m ← call "import" [st "selectors"]
  let _ ← meth a.self "_check_sendfile_params" [a.file, dflt a.offset (.int 0), dflt a.count .none]
  let q ← meth a.self "fileno"
  match ← tryE (meth a.file "fileno") ["AttributeError", "UnsupportedOperation"] with
  | .inl e => give a.giveUp e
  | .inr n => do match ← tryE (do readP (← call "os.fstat" [n]) "st_size") ["OSError"] with
    | .inl e => give a.giveUp e
    | .inr z => do if (← truthM z) = true then zeroReady P a m q n z else return .inr (.int 0)
def ZeroStart (P : Plat) (a : ZeroArgs) (w : World) (s : S) (r : R (Option Zero ⊕ V)) : Prop := ∀ offset, Arg a.offset (.int 0) offset → ∀ count, Arg a.count .none count →
  On (w.ask "import" [.str (cs "selectors")] s) r fun m s => Meth a.self "_check_sendfile_params" [a.file, offset, count] w s r fun _ s => Meth a.self "fileno" [] w s r fun q s =>
  Attempt (fun x => Meth a.file "fileno" [] w s x fun v s => x = (.ok v, s)) ["AttributeError", "UnsupportedOperation"] r (fun e s => GiveUp a.giveUp e w s r) fun n s =>
  Attempt (fun x => On (w.ask "os.fstat" [n] s) x fun v s => ReadP v "st_size" w s x fun z s => x = (.ok z, s)) ["OSError"] r (fun e s => GiveUp a.giveUp e w s r) fun z s =>
  Truth z w s r fun b s => (b = true → ZeroReady P offset count a.self m q n z w s r) ∧ (¬b = true → r = (.ok (.inr (.int 0)), s))
theorem zeroStart_iff {P a w s r} : ZeroStart P a w s r ↔ r = zeroStart P a w s := by
  unfold ZeroStart zeroStart; rw [one_iff fun _ => arg_iff, one_iff fun _ => arg_iff]; simp only [bind_run, ite_run, tryE_run]
  exact on_iff fun _ _ => meth_iff fun _ _ => meth_iff fun _ _ => attempt_iff (fun _ => meth_last) (fun _ _ => giveUp_iff) fun _ _ =>
    attempt_iff (fun _ => on_iff fun _ _ => (readP_iff fun _ _ => Iff.rfl).trans (by rw [then_pure])) (fun _ _ => giveUp_iff) fun _ _ => truth_iff fun _ _ => if_iff zeroReady_iff Iff.rfl
def lateX : X := builtinX "TimeoutError" ["OSError"] (cs "timed out")
/-- One call of the function that sends -/
def zeroTry (a : ZeroArgs) (c : Int) (g : Zero) : M (Option Zero) :=
  let b := nextBlock c g.total g.block
  if ¬c = 0 ∧ b ≤ 0 then return none else do
    match ← tryE (callV a.func [g.fileno, g.offset, .int b]) ["OSError"] with
    | .inl e => if e.is "BlockingIOError" = true then (do if (← truthM g.timeout) = true then return some { g with block := b } else do let _ ← callV g.select []; return some { g with block := b }) else if g.total = 0 then give a.giveUp e else raise e
    | .inr v => match numOf v with
      | none => raise badShape
      | some n => if n = 0 then return none else do let o ← plusBy "+=" g.offset v n; return some { g with block := b, offset := o, total := g.total + n }
def ZeroTry (a : ZeroArgs) (c : Int) (g : Zero) (w : World) (x : R (Option Zero)) (s : S) : Prop := ∀ b, Block c g.total g.block b → (¬c = 0 ∧ b ≤ 0 → x = (.ok none, s)) ∧ (¬(¬c = 0 ∧ b ≤ 0) →
  Attempt (fun r => Called a.func [g.fileno, g.offset, .int b] [] w s r fun v s => r = (.ok v, s)) ["OSError"] x
    (fun e s => (e.is "BlockingIOError" = true → Truth g.timeout w s x fun t s => (t = true → x = (.ok (some { g with block := b }), s)) ∧ (¬t = true → Called g.select [] [] w s x fun _ s => x = (.ok (some { g with block := b }), s))) ∧
      (¬e.is "BlockingIOError" = true → (g.total = 0 → GiveUp a.giveUp e w s x) ∧ (¬g.total = 0 → x = (.error e, s))))
    fun v s => (numOf v = none → x = (.error badShape, s)) ∧ ∀ n, numOf v = some n → (n = 0 → x = (.ok none, s)) ∧ (¬n = 0 → PlusBy "+=" g.offset v n w s x fun o s => x = (.ok (some { g with block := b, offset := o, total := g.total + n }), s)))
theorem zeroTry_iff {a c g w x s} : ZeroTry a c g w x s ↔ x = zeroTry a c g w s := by
  unfold ZeroTry zeroTry; rw [one_iff fun _ => block_iff, ite_run]; refine if_iff Iff.rfl ?_; rw [bind_run, tryE_run]
  refine attempt_iff (fun _ => called_end) (fun _ _ => ?_) fun v s => ?_
  · dsimp only; simp only [bind_run, ite_run]; exact if_iff (truth_iff fun _ _ => if_iff Iff.rfl (called_iff fun _ _ => Iff.rfl)) (if_iff giveUp_iff Iff.rfl)
  · dsimp only; rw [opt_one]; cases numOf v with | none => exact Iff.rfl | some n => dsimp only; rw [ite_run, bind_run]; exact if_iff Iff.rfl (plusBy_iff fun _ _ => Iff.rfl)
def zeroTurn (a : ZeroArgs) (c : Int) (g : Zero) : M (Option Zero) := do if (← truthM g.timeout) = true then (do if (← truthM (← callV g.select [g.timeout])) = true then zeroTry a c g else raise lateX) else zeroTry a c g
def ZeroTurn (a : ZeroArgs) (c : Int) (g : Zero) (w : World) (s : S) (x : R (Option Zero)) : Prop := Truth g.timeout w s x fun t s =>
  (t = true → Called g.select [g.timeout] [] w s x fun v s => Truth v w s x fun b s => (b = true → ZeroTry a c g w x s) ∧ (¬b = true → x = (.error (builtinX "TimeoutError" ["OSError"] (cs "timed out")), s))) ∧ (¬t = true → ZeroTry a c g w x s)
theorem zeroTurn_iff {a c g w s x} : ZeroTurn a c g w s x ↔ x = zeroTurn a c g w s := by
  unfold ZeroTurn zeroTurn; simp only [bind_run, ite_run]
  exact truth_iff fun _ _ => if_iff (called_iff fun _ _ => truth_iff fun _ _ => if_iff zeroTry_iff Iff.rfl) zeroTry_iff
/-- The `finally:`: the offset is the one that the loop has reached. -/
def zeroEnd (file offset : V) (total : Int) : M V := if 0 < total then do if (← hasM file "seek") = true then meth file "seek" [offset] else return .none else return .none
def ZeroEnd {β : Type} (file offset : V) (total : Int) (w : World) (y : R β) (s : S) (K : S → Prop) : Prop := (0 < total → Ut.Has file "seek" w s y fun b s => (b = true → Meth file "seek" [offset] w s y fun _ s => K s) ∧ (¬b = true → K s)) ∧ (¬0 < total → K s)
theorem zeroEnd_iff {β : Type} {f o t w} {y : R β} (s K) (k : S → R β) (h : ∀ s, K s ↔ y = k s) : ZeroEnd f o t w y s K ↔ y = Then (zeroEnd f o t w s) fun _ s => k s := by
  unfold ZeroEnd zeroEnd; simp only [bind_run, ite_run, then_then, then_ite, pure_run, then_ok]
  exact if_iff (has_iff fun _ _ => if_iff (meth_iff fun _ _ => h _) (h _)) (h _)
def zeroStep (P : Plat) (a : ZeroArgs) : Option Zero → M (Option Zero ⊕ V)
  | none => zeroStart P a
  | some g => settle (zeroEnd a.file g.offset g.total) (.int g.total) (do match ← zeroTurn a ((countOf (dflt a.count .none)).getD 0) g with | none => return none | some g => return some (some g))
def ZeroAt (P : Plat) (a : ZeroArgs) (w : World) : Option Zero → S → R (Option Zero ⊕ V) → Prop
  | none, s, r => ZeroStart P a w s r
  | some g, s, r => ∀ count, Arg a.count .none count → ∀ c, c = (countOf count).getD 0 → Settle (ZeroEnd a.file g.offset g.total w r) (.int g.total)
      (fun x => ∀ z, ZeroTurn a c g w s z → (∀ e s, z = (.error e, s) → x = (.error e, s)) ∧ (∀ s, z = (.ok none, s) → x = (.ok none, s)) ∧ ∀ g s, z = (.ok (some g), s) → x = (.ok (some (some g)), s)) r
theorem zeroStep_iff {P a} : ∀ w g s r, ZeroAt P a w g s r ↔ r = zeroStep P a g w s
  | _, none, _, _ => zeroStart_iff
  | w, some g, s, r => by
    unfold ZeroAt zeroStep; dsimp only; rw [one_iff fun _ => arg_iff, one_iff fun _ => Iff.rfl]
    refine settle_iff (fun x => ?_) fun s K k h => zeroEnd_iff s K k h
    rw [one_iff fun _ => zeroTurn_iff, bind_run]; rcases zeroTurn a _ g w s with ⟨e | _ | g, s⟩
    · exact ⟨fun l => l.1 _ _ rfl, fun l => ⟨fun _ _ q => (by cases q; exact l), fun _ q => (by cases q), fun _ _ q => by cases q⟩⟩
    · exact ⟨fun l => l.2.1 _ rfl, fun l => ⟨fun _ _ q => (by cases q), fun _ q => (by cases q; exact l), fun _ _ q => by cases q⟩⟩
    · exact ⟨fun l => l.2.2 _ _ rfl, fun l => ⟨fun _ _ q => (by cases q), fun _ q => (by cases q), fun _ _ q => by cases q; exact l⟩⟩
/-- `_sendfile_zerocopy` with a bound for the number of its turns -/
def zeroCopy (a : Plat × ZeroArgs) (n : Nat) : World → S → Option (R V) := loopM (zeroStep a.1 a.2) n none
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk
