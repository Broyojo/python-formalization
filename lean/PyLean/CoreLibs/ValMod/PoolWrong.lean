import PyLean.CoreLibs.ValMod.PoolVal2

/-! # Wrong bodies for `PoolVal.lean` and `PoolVal2.lean`, each refuted on actual values; the closed statements -/

namespace PyLean.CoreLibs.ValMod.Pool.Wrong

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.Cli (cs)
open PyLean.CoreLibs.ValMod.Pool

instance (s : St) (l : List (Nat × Kind)) (f : Nat) : Decidable (Complete s l f) := by unfold Complete; infer_instance
instance (s : St) (fs0 : List Nat) (m : Mode) (l : List (Nat × Kind)) : Decidable (Enough s fs0 m l) := by unfold Enough; infer_instance

/-! `wait` -/
abbrev WtF := St → List Nat → Mode → List (Nat × Kind) → Nat → Except V (List Nat × List Nat)
/-- FIRST_EXCEPTION returns as soon as one future is done. -/
def wtFail : WtF := fun s g m l r => if m = .failure ∧ g.any s.done = true then waitF s g .one l r else waitF s g m l r
/-- Only the futures that complete during the call are done. -/
def wtNew : WtF := fun s g m l r => (waitF s g m l r).map fun x => (x.1.filter fun f => !s.done f, x.2)
/-- FIRST_COMPLETED waits for all. -/
def wtAll : WtF := fun s g m l r => waitF s g (if m = .one ∧ g.any s.done = false then .all else m) l r
/-- Another `return_when` is ALL_COMPLETED. -/
def wtOther : WtF := fun s g m l r => match m with | .other _ | .tuple _ => waitF s g .all l r | m => waitF s g m l r
def okW (r : Except V (List Nat × List Nat)) : Option (List Nat × List Nat) := r.toOption
def st (d : List Nat) : St := ⟨fun f => d.contains f, fun _ => false⟩
/-- `m` is the first number of completions that is enough. -/
theorem wt_no (F : WtF) (d g : List Nat) (mode : Mode) (l : List (Nat × Kind)) (m : Nat) (h1 : (l.map Prod.fst).Nodup) (h2 : ∀ p ∈ l, p.1 ∈ g ∧ (st d).done p.1 = false) (h3 : mode ∈ [.one, .failure, .all, .priv])
    (hm : 0 < m ∧ m ≤ l.length ∧ Enough (st d) g mode (l.take m) ∧ ∀ k, k < m → ¬Enough (st d) g mode (l.take k)) (f : Nat)
    (hd : ∀ x, okW (F (st d) g mode l 0) = some x → ¬(f ∈ x.1 ↔ f ∈ g ∧ Complete (st d) (l.take m) f)) : ¬WaitSpec F := fun hF => by
  obtain ⟨n, D, N, e, _, _, h4, _, _, h5, _⟩ := (hF (st d) g mode l 0 h1 h2).2 (.inl h3)
  have hn := h5 m hm.1 hm.2.1 hm.2.2.1 hm.2.2.2
  rw [Nat.add_zero, Nat.min_eq_left hm.2.1] at hn; subst hn
  exact hd (D, N) (by rw [e]; rfl) (h4 f)
theorem not_wtFail : ¬WaitSpec wtFail := wt_no _ [0] [0, 1] .failure [(1, .result)] 1 (by decide) (by decide) (by simp) (by decide) 1 (by
  intro x h; have : some x = some ([0], [1]) := h.symm.trans (by decide +kernel)
  injection this with this; subst this; decide)
theorem not_wtAll : ¬WaitSpec wtAll := wt_no _ [] [0, 1] .one [(0, .result), (1, .result)] 1 (by decide) (by decide) (by simp) (by decide) 1 (by
  intro x h; have : some x = some ([0, 1], []) := h.symm.trans (by decide +kernel)
  injection this with this; subst this; decide)
theorem not_wtNew : ¬WaitSpec wtNew := wt_no _ [0] [0, 1] .all [(1, .result)] 1 (by decide) (by decide) (by simp) (by decide) 0 (by
  intro x h; have : some x = some ([1], []) := h.symm.trans (by decide +kernel)
  injection this with this; subst this; decide)
/-- `_AS_COMPLETED` is an unknown `return_when` (the model until 2026-12-28). -/
def wtPriv : WtF := fun s g m l r => if m = .priv then waitF s g (.other (.text (cs "'_AS_COMPLETED'"))) l r else waitF s g m l r
/-- `_AS_COMPLETED` is FIRST_COMPLETED: with one future done it returns at once. -/
def wtPrivFirst : WtF := fun s g m l r => waitF s g (if m = .priv then .one else m) l r
/-- A tuple is put into the message as it is. -/
def wtTuple : WtF := fun s g m l r => match m with | .tuple _ => waitF s g (.other (.text (cs "()"))) l r | m => waitF s g m l r
theorem not_wtPriv : ¬WaitSpec wtPriv := wt_no _ [] [0, 1] .priv [(0, .result), (1, .result)] 1 (by decide) (by decide) (by simp) (by decide) 1 (by
  intro x h; have : some x = none := h.symm.trans (by decide +kernel)
  cases this)
theorem not_wtPrivFirst : ¬WaitSpec wtPrivFirst := wt_no _ [0] [0, 1] .priv [(1, .result)] 1 (by decide) (by decide) (by simp) (by decide) 1 (by
  intro x h; have : some x = some ([0], [1]) := h.symm.trans (by decide +kernel)
  injection this with this; subst this; decide)
theorem not_wtTuple : ¬WaitSpec wtTuple := fun hF => by
  have := ((hF (st []) [0] (.tuple []) [] 0 (by decide) (by simp)).1 ⟨0, by simp, rfl⟩).2.2.1 rfl
  have h2 := congrArg (fun r => match r with | .error (.exc c _) => some c | _ => none) this
  exact absurd h2 (by decide +kernel)
theorem not_wtOther : ¬WaitSpec wtOther := fun hF => by
  have := ((hF (st []) [0] (.other (.text [])) [] 0 (by decide) (by simp)).1 ⟨0, by simp, rfl⟩).1 [] (.inl rfl)
  exact absurd (congrArg okW this) (by decide +kernel)

/-! `as_completed` -/
abbrev AcF := (Nat → Bool) → (List Nat → List Nat) → List Nat → Bool → List Turn → List Nat × Stop
/-- A future that is given twice is yielded twice. -/
def acDup : AcF := fun d o g t ts => let r := asCompleted d o g t ts; (g.filter d ++ r.1.filter fun f => !d f, r.2)
/-- The futures of a turn in the order in which `pop` takes them, without the reversal. -/
def acOrder : AcF := fun d o g t ts => asCompleted d o g t (ts.map fun x => { x with futures := x.futures.reverse })
/-- The message has the number of the finished ones. -/
def acNumber : AcF := fun d o g t ts => let r := asCompleted d o g t ts; (r.1, match r.2 with | .timeout n m => .timeout (m - n) m | x => x)
/-- The time is not looked at while futures complete. -/
def acTime : AcF := fun d o g t ts => asCompleted d o g t (ts.map fun x => if x.futures = [] then x else { x with left := 0 })
theorem not_acDup : ¬AsCompletedSpec acDup := fun hF => by
  obtain ⟨_, _, _, _, _, h, _⟩ := hF (fun _ => true) id [0, 0] false [] (fun _ => .refl _) (by simp) (by simp)
  exact absurd h (by decide +kernel)
theorem not_acOrder : ¬AsCompletedSpec acOrder := fun hF => by
  obtain ⟨first, j, h1, _, h2, _, h3, _, _, _, _, _⟩ := hF (fun _ => false) id [0, 1] false [⟨0, [0, 1]⟩] (fun _ => .refl _) (by simp) (by simp)
  have : first = [] := List.eq_nil_iff_forall_not_mem.2 fun f hf => by have := (h2 f).1 hf; simp at this
  subst this
  rw [show (acOrder (fun _ => false) id [0, 1] false [⟨0, [0, 1]⟩]).1 = [1, 0] by decide +kernel] at h1
  match j, h3 with
  | 0, _ => simp at h1
  | 1, _ => simp at h1
theorem not_acNumber : ¬AsCompletedSpec acNumber := fun hF => by
  obtain ⟨first, j, _, _, _, _, _, _, _, _, _, h⟩ := hF (fun _ => false) id [0, 1] true [⟨-1, []⟩] (fun _ => .refl _) (by simp) (by simp)
  have := (h 0 2 (by decide +kernel)).2.2.2.2
  exact absurd this (by decide +kernel)
theorem not_acTime : ¬AsCompletedSpec acTime := fun hF => by
  obtain ⟨first, j, h1, _, h2, _, h3, h4, _⟩ := hF (fun _ => false) id [0] true [⟨-1, [0]⟩] (fun _ => .refl _) (by simp) (by simp)
  have : first = [] := List.eq_nil_iff_forall_not_mem.2 fun f hf => by have := (h2 f).1 hf; simp at this
  subst this
  rw [show (acTime (fun _ => false) id [0] true [⟨-1, [0]⟩]).1 = [0] by decide +kernel] at h1
  match j, h3 with
  | 0, _ => simp at h1
  | 1, _ => exact absurd (h4 rfl ⟨-1, [0]⟩ (by simp)) (by decide)

/-! `KqueueSelector.select` -/
abbrev KqF := List (Int × Nat) → Nat → Option Int → Option (List (Int × Filter)) → (Nat × Option Int) × List (Int × Nat)
/-- An event for which the key is not registered is given too. -/
def kqMask : KqF := fun k n t e => kqSelect (k.map fun p => (p.1, 3)) n t e
/-- `max_ev` may be 0. -/
def kqZero : KqF := fun k n t e => let r := kqSelect k n t e; ((n, r.1.2), r.2)
/-- A negative timeout is None. -/
def kqWait : KqF := fun k n t e => let r := kqSelect k n t e; ((r.1.1, if t.getD 0 < 0 then none else r.1.2), r.2)
/-- READ and WRITE exchanged. -/
def kqSwap : KqF := fun k n t e => kqSelect k n t (e.map (·.map fun p => (p.1, match p.2 with | .read => .write | .write => .read | x => x)))
theorem not_kqZero : ¬KqSpec kqZero := fun hF => absurd (hF [] 0 none none (by decide) (by simp)).1 (by decide)
theorem not_kqWait : ¬KqSpec kqWait := fun hF => by
  obtain ⟨u, h, _⟩ := (hF [] 0 (some (-1)) none (by decide) (by simp)).2.1.2 (-1) rfl
  rw [show (kqWait [] 0 (some (-1)) none).1.2 = none by decide +kernel] at h; cases h
theorem kq_no (F : KqF) (h : (F [(5, 2)] 1 none (some [(5, .read)])).2 ≠ [(5, 0)]) : ¬KqSpec F := fun hF => by
  obtain ⟨masks, h1, h2, h3⟩ := (hF [(5, 2)] 1 none (some [(5, .read)]) (by decide) (by decide)).2.2.2 _ rfl
  match masks, h2 with
  | [m], _ =>
    have := (h3 0 (by simp) (by simp)).2 2 (by simp)
    simp at this; subst this; exact h h1
theorem not_kqMask : ¬KqSpec kqMask := kq_no _ (by decide +kernel)
theorem not_kqSwap : ¬KqSpec kqSwap := kq_no _ (by decide +kernel)

/-! `_args_from_interpreter_flags` -/
abbrev IaF := (T → T → Bool) → Flags → Except V (List T)
/-- -E, -s and -P beside -I. -/
def iaIsolated : IaF := fun le f => (interpreterArgs le { f with isolated := false }).map fun l => if f.isolated then l ++ [cs "-I"] else l
/-- The warning that the interpreter adds for -b is written too. -/
def iaBytes : IaF := fun le f => (interpreterArgs le { f with bytesWarning := 0 }).map fun l => if f.bytesWarning > 0 then (cs "-" ++ List.replicate f.bytesWarning 98) :: l else l
/-- A flag is written once, whatever its count. -/
def iaOnce : IaF := fun le f => interpreterArgs le { f with verbose := min f.verbose 1, optimize := min f.optimize 1 }
/-- `dev` is written twice. -/
def iaDev : IaF := fun le f => (interpreterArgs le f).map fun l => if f.devMode ∧ (f.xoptions.map Prod.fst).contains (cs "dev") = true then l ++ [cs "-X", cs "dev"] else l
def le0 (a b : T) : Bool := decide (a ≤ b)
def fl0 : Flags := ⟨0, 0, 0, 0, 0, 0, 0, false, false, false, false, false, [], []⟩
def okA (r : Except V (List T)) : Option (List T) := r.toOption
theorem le0_ok : (∀ a b c, le0 a b = true → le0 b c = true → le0 a c = true) ∧ ∀ a b, (le0 a b || le0 b a) = true := by
  unfold le0; simp only [decide_eq_true_eq, Bool.or_eq_true]
  exact ⟨fun a b c => List.le_trans, List.le_total⟩
/-- With at most one flag and no other options there is one answer. -/
theorem ia_no (F : IaF) (f : Flags) (w : List T) (hx : f.xoptions.filter (fun p => p.1 ≠ cs "dev") = []) (hn : (f.xoptions.map Prod.fst).Nodup) (hw : Own f w) (args : List T) (hd : okA (F le0 f) = some args)
    (o : List T) (c n : Nat) (hl : ∀ c' n', Letter f c' n' ↔ c' = c ∧ n' = n) (ho : o = [45 :: List.replicate n c] ++ (w.map fun t => 45 :: 87 :: t) ++ if f.devMode then [cs "-X", cs "dev"] else []) (hne : args ≠ o) : ¬InterpreterArgsSpec F := fun hF => by
  obtain ⟨letters, xs, h1, h2, h3, l, rfl, h4, _⟩ := (hF le0 f le0_ok.1 le0_ok.2 hn).1 w hw
  rw [hx] at h4; have := h4.eq_nil; subst this
  have h5 : letters = [.letter c n] := by
    have hp : letters.Perm [.letter c n] := by
      rw [List.perm_ext_iff_of_nodup h2 (by simp)]
      intro o; rw [h3]
      constructor
      · rintro ⟨c', n', rfl, h⟩; obtain ⟨rfl, rfl⟩ := (hl _ _).1 h; simp
      · intro h; simp at h; exact ⟨c, n, h, (hl _ _).2 ⟨rfl, rfl⟩⟩
    exact List.perm_singleton.1 hp
  subst h5
  apply hne
  rw [h1] at hd; have hd := Option.some.inj (show some _ = some args from hd)
  rw [← hd, ho, List.flatMap_append, List.flatMap_append, List.flatMap_append, List.flatMap_map]
  have : ∀ l : List T, (l.flatMap fun t => Opt.text (.warn t)) = l.map fun t => 45 :: 87 :: t := by
    intro l; induction l with | nil => rfl | cons a l ih => rw [List.flatMap_cons, ih]; rfl
  rw [this]; cases f.devMode <;> simp [Opt.text] <;> rfl
theorem not_iaIsolated : ¬InterpreterArgsSpec iaIsolated := ia_no _ { fl0 with isolated := true, ignoreEnvironment := true } [] rfl (by decide) ⟨[], by simp [fl0], by simp [fl0], by simp [fl0], by simp [fl0], by simp⟩
  [cs "-E", cs "-I"] (by decide +kernel) _ 73 1 (by intro c n; simp [Letter, fl0, and_comm]; omega) rfl (by decide)
theorem not_iaOnce : ¬InterpreterArgsSpec iaOnce := ia_no _ { fl0 with verbose := 2 } [] rfl (by decide) ⟨[], by simp [fl0], by simp [fl0], by simp [fl0], by simp [fl0], by simp⟩
  [cs "-v"] (by decide +kernel) _ 118 2 (by intro c n; simp [Letter, fl0]; omega) rfl (by decide)
theorem not_iaBytes : ¬InterpreterArgsSpec iaBytes := ia_no _ { fl0 with bytesWarning := 1, warnoptions := [cs "default::BytesWarning"] } [] rfl (by decide)
  ⟨[], by simp, fun _ => ⟨[], [], rfl, by simp, rfl⟩, by simp, by simp [fl0], by simp⟩
  [cs "-b", cs "-Wdefault::BytesWarning"] (by decide +kernel) _ 98 1 (by intro c n; simp [Letter, fl0]; omega) rfl (by decide)
theorem not_iaDev : ¬InterpreterArgsSpec iaDev := ia_no _ { fl0 with quiet := 1, devMode := true, warnoptions := [cs "default"], xoptions := [(cs "dev", none)] } [] (by decide) (by decide)
  ⟨[cs "default"], by simp [fl0], by simp [fl0], by simp, fun _ => ⟨[], [], rfl, by simp, rfl⟩, by simp⟩
  [cs "-q", cs "-X", cs "dev", cs "-X", cs "dev"] (by decide +kernel) _ 113 1 (by intro c n; simp [Letter, fl0]; omega) rfl (by decide)

end PyLean.CoreLibs.ValMod.Pool.Wrong

namespace PyLean.CoreLibs.ValMod.Pool

def FuturesValues : Prop := WaitSpec waitF ∧ AsCompletedSpec asCompleted
theorem futuresValues : FuturesValues := ⟨wait_spec, asCompleted_spec⟩
def KqValues : Prop := KqSpec kqSelect
theorem kqValues : KqValues := kq_spec
def InterpreterArgsValues : Prop := InterpreterArgsSpec interpreterArgs
theorem interpreterArgsValues : InterpreterArgsValues := interpreterArgs_spec

end PyLean.CoreLibs.ValMod.Pool
