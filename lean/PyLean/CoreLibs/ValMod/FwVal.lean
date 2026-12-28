import PyLean.CoreLibs.ValMod.Gw
import PyLean.CoreLibs.FutMod.Waiters

/-! _create_and_install_waiters of concurrent.futures on actual futures -/

namespace PyLean.CoreLibs.ValMod.Fw
open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.FutMod
open PyLean.TextLibs.Op (over)
open PyLean.CoreLibs.Cli (raise cs bind_run pure_run raise_run)

/-- The five states of a future, `concurrent.futures._base` 21-28 -/
inductive St5 | pending | running | cancelled | cancelledNotified | finished
deriving DecidableEq
def St5.txt : St5 → T
  | .pending => cs "PENDING" | .running => cs "RUNNING" | .cancelled => cs "CANCELLED" | .cancelledNotified => cs "CANCELLED_AND_NOTIFIED" | .finished => cs "FINISHED"
/-- The waiters: their class, with the number and the flag of `_AllCompletedWaiter` -/
inductive Wt | asCompleted | first | all (count : Nat) (stop : Bool)
deriving DecidableEq
/-- The waiters of each future, numbered from 0 -/
abbrev Ws := List (List V)
def fut (i : Nat) : V := .tup [.name "future", .int i]
def wv : Wt → V | .asCompleted => .name "as_completed" | .first => .name "first" | .all n s => .tup [.name "all", .int n, .bool s]
def isTrue : V → Bool | .bool b => b | _ => false
def Bfw (F : List St5) (r : T) : World Ws V := { (vW (fun _ _ => none) cmps : World Ws V) with
  attr := fun n v => match n, v with
    | "_state", .tup [.name "future", .int i] => (match F[i.toNat]? with | some s => pure (.str s.txt) | none => unmodelled)
    | "_waiters", .tup [.name "future", .int i] => pure (.tup [.name "waiters", .int i])
    | _, _ => unmodelled
  call := fun n a => match n, a with
    | "_AsCompletedWaiter()", [] => pure (wv .asCompleted)
    | "_FirstCompletedWaiter()", [] => pure (wv .first)
    | "sum(_)", [.lst l] => pure (.int (l.countP isTrue))
    | "_AllCompletedWaiter(_, stop_on_exception=_)", [.int n, .bool b] => pure (wv (.all n.toNat b))
    | "_ % _", [.str f, .str t] => pure (.str (f.take (f.length - 2) ++ r))
    | "_.append(_)", [.tup [.name "waiters", .int i], w] => fun s => (.ok .none, s.modify i.toNat (· ++ [w]))
    | _, _ => unmodelled }
/-- `fs` are futures by their numbers, `F` their states, `w0` their waiters before, `r` the repr of `how`. -/
def installF (F : List St5) (r how : T) (fs : List Nat) (w0 : Ws) : Except V V × Ws := runG (createAndInstallWaiters (gW (Bfw F r)) (fs.length + 1) (.lst (fs.map fut), .str how)) w0

/-- What the documentation of `wait` and `as_completed` needs: a waiter of the kind that the word names; it counts the futures of `fs` that are pending, running, or cancelled and not yet notified. Each future gets it at the end of its waiters, as often as it is in `fs`; nothing else changes. -/
def open' (F : List St5) (fs : List Nat) : List Nat := fs.filter fun i => F[i]? = some .pending ∨ F[i]? = some .running ∨ F[i]? = some .cancelled
def InstLaw (f : List St5 → T → T → List Nat → Ws → Except V V × Ws) : Prop := ∀ F r how fs w0, w0.length = F.length → (∀ i ∈ fs, i < F.length) →
  (∀ w, (how = cs "_AS_COMPLETED" ∧ w = .asCompleted ∨ how = cs "FIRST_COMPLETED" ∧ w = .first ∨ how = cs "FIRST_EXCEPTION" ∧ w = .all (open' F fs).length true ∨ how = cs "ALL_COMPLETED" ∧ w = .all (open' F fs).length false) →
    (f F r how fs w0).1 = .ok (wv w) ∧ (f F r how fs w0).2.length = w0.length ∧ ∀ i l, w0[i]? = some l → (f F r how fs w0).2[i]? = some (l ++ List.replicate (fs.count i) (wv w))) ∧
  (how ∉ [cs "_AS_COMPLETED", cs "FIRST_COMPLETED", cs "FIRST_EXCEPTION", cs "ALL_COMPLETED"] → f F r how fs w0 = (.error (.exc "ValueError" [.str (cs "Invalid return condition: " ++ r)]), w0))

def addW (w : V) (s : Ws) (fs : List Nat) : Ws := fs.foldl (fun s i => s.modify i (· ++ [w])) s
theorem addW_get (w : V) : ∀ (fs : List Nat) (s : Ws), (addW w s fs).length = s.length ∧ ∀ i l, s[i]? = some l → (addW w s fs)[i]? = some (l ++ List.replicate (fs.count i) w)
  | [], s => ⟨rfl, fun i l h => by simpa [addW] using h⟩
  | j :: fs, s => by
    obtain ⟨h1, h2⟩ := addW_get w fs (s.modify j (· ++ [w]))
    refine ⟨by rw [show addW w s (j :: fs) = addW w (s.modify j (· ++ [w])) fs from rfl, h1, List.length_modify], fun i l h => ?_⟩
    rw [show addW w s (j :: fs) = addW w (s.modify j (· ++ [w])) fs from rfl]
    by_cases e : j = i
    · subst e
      rw [h2 j (l ++ [w]) (by rw [List.getElem?_modify, h]; simp), List.count_cons_self, List.replicate_succ, List.append_assoc]; rfl
    · rw [h2 i l (by rw [List.getElem?_modify, h]; simp [e]), List.count_cons_of_ne e]
section
variable {U : Type} (W : World U V)
def c1 (l' : List V) (f : V) : M U V (List V) := do
  let state ← W.attr "_state" f
  let b3 ← (do
    let b4 ← W.test "_ == _" [state, (W.s "CANCELLED_AND_NOTIFIED")]
    if b4 = true then do
      return true
    else do
      W.test "_ == _" [state, (W.s "FINISHED")])
  return (l' ++ [(W.bool !b3)])
def c2 (w : V) (_ : Unit) (f2 : V) : M U V Unit := do
  let waiters ← W.attr "_waiters" f2
  do_ W "_.append(_)" [waiters, w]
  return ()
def ci (n : Nat) (fs return_when : V) (o1 : M U V (List V)) (o2 : V → M U V Unit) : M U V V := do
  let b ← W.test "_ == _" [return_when, (W.s "_AS_COMPLETED")]
  let st ← (do
    if b = true then do
      let waiter ← W.call "_AsCompletedWaiter()" []
      return (W.none, waiter)
    else do
      let b2 ← W.test "_ == _" [return_when, (W.s "FIRST_COMPLETED")]
      if b2 = true then do
        let waiter2 ← W.call "_FirstCompletedWaiter()" []
        return (W.none, waiter2)
      else do
        let items ← o1
        let pending_count ← W.call "sum(_)" [(W.lst items)]
        let b6 ← W.test "_ == _" [return_when, (W.s "FIRST_EXCEPTION")]
        if b6 = true then do
          let waiter3 ← W.call "_AllCompletedWaiter(_, stop_on_exception=_)" [pending_count, (W.bool true)]
          return (W.none, waiter3)
        else do
          let b7 ← W.test "_ == _" [return_when, (W.s "ALL_COMPLETED")]
          if b7 = true then do
            let waiter4 ← W.call "_AllCompletedWaiter(_, stop_on_exception=_)" [pending_count, (W.bool false)]
            return (W.none, waiter4)
          else do
            let val ← W.call "_ % _" [(W.s "Invalid return condition: %r"), return_when]
            raise (W.exc "ValueError" [val]))
  let _ ← o2 st.2
  return st.2
theorem ci_is (n : Nat) (fs how : V) : createAndInstallWaiters W n (fs, how) = ci W n fs how (over W n fs [] (c1 W)) (fun w => over W n fs () (c2 W w)) := rfl
end
def isOpen (F : List St5) (i : Nat) : Bool := decide (F[i]? = some .pending ∨ F[i]? = some .running ∨ F[i]? = some .cancelled)
theorem c1_run (F : List St5) (r : T) (l : List V) (i : Nat) (h : i < F.length) (s : Ws) : c1 (Bfw F r) l (fut i) s = (.ok (l ++ [.bool (isOpen F i)]), s) := by
  have e : F[i]? = some F[i] := List.getElem?_eq_getElem h
  have a1 : (Bfw F r).attr "_state" (fut i) s = (.ok (.str F[i].txt), s) := by
    show (match F[((i : Nat) : Int).toNat]? with | some s => pure (.str s.txt) | none => unmodelled : M Ws V V) s = _
    rw [Int.toNat_natCast, e]; rfl
  unfold c1 isOpen
  rw [bind_run, a1, e]
  cases F[i] <;> rfl
theorem l1 (F : List St5) (r : T) (s : Ws) : ∀ (fs : List Nat) (l : List V), (∀ i ∈ fs, i < F.length) → listF (c1 (Bfw F r)) (fs.map fut) l s = (.ok (l ++ fs.map fun i => .bool (isOpen F i)), s)
  | [], l, _ => by rw [List.map_nil, listF_nil]; simp [pure_run]
  | i :: fs, l, h => by rw [List.map_cons, listF_cons, c1_run F r l i (h i (by simp))]; dsimp only; rw [l1 F r s fs _ fun j hj => h j (by simp [hj])]; simp
theorem l2 (F : List St5) (r : T) (w : V) : ∀ (fs : List Nat) (s : Ws), listF (c2 (Bfw F r) w) (fs.map fut) () s = (.ok (), addW w s fs)
  | [], s => rfl
  | i :: fs, s => by
    rw [List.map_cons, listF_cons, show c2 (Bfw F r) w () (fut i) s = (.ok (), s.modify i (· ++ [w])) from rfl]; exact l2 F r w fs _
theorem cnt (F : List St5) (fs : List Nat) : (fs.map fun i => V.bool (isOpen F i)).countP isTrue = (open' F fs).length := by
  rw [List.countP_map, List.countP_eq_length_filter]; rfl
theorem inst_run (F : List St5) (r how : T) (fs : List Nat) (w0 : Ws) (h : ∀ i ∈ fs, i < F.length) :
    installF F r how fs w0 = if how = cs "_AS_COMPLETED" then (.ok (wv .asCompleted), addW (wv .asCompleted) w0 fs) else if how = cs "FIRST_COMPLETED" then (.ok (wv .first), addW (wv .first) w0 fs)
      else if how = cs "FIRST_EXCEPTION" then (.ok (wv (.all (open' F fs).length true)), addW (wv (.all (open' F fs).length true)) w0 fs) else if how = cs "ALL_COMPLETED" then (.ok (wv (.all (open' F fs).length false)), addW (wv (.all (open' F fs).length false)) w0 fs)
      else (.error (.exc "ValueError" [.str (cs "Invalid return condition: " ++ r)]), w0) := by
  unfold installF
  rw [ci_is]
  have hs : Sim (ci (gW (Bfw F r)) (fs.length + 1) (.lst (fs.map fut)) (.str how) (over (gW (Bfw F r)) (fs.length + 1) (.lst (fs.map fut)) [] (c1 (gW (Bfw F r)))) (fun w => over (gW (Bfw F r)) (fs.length + 1) (.lst (fs.map fut)) () (c2 (gW (Bfw F r)) w)))
      (ci (Bfw F r) (fs.length + 1) (.lst (fs.map fut)) (.str how) (listF (c1 (Bfw F r)) (fs.map fut) []) (fun w => listF (c2 (Bfw F r) w) (fs.map fut) ())) := by
    have h1 := sim_over (Bfw F r) (fs.length + 1) (.lst (fs.map fut)) (fs.map fut) rfl (by simp) ([] : List V) (body := c1 (gW (Bfw F r))) (body' := c1 (Bfw F r)) fun b x _ => by unfold c1; sim
    have h2 := fun w => sim_over (Bfw F r) (fs.length + 1) (.lst (fs.map fut)) (fs.map fut) rfl (by simp) () (body := c2 (gW (Bfw F r)) w) (body' := c2 (Bfw F r) w) fun b x _ => by unfold c2 do_; sim
    unfold ci
    repeat' (first | exact h1 | exact h2 _ | exact Sim.up _ | exact Sim.pure _ | exact Sim.raise _ | (apply Sim.ite) | (refine Sim.bind ?_ ?_) | (intro x; dsimp only) | intro _)
  rw [runG_sim hs]
  have t : ∀ (x : String) s, (Bfw F r).test "_ == _" [.str how, (Bfw F r).s x] s = (.ok (how == cs x), s) := fun _ _ => rfl
  have a1 : ∀ s, (Bfw F r).call "_AsCompletedWaiter()" [] s = (.ok (wv .asCompleted), s) := fun _ => rfl
  have a2 : ∀ s, (Bfw F r).call "_FirstCompletedWaiter()" [] s = (.ok (wv .first), s) := fun _ => rfl
  have a3 : ∀ l s, (Bfw F r).call "sum(_)" [(Bfw F r).lst l] s = (.ok (.int (l.countP isTrue : Nat)), s) := fun _ _ => rfl
  have a4 : ∀ (n : Nat) b s, (Bfw F r).call "_AllCompletedWaiter(_, stop_on_exception=_)" [.int n, (Bfw F r).bool b] s = (.ok (wv (.all n b)), s) := fun _ _ _ => rfl
  have a5 : ∀ s, (Bfw F r).call "_ % _" [(Bfw F r).s "Invalid return condition: %r", .str how] s = (.ok (.str (cs "Invalid return condition: " ++ r)), s) := fun _ => rfl
  unfold ci
  simp only [bind_run, t]
  by_cases e1 : how = cs "_AS_COMPLETED"
  · simp only [e1, beq_self_eq_true, if_true, bind_run, a1, pure_run, l2]
  by_cases e2 : how = cs "FIRST_COMPLETED"
  · simp only [beq_eq_false_iff_ne.2 e1, e1, Bool.false_eq_true, if_false, bind_run, t]
    simp only [e2, beq_self_eq_true, if_true, bind_run, a2, pure_run, l2]
  simp only [beq_eq_false_iff_ne.2 e1, e1, beq_eq_false_iff_ne.2 e2, e2, Bool.false_eq_true, if_false, bind_run, t, l1 F r _ fs [] h, List.nil_append, a3, cnt]
  by_cases e3 : how = cs "FIRST_EXCEPTION"
  · simp only [e3, beq_self_eq_true, if_true, bind_run, a4, pure_run, l2]
  simp only [beq_eq_false_iff_ne.2 e3, e3, Bool.false_eq_true, if_false, bind_run, t]
  by_cases e4 : how = cs "ALL_COMPLETED"
  · simp only [e4, beq_self_eq_true, if_true, bind_run, a4, pure_run, l2]
  simp only [beq_eq_false_iff_ne.2 e4, e4, Bool.false_eq_true, if_false, bind_run, a5, raise_run]; rfl
theorem instLaw_proven : InstLaw installF := by
  intro F r how fs w0 _ h
  refine ⟨fun w hw => ?_, fun hn => ?_⟩
  · have : installF F r how fs w0 = (.ok (wv w), addW (wv w) w0 fs) := by
      rw [inst_run F r how fs w0 h]
      rcases hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [if_pos rfl]
      · rw [if_neg (by decide +kernel), if_pos rfl]
      · rw [if_neg (by decide +kernel), if_neg (by decide +kernel), if_pos rfl]
      · rw [if_neg (by decide +kernel), if_neg (by decide +kernel), if_neg (by decide +kernel), if_pos rfl]
    rw [this]; exact ⟨rfl, addW_get _ _ _⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
    rw [inst_run F r how fs w0 h, if_neg hn.1, if_neg hn.2.1, if_neg hn.2.2.1, if_neg hn.2.2.2]

/-- counts all futures -/
def in_w1 (F : List St5) (r how : T) (fs : List Nat) (w0 : Ws) : Except V V × Ws := installF (F.map fun _ => .pending) r how fs w0
/-- takes a cancelled future as done before its waiters are told -/
def in_w2 (F : List St5) (r how : T) (fs : List Nat) (w0 : Ws) : Except V V × Ws := installF (F.map fun s => if s = .cancelled then .finished else s) r how fs w0
/-- gives the waiter only to the futures that are not done -/
def in_w3 (F : List St5) (r how : T) (fs : List Nat) (w0 : Ws) : Except V V × Ws := ((installF F r how fs w0).1, (installF F r how (open' F fs) w0).2)
/-- puts the waiter before the others -/
def in_w4 (F : List St5) (r how : T) (fs : List Nat) (w0 : Ws) : Except V V × Ws := let p := installF F r how fs (w0.map fun _ => []); (p.1, (p.2.zip w0).map fun x => x.1 ++ x.2)
def countOf : Except V V → Int | .ok (.tup [_, .int n, _]) => n | _ => -1
def sizes (w : Option (List V)) : List Bool := (w.getD []).map fun v => match v with | .tup _ => true | _ => false
theorem in_no (f : List St5 → T → T → List Nat → Ws → Except V V × Ws) (F : List St5) (fs : List Nat) (w0 : Ws) (hw : w0.length = F.length) (h : ∀ i ∈ fs, i < F.length)
    (hd : countOf (f F [] (cs "ALL_COMPLETED") fs w0).1 ≠ (open' F fs).length ∨ ∃ i, ∃ l, w0[i]? = some l ∧ sizes ((f F [] (cs "ALL_COMPLETED") fs w0).2[i]?) ≠ sizes (some l) ++ List.replicate (fs.count i) true) : ¬InstLaw f := by
  intro hf
  obtain ⟨h1, _, h3⟩ := (hf F [] (cs "ALL_COMPLETED") fs w0 hw h).1 _ (.inr (.inr (.inr ⟨rfl, rfl⟩)))
  rcases hd with hd | ⟨i, l, h4, h5⟩
  · rw [h1] at hd; exact hd rfl
  · rw [h3 i l h4] at h5; exact h5 (by simp [sizes, wv])
theorem in_w1_no : ¬InstLaw in_w1 := in_no _ [.finished] [0] [[]] rfl (by decide) (.inl (by decide +kernel))
theorem in_w2_no : ¬InstLaw in_w2 := in_no _ [.cancelled] [0] [[]] rfl (by decide) (.inl (by decide +kernel))
theorem in_w3_no : ¬InstLaw in_w3 := in_no _ [.finished] [0] [[]] rfl (by decide) (.inr ⟨0, [], rfl, by decide +kernel⟩)
theorem in_w4_no : ¬InstLaw in_w4 := in_no _ [.running] [0] [[.none]] rfl (by decide) (.inr ⟨0, [.none], rfl, by decide +kernel⟩)
/-- The law of the body itself -/
def InstReal : Prop := InstLaw installF
theorem instReal_proven : InstReal := instLaw_proven
end PyLean.CoreLibs.ValMod.Fw
