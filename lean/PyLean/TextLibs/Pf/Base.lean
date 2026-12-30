import PyLean.TextLibs.Rd.Share

/-! Lib/multiprocessing/popen_fork.py, popen_spawn_posix.py and popen_forkserver.py: a member of a list or tuple by a number that is given -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cs.Pf

open PyLean PyLean.CoreLibs.Cli Cn Ct Rs Rd
open PyLean.TextLibs.Bd (T)
open PyLean.Binary64 (F64)

/-- `l[i]` for an int i: a negative one counts from the end. -/
def pick (l : List V) (i : Int) : Option V := if 0 ≤ i then l[i.toNat]? else if 0 ≤ i + l.length then l[(i + l.length).toNat]? else none
def Pick (l : List V) (i : Int) (r : Option V) : Prop := (∀ n : Nat, i = n → r = l[n]?) ∧ (∀ n : Nat, i = (n : Int) - l.length → n < l.length → r = l[n]?) ∧ (i < -l.length → r = none)
theorem pick_iff {l i r} : Pick l i r ↔ r = pick l i := by
  unfold Pick pick; by_cases h : 0 ≤ i
  · rw [if_pos h]; exact ⟨fun g => g.1 i.toNat (by omega), fun g => ⟨fun n e => (by subst e; simpa using g), fun n e m => by omega, fun m => by omega⟩⟩
  · rw [if_neg h]; by_cases k : 0 ≤ i + l.length
    · rw [if_pos k]; exact ⟨fun g => g.2.1 (i + l.length).toNat (by omega) (by omega), fun g => ⟨fun n e => by omega, fun n e m => (by rw [show (i + l.length).toNat = n by omega] at g; exact g), fun m => by omega⟩⟩
    · rw [if_neg k]; exact ⟨fun g => g.2.2 (by omega), fun g => ⟨fun n e => by omega, fun n e m => by omega, fun _ => g⟩⟩
/-- `d[k]` for a list or tuple d that is known and a k that is no object; everything else as itemGet does -/
def memberOf (c : String) (l : List V) (k : V) : M V := if isObj k = true then raise badShape else match numOf k with
  | some i => if noIndex i then raise (builtinX "IndexError" ["LookupError"] (cs "cannot fit 'int' into an index-sized integer")) else (match pick l i with | some x => return x | none => raise (noItemX c)) | none => raise (typeX (cs (c ++ " indices must be integers or slices, not ") ++ kindName k))
def MemberOf {β : Type} (c : String) (l : List V) (k : V) (s : S) (y : R β) (K : V → S → Prop) : Prop := (isObj k = true → y = (.error badShape, s)) ∧ (¬isObj k = true →
  (∀ i, numOf k = some i → (noIndex i → y = (.error (builtinX "IndexError" ["LookupError"] (cs "cannot fit 'int' into an index-sized integer")), s)) ∧ (¬noIndex i → ∀ r, Pick l i r → (∀ x, r = some x → K x s) ∧ (r = none → y = (.error (noItemX c), s)))) ∧ (numOf k = none → y = (.error (typeX (cs (c ++ " indices must be integers or slices, not ") ++ kindName k)), s)))
theorem memberOf_iff {β : Type} {c l i} {w : World} {s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : MemberOf c l i s y K ↔ y = Then (memberOf c l i w s) k := by
  unfold MemberOf memberOf; rw [ite_run, then_ite]; refine if_iff Iff.rfl ?_
  cases numOf i with
  | none => exact ⟨fun g => g.2 rfl, fun g => ⟨nofun, fun _ => g⟩⟩
  | some n =>
    refine Iff.trans ⟨fun g => g.1 n rfl, fun g => ⟨fun _ e => (by cases e; exact g), nofun⟩⟩ ?_
    dsimp only; rw [ite_run, then_ite]; refine if_iff Iff.rfl ?_
    rw [one_iff fun _ => pick_iff]; cases pick l n with
    | none => exact ⟨fun g => g.2 rfl, fun g => ⟨nofun, fun _ => g⟩⟩
    | some x => exact Iff.trans ⟨fun g => g.1 x rfl, fun g => ⟨fun _ e => (by cases e; exact g), nofun⟩⟩ (h _ _)
def memberM (d k : V) : M V := match kdOf d with | .tup l => memberOf "tuple" l k | .lst l => memberOf "list" l k | _ => itemGet d k
def MemberV {β : Type} (d k : V) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop :=
  (∀ l, kdOf d = .tup l → MemberOf "tuple" l k s y K) ∧ (∀ l, kdOf d = .lst l → MemberOf "list" l k s y K) ∧ ((∀ l, kdOf d ≠ .tup l) → (∀ l, kdOf d ≠ .lst l) → ItemGet d k w s y K)
theorem memberM_iff {β : Type} {d i w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : MemberV d i w s y K ↔ y = Then (memberM d i w s) k := by
  unfold MemberV memberM
  have other : ∀ {q : Kd}, kdOf d = q → (∀ l, q ≠ .tup l) → (∀ l, q ≠ .lst l) → (((∀ l, kdOf d = .tup l → MemberOf "tuple" l i s y K) ∧ (∀ l, kdOf d = .lst l → MemberOf "list" l i s y K) ∧ ((∀ l, kdOf d ≠ .tup l) → (∀ l, kdOf d ≠ .lst l) → ItemGet d i w s y K)) ↔ ItemGet d i w s y K) := by
    rintro _ rfl a b; exact ⟨fun g => g.2.2 a b, fun g => ⟨fun l e => absurd e (a l), fun l e => absurd e (b l), fun _ _ => g⟩⟩
  cases e : kdOf d with
  | tup l => exact Iff.trans ⟨fun g => g.1 l rfl, fun g => ⟨fun _ q => (by cases q; exact g), fun _ q => (by cases q), fun n => (n l rfl).elim⟩⟩ (memberOf_iff h)
  | lst l => exact Iff.trans ⟨fun g => g.2.1 l rfl, fun g => ⟨fun _ q => (by cases q), fun _ q => (by cases q; exact g), fun _ n => (n l rfl).elim⟩⟩ (memberOf_iff h)
  | _ => have a := other e (by intro l q; cases q) (by intro l q; cases q); rw [e] at a; exact a.trans (itemGet_iff h)
macro_rules | `(tactic| cz1) => `(tactic| first
  | with_reducible refine step_iff (fun _ h => memberM_iff h) fun _ _ => ?_
  | with_reducible exact last_iff (memberM_iff fun _ _ => Iff.rfl)
  | fail "no step")
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cs.Pf
