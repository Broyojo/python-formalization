import PyLean.TextLibs.DifflibSetupLaw

/-!
Wrong functions that the statements about Lib/difflib.py reject, most of them ones that an earlier statement let through (the
review notes of 3.15.2 name them). A uniqueness theorem says that only the mirror satisfies a statement, so one input on
which the two differ is enough.
-/

namespace PyLean.TextLibs.Difflib.Wrong

open PyLean PyLean.TextLibs.Difflib
open PyLean.CoreLibs.Functools.Eff (EM)

/-- Natural numbers as elements; `hash(9)` raises. -/
def nat : Ops Nat where
  hash n := if n = 9 then .error (.typeError "unhashable") else .ok n
  eq x y := .ok (x == y)
  same x y := x == y
  ty _ := "N"

/-- `__hash__` with its `TypeError` marked, so that no `dict` or `set` words it anew, and the outcome with the mark taken off. -/
def tagTE {α : Type} (o : Ops α) : Ops α :=
  { o with hash := fun x => match o.hash x with
      | .error (.typeError m) => .error (.named "mark" m)
      | r => r }
def plainE {β : Type} : Py β → Py β
  | .error (.named "mark" m) => .error (.typeError m)
  | r => r

/-- `__hash__` with every `ValueError` and every other named exception as a `TypeError`, which is worded anew. -/
def allTE {α : Type} (o : Ops α) : Ops α :=
  { o with hash := fun x => match o.hash x with
      | .error (.valueError m) => .error (.typeError m)
      | .error (.named _ m) => .error (.typeError m)
      | r => r }

/-- A matcher with filled caches. -/
def full : MObj Unit Nat :=
  { a := .seq 1 [1], b := .seq 2 [1], b2j := some [(1, 1, [0])], bjunk := some [], bpopular := some [],
    matchingBlocks := some (some [(0, 0, 1), (1, 1, 0)]), opcodes := some (some [(.equal, 0, 1, 0, 1)]),
    fullbcount := some (some [(1, 1, 1)]) }

/-- `differ P h`: the equation `h` is false, since `P` of its sides differs. -/
macro "differ " P:term ", " h:term : tactic => `(tactic| exact absurd (congrArg $P $h) (by decide +kernel))

variable {σ α : Type}

/-! ### `set_seq1`, `set_seq2`, `set_seqs`, `__init__` -/

theorem wrongSetSeq1 :
    -- no `is` test; `matching_blocks` or `opcodes` not cleared; `fullbcount` cleared as well
    ¬SetSeq1Is (fun a => assign fun s => { s with a, matchingBlocks := some none, opcodes := some none }) ∧
    ¬SetSeq1Is (fun a => do
      if a.is (← self).a then pure () else assign fun s => { s with a, opcodes := some none }) ∧
    ¬SetSeq1Is (fun a => do
      if a.is (← self).a then pure () else assign fun s => { s with a, matchingBlocks := some none }) ∧
    ¬SetSeq1Is (fun a => do
      setSeq1M a
      assign fun s => { s with fullbcount := some none }) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · differ (fun r => r.2.1.opcodes.map (·.map List.length)), setSeq1_unique h (.seq 1 [1]) (full, ())
  · differ (fun r => r.2.1.matchingBlocks), setSeq1_unique h (.seq 3 [2]) (full, ())
  · differ (fun r => r.2.1.opcodes.map (·.map List.length)), setSeq1_unique h (.seq 3 [2]) (full, ())
  · differ (fun r => r.2.1.fullbcount), setSeq1_unique h (.seq 3 [2]) (full, ())

theorem wrongSetSeq2 :
    -- no `is` test; `fullbcount` not cleared; the other two caches not cleared; no `__chain_b`; its exception dropped
    ¬SetSeq2Is (fun o b => do
      assign fun s => { s with b, matchingBlocks := some none, opcodes := some none, fullbcount := some none }
      chainM o) ∧
    ¬SetSeq2Is (fun o b => do
      if b.is (← self).b then pure () else do
        assign fun s => { s with b, matchingBlocks := some none, opcodes := some none }
        chainM o) ∧
    ¬SetSeq2Is (fun o b => do
      if b.is (← self).b then pure () else do
        assign fun s => { s with b, fullbcount := some none }
        chainM o) ∧
    ¬SetSeq2Is (fun _ b => do
      if b.is (← self).b then pure () else
        assign fun s => { s with b, matchingBlocks := some none, opcodes := some none, fullbcount := some none }) ∧
    ¬SetSeq2Is (fun o b s => (.ok (), (setSeq2M o b s).2)) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · differ (fun r => r.2.1.opcodes.map (·.map List.length)), setSeq2_unique h nat (.seq 2 [1]) (full, ())
  · differ (fun r => r.2.1.fullbcount), setSeq2_unique h nat (.seq 3 [2]) (full, ())
  · differ (fun r => r.2.1.opcodes.map (·.map List.length)), setSeq2_unique h nat (.seq 3 [2]) (full, ())
  · differ (fun r => r.2.1.b2j), setSeq2_unique h nat (.seq 3 [2]) (full, ())
  · differ (fun r => r.1), setSeq2_unique h nat (.seq 3 [9]) (full, ())

theorem wrongSetSeqs :
    -- `b` before `a`; `a` alone; both taken as new objects
    ¬SetSeqsIs (fun o a b => do setSeq2M o b; setSeq1M a) ∧
    ¬SetSeqsIs (fun _ a _ => setSeq1M a) ∧
    ¬SetSeqsIs (fun o a b => do
      assign fun s => { s with a, b, matchingBlocks := some none, opcodes := some none, fullbcount := some none }
      chainM o) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · differ (fun r => match r.2.1.a with | .seq i _ => i | .none => 0), setSeqs_unique h nat (.seq 3 [2]) (.seq 4 [9]) (full, ())
  · differ (fun r => r.2.1.b2j), setSeqs_unique h nat (.seq 3 [2]) (.seq 4 [2]) (full, ())
  · differ (fun r => r.2.1.opcodes.map (·.map List.length)), setSeqs_unique h nat (.seq 1 [1]) (.seq 2 [1]) (full, ())

/-- `lambda x: x == 1`. -/
def one : Nat → EM Unit Bool := fun x w => (.ok (x == 1), w)

theorem wrongInit :
    -- `isjunk` dropped; `autojunk` always true, always false; `autojunk=False` as the default; `None` refused; no `b2j`
    ¬InitIs (fun o _ a b au => initM o none a b au) ∧
    ¬InitIs (fun o ju a b _ => initM o ju a b (some true)) ∧
    ¬InitIs (fun o ju a b _ => initM o ju a b (some false)) ∧
    ¬InitIs (fun o ju a b au => initM o ju a b (some (au.getD false))) ∧
    ¬InitIs (fun o ju a b au => do
      initM o ju a b au
      if b.any (fun b => b.is .none) then PyLean.CoreLibs.Functools.Eff.raise (.typeError "None") else pure ()) ∧
    ¬InitIs (fun o ju a b au => do initM o ju a b au; assign fun s => { s with b2j := some [] }) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · differ (fun r => r.2.1.bjunk), init_unique h nat (some (some one)) none (some (.seq 1 [1])) none ()
  · differ (fun r => r.2.1.autojunk), init_unique (σ := Unit) h nat none none none (some false) ()
  · differ (fun r => r.2.1.autojunk), init_unique (σ := Unit) h nat none none none none ()
  · differ (fun r => r.2.1.autojunk), init_unique (σ := Unit) h nat none none none none ()
  · differ (fun r => r.1), init_unique (σ := Unit) h nat none none (some .none) none ()
  · differ (fun r => r.2.1.b2j), init_unique (σ := Unit) h nat none none (some (.seq 1 [1])) none ()

/-! ### `__chain_b` -/

/-- `__chain_b` with another test for popular elements, and with the junk left in `b2j` when `keep`. -/
def chainW (pop : Bool → Nat → Nat → Bool) (keep : Bool) (o : Ops α) : EM (MSt σ α) Unit := fun (s, w) =>
  match s.b with
  | .none => chainM o (s, w)
  | .seq _ b =>
    match buildO o b 0 [] with
    | (m, .error e) => (.error e, ({ s with b2j := some m }, w))
    | (m, .ok ()) =>
      let (junk, rest, r, w) := match s.isjunk with
        | none => ([], m, .ok (), w)
        | some f => asked f m w
      let p := fun e : α × Nat × List Nat => pop s.autojunk b.length e.2.2.length
      (r, ({ s with b2j := some ((if keep then m else rest).filter fun e => !p e), bjunk := some (keySet junk),
                    bpopular := some (keySet (rest.filter p)) }, w))

/-- 200 elements: three `0`, the rest `1`. -/
def b200 : List Nat := List.replicate 3 0 ++ List.replicate 197 1

def st (l : List Nat) (ju : Option (Nat → EM Unit Bool)) : MSt Unit Nat := ({ isjunk := ju, b := .seq 1 l }, ())

theorem wrongChain :
    -- no purge of the popular; `>=` for `>`; `n // 100` for `n // 100 + 1`; 201 for 200; junk left in `b2j`; `isjunk` ignored
    ¬ChainIs (fun o => chainW (fun _ _ _ => false) false o) ∧
    ¬ChainIs (fun o => chainW (fun a n k => a && decide (n ≥ 200) && decide (k ≥ n / 100 + 1)) false o) ∧
    ¬ChainIs (fun o => chainW (fun a n k => a && decide (n ≥ 200) && decide (k > n / 100)) false o) ∧
    ¬ChainIs (fun o => chainW (fun a n k => a && decide (n ≥ 201) && decide (k > n / 100 + 1)) false o) ∧
    ¬ChainIs (fun o => chainW (fun a n k => a && decide (n ≥ 200) && decide (k > n / 100 + 1)) true o) ∧
    ¬ChainIs (fun o s => chainM o ({ s.1 with isjunk := none }, s.2)) ∧
    -- a `TypeError` of `__hash__` as it is; every exception worded anew, that of a subclass too
    ¬ChainIs (fun o s => (plainE (chainM (tagTE o) s).1, (chainM (tagTE o) s).2)) ∧
    ¬ChainIs (fun o => chainM (allTE o)) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · differ (fun r => r.2.1.bpopular), chain_unique h nat (st b200 none)
  · differ (fun r => r.2.1.bpopular), chain_unique h nat (st b200 none)
  · differ (fun r => r.2.1.bpopular), chain_unique h nat (st b200 none)
  · differ (fun r => r.2.1.bpopular), chain_unique h nat (st b200 none)
  · differ (fun r => r.2.1.b2j), chain_unique h nat (st [1, 2] (some one))
  · differ (fun r => r.2.1.b2j), chain_unique h nat (st [1, 2] (some one))
  · differ (fun r => r.1), chain_unique h nat (st [9] none)
  · differ (fun r => r.1), chain_unique h { nat with hash := fun _ => .error (.named "Sub" "v") } (st [9] none)

end PyLean.TextLibs.Difflib.Wrong
