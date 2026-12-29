import PyLean.TextLibs.Fi.Read

/-! Lib/fileinput.py:426-439: _test, with its law -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Fi

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)
open Tm (sliceW isKey IsKey isKey_iff)

/-- The options in their order: the last of each kind counts. -/
def optsM : List V → V → V → M (V × V)
  | [], i, b => return (i, b)
  | p :: l, i, b => do
    let (o, a) ← unpackTwo p
    let i ← (do if (← isKey o "-i") = true then return .bool true else return i : M V)
    if (← isKey o "-b") = true then optsM l i a else optsM l i b
def OptsAt {β : Type} (w : World) (y : R β) (K : V → V → S → Prop) : List V → V → V → S → Prop
  | [], i, b, s => K i b s
  | p :: l, i, b, s => UnpackTwo p w s y fun o a s => IsKey o "-i" w s y fun c s =>
    let Go : V → S → Prop := fun i s => IsKey o "-b" w s y fun c s => (c = true → OptsAt w y K l i a s) ∧ (¬c = true → OptsAt w y K l i b s)
    (c = true → Go (.bool true) s) ∧ (¬c = true → Go i s)
theorem opts_iff {β : Type} {w} {y : R β} {K} {k : V × V → S → R β} (h : ∀ i b s, K i b s ↔ y = k (i, b) s) : ∀ {l i b s}, OptsAt w y K l i b s ↔ y = Then (optsM l i b w s) k
  | [], _, _, _ => h _ _ _
  | _ :: _, _, _, _ => by
    unfold OptsAt optsM; simp only [bind_run, then_then, ite_run, then_ite, pure_run, then_ok]
    exact unpackTwo_iff fun _ _ _ => isKey_iff fun _ _ => if_iff (isKey_iff fun _ _ => if_iff (opts_iff h) (opts_iff h)) (isKey_iff fun _ _ => if_iff (opts_iff h) (opts_iff h))
/-- `if line[-1:] == c: line = line[:-1]` -/
def chop (c : String) (v : V) : M V := do if (← isKey (← Tm.getM v (sliceW (.int (-1)) .none .none)) c) = true then Tm.getM v (sliceW .none (.int (-1)) .none) else return v
def Chop {β : Type} (c : String) (v : V) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop := Tm.GetM v (V.list [.meth (cs "slice"), .int (-1), .none, .none]) w s y fun e s => IsKey e c w s y fun b s =>
  (b = true → Tm.GetM v (V.list [.meth (cs "slice"), .none, .int (-1), .none]) w s y K) ∧ (¬b = true → K v s)
theorem chop_iff {β : Type} {c v w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : Chop c v w s y K ↔ y = Then (chop c v w s) k := by
  unfold Chop chop; simp only [bind_run, then_then, ite_run, then_ite]; exact Tm.get_iff fun _ _ => isKey_iff fun _ _ => if_iff (Tm.get_iff h) (h _ _)
/-- What is known in _test: nothing yet, or the iterator of the lines -/
inductive Demo | start | lines (it : V)
/-- The arguments, the options and the call of input(), up to the first line -/
def demoStart : M (Demo ⊕ V) := do
  let g ← readP (← call "import" [st "getopt"]) "getopt"
  let r ← callV g [← Tm.getM (← readP (cls "sys") "argv") (sliceW (.int 1) .none .none), st "ib:"]
  let (o, a) ← unpackTwo r
  let (i, b) ← optsM (← iterM o) (.bool false) (.bool false)
  let f ← call "input" [a] (kws [("inplace", i), ("backup", b)])
  return .inl (.lines (← call "iter" [f]))
/-- One line, or the last print() -/
def demoLine (k : Kinds) (it : V) : M (Demo ⊕ V) := do
  match ← tryE (call "next" [it]) ["StopIteration"] with
  | .inl _ => do
    let a ← call "lineno" []; let b ← call "filename" []; let c ← call "filelineno" []
    let _ ← call "print" [← Hs.modM k (st "%d: %s[%d]") [a, b, c]]; return .inr .none
  | .inr l => do
    let l ← chop "\r" (← chop "\n" l)
    let a ← call "lineno" []; let b ← call "filename" []; let c ← call "filelineno" []
    let f ← truthM (← call "isfirstline" [])
    let _ ← call "print" [← Hs.modM k (st "%d: %s[%d]%s %s") [a, b, c, if f = true then st "*" else st "", l]]; return .inl (.lines it)
def demoTurn (k : Kinds) : Demo → M (Demo ⊕ V) | .start => demoStart | .lines it => demoLine k it
def DemoAt (k : Kinds) (w : World) : Demo → S → R (Demo ⊕ V) → Prop
  | .start, s, r => On (w.ask "import" [.str (cs "getopt")] s) r fun m s => ReadP m "getopt" w s r fun g s => ReadP (.meth (cs "sys")) "argv" w s r fun v s => Tm.GetM v (V.list [.meth (cs "slice"), .int 1, .none, .none]) w s r fun v s =>
      Called g [v, .str (cs "ib:")] [] w s r fun p s => UnpackTwo p w s r fun o a s => Iter o w s r fun l s => OptsAt w r (fun i b s => On (w.ask "input" [a] s [(cs "inplace", i), (cs "backup", b)]) r fun f s =>
        On (w.ask "iter" [f] s) r fun it s => r = (.ok (.inl (.lines it)), s)) l (.bool false) (.bool false) s
  | .lines it, s, r => Or (w.ask "next" [it] s) ["StopIteration"] r
      (fun _ s => On (w.ask "lineno" [] s) r fun a s => On (w.ask "filename" [] s) r fun b s => On (w.ask "filelineno" [] s) r fun c s =>
        Hs.ModAt k (.str (cs "%d: %s[%d]")) [a, b, c] w s r fun t s => On (w.ask "print" [t] s) r fun _ s => r = (.ok (.inr .none), s))
      fun l s => Chop "\n" l w s r fun l s => Chop "\r" l w s r fun l s => On (w.ask "lineno" [] s) r fun a s => On (w.ask "filename" [] s) r fun b s => On (w.ask "filelineno" [] s) r fun c s => On (w.ask "isfirstline" [] s) r fun f s => Truth f w s r fun f s =>
        ∀ star, (f = true → star = .str (cs "*")) ∧ (¬f = true → star = .str []) → Hs.ModAt k (.str (cs "%d: %s[%d]%s %s")) [a, b, c, star, l] w s r fun t s => On (w.ask "print" [t] s) r fun _ s => r = (.ok (.inl (.lines it)), s)
theorem star_is {f : Bool} {x : V} : ((f = true → x = .str (cs "*")) ∧ (¬f = true → x = .str [])) ↔ x = (if f = true then st "*" else st "") := by cases f <;> simp [cs, st]
theorem demo_iff {k} : ∀ w a s r, DemoAt k w a s r ↔ r = demoTurn k a w s
  | w, .start, s, r => by
    unfold DemoAt demoTurn demoStart; simp only [bind_run]
    exact on_iff fun _ _ => readP_iff fun _ _ => readP_iff fun _ _ => Tm.get_iff fun _ _ => called_iff fun _ _ => unpackTwo_iff fun _ _ _ => iter_iff fun _ _ => opts_iff fun _ _ _ => on_iff fun _ _ => on_iff fun _ _ => Iff.rfl
  | w, .lines it, s, r => by
    unfold DemoAt demoTurn demoLine; simp only [bind_run, tryE_run]
    refine or_iff (fun _ _ => on_iff fun _ _ => on_iff fun _ _ => on_iff fun _ _ => Hs.mod_iff fun _ _ => on_iff fun _ _ => Iff.rfl) fun _ _ => chop_iff fun _ _ => chop_iff fun _ _ => on_iff fun _ _ => on_iff fun _ _ => on_iff fun _ _ => on_iff fun _ _ => truth_iff fun _ _ => ?_
    rw [one_iff fun _ => star_is]; exact Hs.mod_iff fun _ _ => on_iff fun _ _ => Iff.rfl
/-- `_test()` with a bound for the number of its lines -/
def demo (k : Kinds) (n : Nat) : World → S → Option (R V) := loopM (demoTurn k) n .start
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Fi
