import PyLean.TextLibs.Pdb.ChainLaw
import PyLean.TextLibs.Pdb.ShowWrong

/-! Wrong functions for the laws of Pdb/ChainLaw.lean, and the statements of the entries -/

namespace PyLean.TextLibs.Pdb

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T E err W numE dget dset ddel strip)

structure Held (α : Type) where
  rest : Seen α
  queue : List T
  rc : List T
  chained : List Nat
  chainIx : Int
  task : Option Nat
  conv : List (Nat × List (T × Nat))
  tbLines : List (Nat × Option Int)
  stack : List (Nat × Option Int)
  index : Nat
  cur : Option Nat
  lineno : Option Int
  bot : Option Nat
  stopf : Option Nat
  deriving DecidableEq
def heldS {α : Type} (x : Except E α × P) : Held α :=
  let s := x.2
  ⟨seen x, s.queue, s.rc, s.chained, s.chainIx, s.task, s.conv, s.tbLines, s.stack, s.index, s.cur, s.lineno, s.w.bot, s.w.stopf⟩
def tk (o n : Bool) (t : String) (a b : Nat) : Tok := ⟨o, n, cs t, (1, a), (1, b)⟩
/-- 0 has the cause 1; 1 has the context 2; 2 has a suppressed context 0; 3 and 4 are the causes of each other; 5 is equal to 6, its cause; == of 7 and 8 raises; 2 has no traceback. The repr of 1 has 81 code points, that of 3 raises. -/
def V2 : Env := { V1 with
  cause := fun n => if n = 0 then some 1 else if n = 3 then some 4 else if n = 4 then some 3 else if n = 5 then some 6 else if n = 7 then some 8 else none
  context := fun n => if n = 1 then some 2 else if n = 2 then some 0 else none
  suppress := fun n => n = 2
  tb := fun n => if n = 2 then none else some [⟨1, 3, [(0, some 9)], 0⟩, ⟨2, 4, [(0, none)], 2⟩]
  sameX := fun _ a b => if a = 5 ∧ b = 6 then .ok true else if a = 7 then .error RV else .ok false
  reprV := fun _ n => if n = 1 then .ok (List.replicate 81 120) else if n = 3 then .error RV else .ok (cs "X" ++ Bd.num n)
  tokens := fun t => if t = cs "$a + $ b" then ([tk true false "$" 0 1, tk false true "a" 1 2, tk true false "+" 3 4, tk true false "$" 5 6, tk false true "b" 7 8], none)
    else if t = cs "$a$b" then ([tk true false "$" 0 1, tk false true "a" 1 2, tk true false "$" 2 3, tk false true "b" 3 4], none)
    else if t = cs "($a" then ([tk true false "(" 0 1, tk true false "$" 1 2, tk false true "a" 2 3], some ⟨"TokenError", []⟩)
    else ([], some ⟨"SyntaxError", []⟩) }
def Z3 : P := { Z0 with
  chained := [2, 1, 0], chainIx := 2, task := some 50, rc := [cs "p 1", cs " # c", cs " ", cs "x # y"], queue := [cs "q1"], lineno := some 5
  conv := [(V2.globals 1, [(cs "old", 7)])]
  aliases := [(cs "a", cs "b %1"), (cs "s", cs "p %*"), (cs "e", cs "%*"), (cs "t", cs "a %1"), (cs "l", cs "l"), (cs "m", cs "n ;; s"), (cs "two", cs "%2 %1")] }

/-! ### precmd and the convenience variables -/
theorem vars_wrong {p : Env → T → C T} (a) (h : heldS (p V2 a Z3) ≠ heldS (convVars V2 a Z3)) : ¬VarsLaw p := fun L => h (by rw [vars_only L])
/-- A '$' and a name with a blank between them -/
theorem vars_wrong1 : ¬VarsLaw (fun env l => convVars { env with tokens := fun t => ((env.tokens t).1.map fun t => if t.text = cs "b" then { t with start := (1, 6) } else t, (env.tokens t).2) } l) := vars_wrong (cs "$a + $ b") (by decide +kernel)
/-- Only the first one -/
theorem vars_wrong2 : ¬VarsLaw (fun env l s => match env.tokens l with | (t, none) => (.ok (pieces l 0 ((dollars none t).take 1)), s) | _ => convVars env l s) := vars_wrong (cs "$a$b") (by decide +kernel)
/-- A TokenError goes on -/
theorem vars_wrong3 : ¬VarsLaw (fun env l s => match env.tokens l with | (_, some e) => (.error e, s) | _ => convVars env l s) := vars_wrong (cs "($a") (by decide +kernel)
/-- Another exception is passed over -/
theorem vars_wrong4 : ¬VarsLaw (fun env l s => match env.tokens l with | (_, some _) => (.ok l, s) | _ => convVars env l s) := vars_wrong (cs "$?") (by decide +kernel)
/-- What stands behind the last name is dropped -/
theorem vars_wrong5 : ¬VarsLaw (fun env l s => match env.tokens l with | (t, none) => (.ok ((pieces l 0 (dollars none t)).take ((pieces l 0 (dollars none t)).length - (l.length - ((dollars none t).getLast?.map (·.2.1)).getD l.length))), s) | _ => convVars env l s) :=
  vars_wrong (cs "$a + $ b") (by decide +kernel)
/-- The '$' stays in front of the entry -/
theorem vars_wrong6 : ¬VarsLaw (fun env l s => match env.tokens l with | (t, none) => (.ok (pieces l 0 ((dollars none t).map fun x => (x.1 + 1, x.2))), s) | _ => convVars env l s) := vars_wrong (cs "$a$b") (by decide +kernel)
theorem precmd_wrong {p : Env → Nat → T → C T} (a) (h : heldS (p V2 3 a Z3) ≠ heldS (precmd V2 3 a Z3)) : ¬PrecmdLaw p := fun L => h (by rw [precmd_only L])
/-- One alias, not one after the other -/
theorem precmd_wrong1 : ¬PrecmdLaw (fun env n l s => match precmd env n l s with | (.ok t, s') => if (words l).head? = some (cs "t") then (.ok (cs "a" ++ (t.drop 1)), s') else (.ok t, s') | r => r) := precmd_wrong (cs "t 1") (by decide +kernel)
/-- No IndexError -/
theorem precmd_wrong2 : ¬PrecmdLaw (fun env n l s => match precmd env n l s with | (.error _, s') => (.ok [], s') | r => r) := precmd_wrong (cs "e") (by decide +kernel)
/-- What stands behind ';;' comes last -/
theorem precmd_wrong3 : ¬PrecmdLaw (fun env n l s => match precmd env n l { s with queue := [] } with | (r, s') => (r, { s' with queue := s.queue ++ s'.queue })) := precmd_wrong (cs "m") (by decide +kernel)
/-- ';;' is taken for alias too -/
theorem precmd_wrong4 : ¬PrecmdLaw (fun env n l s => match precmd env n l s with | (.ok t, s') => (match cutSub (cs ";;") t with | some (a, b) => (.ok (rstrip a), { s' with queue := lstrip b :: s'.queue }) | none => (.ok t, s')) | r => r) := precmd_wrong (cs "alias x a ;; b") (by decide +kernel)
/-- A parameter too few or too many is not told -/
theorem precmd_wrong5 : ¬PrecmdLaw (fun env n l s => match precmd env n l s with | (r, s') => (r, { s' with out := s.out })) := precmd_wrong (cs "a") (by decide +kernel)
theorem precmd_wrong6 : ¬PrecmdLaw (fun env n l s => match words l with | [a, b, _] => precmd env n (spaced [a, b]) s | _ => precmd env n l s) := precmd_wrong (cs "a 1 2") (by decide +kernel)

/-! ### The chain -/
theorem tb_wrong {p : Env → Option (List TbE) ⊕ Nat → C (List Nat × Option (List TbE))} (d x) (h : heldS (p { V2 with maxDepth := d } x Z3) ≠ heldS (tbAndExceptions { V2 with maxDepth := d } x Z3)) : ¬TbLaw p := fun L => h (by rw [tb_only L])
/-- The newest first -/
theorem tb_wrong1 : ¬TbLaw (fun env x s => match tbAndExceptions env x s with | (.ok (l, t), s) => (.ok (l.reverse, t), s) | r => r) := tb_wrong 9 (.inr 0) (by decide +kernel)
/-- A context does not count -/
theorem tb_wrong2 : ¬TbLaw (fun env x => tbAndExceptions { env with suppress := fun _ => true } x) := tb_wrong 9 (.inr 0) (by decide +kernel)
/-- An exception that is equal to another one is another one -/
theorem tb_wrong3 : ¬TbLaw (fun env x => tbAndExceptions { env with sameX := fun _ _ _ => .ok false } x) := tb_wrong 9 (.inr 5) (by decide +kernel)
/-- The greatest number is not told -/
theorem tb_wrong4 : ¬TbLaw (fun env x s => match tbAndExceptions env x s with | (r, s') => (r, { s' with out := s.out })) := tb_wrong 2 (.inr 0) (by decide +kernel)
/-- One more than the greatest number -/
theorem tb_wrong5 : ¬TbLaw (fun env x => tbAndExceptions { env with maxDepth := env.maxDepth + 1 } x) := tb_wrong 2 (.inr 0) (by decide +kernel)
/-- The traceback of the oldest one -/
theorem tb_wrong6 : ¬TbLaw (fun env x s => match tbAndExceptions env x s with | (.ok (l, t), s) => (.ok (l, match l with | y :: _ => env.tb y | [] => t), s) | r => r) := tb_wrong 9 (.inr 0) (by decide +kernel)
/-- A suppressed context counts -/
theorem tb_wrong7 : ¬TbLaw (fun env x => tbAndExceptions { env with suppress := fun _ => false } x) := tb_wrong 9 (.inr 2) (by decide +kernel)
theorem hold_wrong {p : List Nat → C Unit → C Unit} (l b) (h : heldS (p l b Z3) ≠ heldS (hold l b Z3)) : ¬HoldLaw p := fun L => h (by rw [hold_only L])
/-- They stay when the body raises -/
theorem hold_wrong1 : ¬HoldLaw (fun l b s => match b { s with chained := l, chainIx := (l.length : Int) - 1 } with | (.ok u, s) => (.ok u, { s with chained := [], chainIx := 0 }) | r => r) := hold_wrong [1] (raise RV.e) (by decide +kernel)
/-- The first one is the current one -/
theorem hold_wrong2 : ¬HoldLaw (fun l b s => match b { s with chained := l, chainIx := 0 } with | (r, s) => (r, { s with chained := [], chainIx := 0 })) := hold_wrong [1, 2] (fun s => message (Bd.num s.chainIx) [10] s) (by decide +kernel)
/-- The exceptions before come back -/
theorem hold_wrong3 : ¬HoldLaw (fun l b s => match hold l b s with | (r, s') => (r, { s' with chained := s.chained, chainIx := s.chainIx })) := hold_wrong [1] (pure ()) (by decide +kernel)
theorem exceptions_wrong {p : Env → T → C Unit} (a) (h : heldS (p V2 a Z3) ≠ heldS (doExceptions V2 a Z3)) : ¬ExceptionsLaw p := fun L => h (by rw [exceptions_only L])
/-- The length of a repr is not looked at -/
theorem exceptions_wrong1 : ¬ExceptionsLaw (fun env a => doExceptions { env with reprV := fun _ _ => .ok (cs "x") } a) := exceptions_wrong [] (by decide +kernel)
/-- A negative number counts from the end -/
theorem exceptions_wrong2 : ¬ExceptionsLaw (fun env a s => if a = cs "-1" then doExceptions env (cs "2") s else doExceptions env a s) := exceptions_wrong (cs "-1") (by decide +kernel)
/-- The current number stays -/
theorem exceptions_wrong3 : ¬ExceptionsLaw (fun env a s => match doExceptions env a s with | (r, s') => (r, { s' with chainIx := s.chainIx })) := exceptions_wrong (cs "1") (by decide +kernel)
/-- One without a traceback is taken -/
theorem exceptions_wrong4 : ¬ExceptionsLaw (fun env a => doExceptions { env with tb := fun n => some ((env.tb n).getD [⟨1, 1, [], 0⟩]) } a) := exceptions_wrong (cs "0") (by decide +kernel)
/-- The entry is not printed -/
theorem exceptions_wrong5 : ¬ExceptionsLaw (fun env a s => match doExceptions env a s with | (r, s') => (r, if a = cs "1" then { s' with out := s.out } else s')) := exceptions_wrong (cs "1") (by decide +kernel)

/-! ### The state of a stop -/
theorem forget_wrong {p : Env → C Unit} (h : heldS (p V2 Z3) ≠ heldS (forget V2 Z3)) : ¬ForgetLaw p := fun L => h (by rw [forget_only L])
/-- The convenience variables stay -/
theorem forget_wrong1 : ¬ForgetLaw (fun env s => match forget env s with | (r, s') => (r, { s' with conv := s.conv })) := forget_wrong (by decide +kernel)
/-- The lines of the traceback stay -/
theorem forget_wrong2 : ¬ForgetLaw (fun env s => match forget env s with | (r, s') => (r, { s' with tbLines := s.tbLines })) := forget_wrong (by decide +kernel)
/-- The exceptions go -/
theorem forget_wrong3 : ¬ForgetLaw (fun env s => match forget env s with | (r, s') => (r, { s' with chained := [] })) := forget_wrong (by decide +kernel)
def Z4 : P := { Z3 with w := { Z3.w with bot := some 1, stopf := some 2 } }
theorem reset_wrong {p : Env → C Unit} (h : heldS (p V2 Z4) ≠ heldS (reset V2 Z4)) : ¬ResetLaw p := fun L => h (by rw [reset_only L])
/-- Only forget -/
theorem reset_wrong1 : ¬ResetLaw forget := reset_wrong (by decide +kernel)
/-- Only that of the Bdb -/
theorem reset_wrong2 : ¬ResetLaw (fun _ s => (.ok (), { s with w := Bd.reset s.w })) := reset_wrong (by decide +kernel)
/-- The bottom frame stays -/
theorem reset_wrong3 : ¬ResetLaw (fun env s => match reset env s with | (r, s') => (r, { s' with w := { s'.w with bot := s.w.bot } })) := reset_wrong (by decide +kernel)
theorem setup_wrong {p : Env → Option Nat → Option (List TbE) → C Unit} (f t) (h : heldS (p V2 f t Z3) ≠ heldS (setup V2 f t Z3)) : ¬SetupLaw p := fun L => h (by rw [setup_only L])
/-- The lines are tb_lineno of the traceback -/
theorem setup_wrong1 : ¬SetupLaw (fun env f t s => match setup env f t s with | (r, s') => (r, { s' with tbLines := (t.getD []).map fun e => (e.frame, some e.line) })) := setup_wrong none (V2.tb 1) (by decide +kernel)
/-- Comments are kept -/
theorem setup_wrong2 : ¬SetupLaw (fun env f t s => match setup env f t s with | (r, s') => (r, { s' with queue := s.rc.filter fun l => strip l ≠ [] })) := setup_wrong (some 1) none (by decide +kernel)
/-- The .pdbrc lines come behind the queue -/
theorem setup_wrong3 : ¬SetupLaw (fun env f t s => match setup env f t s with | (r, s') => (r, { s' with queue := s.queue ++ s'.queue })) := setup_wrong (some 1) none (by decide +kernel)
/-- The task is not set -/
theorem setup_wrong4 : ¬SetupLaw (fun env f t s => match setup env f t { s with task := none } with | (r, s') => (r, { s' with task := s.task })) := setup_wrong (some 1) none (by decide +kernel)
/-- Without any frame nothing is raised -/
theorem setup_wrong5 : ¬SetupLaw (fun env f t s => match setup env f t s with | (.error _, s') => (.ok (), s') | r => r) := setup_wrong none none (by decide +kernel)
def Wz : W := { Z3.w with fr := fun i => { back := if i = 2 then some 1 else none, line := 1, code := ⟨if i = 2 then cs "/b.py" else cs "/c.py", cs "f", 1, false, []⟩ } }
def Z5 : P := { Z3 with w := Wz }
theorem older_z : Bd.Older Wz := fun f g h => by
  by_cases k : f = 2
  · subst k; cases h; decide
  · simp only [Wz, if_neg k] at h; cases h
theorem backs_z : Backs Z5.w (some 2) [2, 1] := .up (.up .out)
theorem save_wrong {p : Env → Nat → Option Nat → C Unit} (r : Except Raised Int) (h : heldS (p { V2 with mtime := fun _ _ => r } 3 (some 2) Z5) ≠ heldS (saveMtimes { V2 with mtime := fun _ _ => r } 3 (some 2) Z5)) : ¬SaveLaw p := fun L => by
  have g := goes_each (α := Nat) (mtimeStep { V2 with mtime := fun _ _ => r }) [2, 1] Z5
  exact h (by rw [show (3 : Nat) = Bd.fuel (some 2) from rfl, L _ _ _ _ _ older_z backs_z g, save_proven _ _ _ _ _ older_z backs_z g])
/-- The first frame only -/
theorem save_wrong1 : ¬SaveLaw (fun env _ => saveMtimes env 1) := save_wrong (.ok 4) (by decide +kernel)
/-- An OSError goes on -/
theorem save_wrong2 : ¬SaveLaw (fun env => saveMtimes { env with mtime := fun i f => match env.mtime i f with | .error r => .error { r with exc := false } | r => r }) := save_wrong (.error RV) (by decide +kernel)
/-- A KeyboardInterrupt is passed over -/
theorem save_wrong3 : ¬SaveLaw (fun env => saveMtimes { env with mtime := fun i f => match env.mtime i f with | .error r => .error { r with exc := true } | r => r }) := save_wrong (.error RK) (by decide +kernel)

/-! ### The statements of the entries -/
def PrecmdHere : Prop := VarsLaw convVars ∧ VarsWoven convVars ∧ PrecmdLaw precmd
theorem precmdHere : PrecmdHere := ⟨vars_proven, vars_woven, precmd_proven⟩
def ChainHere : Prop := TbLaw tbAndExceptions ∧ HoldLaw hold ∧ ExceptionsLaw doExceptions
theorem chainHere : ChainHere := ⟨tb_proven, hold_proven, exceptions_proven⟩
def StopHere : Prop := ForgetLaw forget ∧ ResetLaw reset ∧ SaveLaw saveMtimes ∧ SetupLaw setup
theorem stopHere : StopHere := ⟨forget_proven, reset_proven, save_proven, setup_proven⟩
/-- Refuted: the only exception that a line can raise before it runs is one of the tokenizer. -/
def PrecmdTold : Prop := ∀ env line s, (env.tokens line).2 = none → strip line ≠ [] → ∀ n e s1, precmd env n line s = (.error e, s1) → e = fuelOut
theorem precmdTold_refuted : ¬PrecmdTold := fun h => by
  have := h { V2 with tokens := fun _ => ([], none) } (cs "e") Z3 rfl (by decide +kernel) 3 (err "IndexError" (cs "list index out of range")) Z3 rfl
  revert this; decide +kernel
/-- Refuted: when an exception has a cause that is another object, that one is in the chain, as long as there is room. -/
def CauseShown : Prop := ∀ env x y s l t s1, env.cause x = some y → y ≠ x → 2 ≤ env.maxDepth → tbAndExceptions env (.inr x) s = (.ok (l, t), s1) → y ∈ l
theorem causeShown_refuted : ¬CauseShown := fun h => by
  have := h V2 5 6 Z3 [5] (V2.tb 5) (tock Z3) rfl (by decide) (by decide) rfl
  revert this; decide
end PyLean.TextLibs.Pdb
