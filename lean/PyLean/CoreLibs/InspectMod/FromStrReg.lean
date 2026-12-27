import PyLean.CoreLibs.InspectMod.FromStr2

/-! What the registry names for FromStr.lean and FromStr2.lean, with wrong functions in a small outside. -/

namespace PyLean.CoreLibs.InspectMod

open PyLean PyLean.CoreLibs.Cli

def wsS (c : Nat) : Bool := c = 32 ∨ c = 10
/-- `(a, $b)` with a line feed, for one line; `$$` for two lines; for the line `x` a token and an exception; else no tokens. -/
def tkS (l : List PStr) : Toks Nat :=
  if l = [cs "(a, $b)"] then ([(.encoding, cs "utf-8"), (.op, cs "("), (.other, cs "a"), (.op, cs ","), (.op, cs "$"), (.other, cs "b"), (.op, cs ")"), (.other, [10]), (.other, [32])], none)
  else if l = [cs "$", cs "$"] then ([(.encoding, cs "utf-8"), (.op, cs "$"), (.op, cs "$")], some (.py "TokenError" [])) else if l = [cs "x"] then ([(.encoding, []), (.other, cs "x")], some (.py "TokenError" [])) else if l = [cs "y"] then ([(.other, cs "y")], none) else ([], none)
/-- Wrong ones: the marker stays; its number counts from 1; no space after a comma; the white space at the end stays; an empty line is given to the tokenizer; a second marker is taken; the exception of the tokenizer is dropped; any first token is taken; what is not ASCII passes. -/
theorem stripWrong : let S := StripIs wsS tkS; let f := stripSyntax wsS tkS
    ¬ OnlyP S (fun s => (f s).map fun r => (if r.2.isSome then cs "($" ++ r.1.tail else r.1, r.2)) ∧ ¬ OnlyP S (fun s => (f s).map fun r => (r.1, r.2.map (· + 1))) ∧ ¬ OnlyP S (fun s => (f s).map fun r => (r.1.filter (· ≠ 32), r.2)) ∧ ¬ OnlyP S (stripSyntax (fun _ => false) tkS) ∧
    ¬ OnlyP S (fun s => if s = [] then .ok ([], none) else match tkS (lines s) with | (_ :: l, e) => stripGo e l [] 0 none | _ => .error (.py "StopIteration" [])) ∧ ¬ OnlyP S (stripSyntax wsS fun l => ((tkS l).1.take 2, (tkS l).2)) ∧ ¬ OnlyP S (stripSyntax wsS fun l => ((tkS l).1, none)) ∧
    ¬ OnlyP S (stripSyntax wsS fun l => match tkS l with | ((_, t) :: r, e) => ((.encoding, t) :: r, e) | r => r) ∧ ¬ OnlyP S (fun s => f (s.map fun c => if c ≥ 128 then 120 else c)) := by
  have h : ∀ (f' : PStr → Except (Exc Nat) (PStr × Option Nat)) (i : PStr), f' i ≠ stripSyntax wsS tkS i → ¬ OnlyP (StripIs wsS tkS) f' := fun f' i hn => notOnlyP (stripE wsS tkS) i hn
  exact ⟨h _ (cs "(a, $b)") (by decide +kernel), h _ (cs "(a, $b)") (by decide +kernel), h _ (cs "(a, $b)") (by decide +kernel), h _ (cs "(a, $b)") (by decide +kernel), h _ (cs "\n(a, $b)") (by decide +kernel), h _ (cs "$\n$") (by decide +kernel), h _ (cs "x") (by decide +kernel), h _ (cs "y") (by decide +kernel), h _ [233] (by decide +kernel)⟩
def StripRow : Prop := (∀ (U : Type) (space : Nat → Bool) (tok : List PStr → Toks U), OnlyP (StripIs space tok) (stripSyntax space tok)) ∧ (type_of% stripWrong)
theorem stripRow_proven : StripRow := ⟨fun _ => stripE, stripWrong⟩
/-- The text `m` has a marked parameter `a` with the default `B`, `p` is without a marker: `(a=X.y, *r, k=B+1, **w)`; `n` has an annotation, `e` is a SyntaxError, `o` another error. In the module 20 the name B is 7; X.y is only among all modules, 8; C is a NameError in both, D is an object of another class. -/
def Wq : SQ Sm Nat := { V with
  get := fun o n => look 11 [o, nameNum n] (([((40, "__module__"), 28), ((41, "__objclass__"), 43), ((43, "__module__"), 28), ((20, "__dict__"), 20), ((40, "__self__"), 10), ((41, "__self__"), 9), ((42, "__self__"), 0)] : List ((Nat × String) × Nat)).lookup (o, n))
  tok := fun l => if l = [cs "m"] then ([(.encoding, []), (.op, cs "$"), (.other, cs "m")], none) else if l = [cs "z"] then ([(.encoding, []), (.op, cs "$"), (.other, cs "z")], none) else ([(.encoding, []), (.other, l.flatten)], none)
  space := wsS
  parse := fun p => if p = cs "def foom: pass" then .ok { args := [(cs "a", false), (cs "b", false)], defaults := [.name (cs "B") true] }
    else if p = cs "def foop: pass" then .ok { args := [(cs "a", false)], defaults := [.attr (.name (cs "X") true) (cs "y")], vararg := some (cs "r", false), kwonly := [(cs "k", false), (cs "l", false)], kwDefaults := [some (.bin (.name (cs "B") true) .add (.const 1)), none], kwarg := some (cs "w", false) }
    else if p = cs "def foon: pass" then .ok { args := [(cs "a", true)] } else if p = cs "def fooz: pass" then .ok {} else if p = cs "def foov: pass" then .ok { posonly := [(cs "a", false)], defaults := [.node 1 (.cons (.name (cs "C") true) .nil)] }
    else if p = cs "def food: pass" then .ok { posonly := [(cs "a", false)], defaults := [.name (cs "D") true] } else if p = cs "def fooe: pass" then .error (.py "SyntaxError" []) else .error (.py "MemoryError" [])
  isSyntaxError := fun e => match e with | .py "SyntaxError" _ => true | _ => false
  isNameError := fun e => match e with | .py "NameError" _ => true | _ => false
  isValueError := fun e => match e with | .py "ValueError" _ => true | _ => false
  evalMod := fun m s => do let _ ← op 50 [m.getD 0] 0; if m = some 20 ∧ s = cs "B" then pure 7 else if s = cs "D" then pure 99 else err "NameError" s
  evalSys := fun s => do let _ ← op 51 [] 0; if s = cs "X.y" then pure 8 else if s = cs "B" then pure 6 else err "NameError" s
  simple := fun v => pure (v ≠ 99)
  binop := fun o a b => op 52 [a, b] (if o = .add then a + b else 0)
  lit := fun e => match e with | .const v => op 53 [v] v | _ => err "ValueError" (cs "malformed node")
  sysModule := fun n => op 54 [n] (if n = 28 then 20 else 0) }
instance : DecidableEq (Out (Exc Nat) Sm (Expr Nat)) := inferInstanceAs (DecidableEq (Except (Exc Nat) (Expr Nat) × Sm))
instance : DecidableEq (Out (Exc Nat) Sm (Nat × Sig Nat)) := inferInstanceAs (DecidableEq (Except (Exc Nat) (Nat × Sig Nat) × Sm))
/-- Wrong RewriteSymbolics: the names among all modules go first; a value of any class is taken; a NameError passes; the right side goes first; `*` is taken; a chain gives its last name; a name inside another node stays. -/
theorem visitWrong : let S := fun (e : Expr Nat) (s : Sm) (R : Out (Exc Nat) Sm (Expr Nat)) k => VisitIs Wq R (some 20) e k s; let f := visit Wq (some 20)
    ¬ Only S (visit { Wq with evalMod := fun _ => Wq.evalSys, evalSys := Wq.evalMod (some 20) } (some 20)) ∧ ¬ Only S (visit { Wq with simple := fun _ => pure true } (some 20)) ∧ ¬ Only S (visit { Wq with isNameError := fun _ => false } (some 20)) ∧
    ¬ Only S (fun e => match e with | .bin l o r => do let r ← f r; let l ← f l; f (.bin l o r) | e => f e) ∧ ¬ Only S (fun e => match e with | .bin l .other r => f (.bin l .sub r) | e => f e) ∧ ¬ Only S (fun e => match e with | .attr _ a => f (.name a true) | e => f e) ∧
    ¬ Only S (fun e => match e with | .node k c => pure (.node k c) | e => f e) := by
  have h := visitE Wq (some 20)
  exact ⟨notOnly h (.name (cs "B") true) s0 (by decide +kernel), notOnly h (.name (cs "D") true) s0 (by decide +kernel), notOnly h (.name (cs "C") true) s0 (by decide +kernel), notOnly h (.bin (.name (cs "B") true) .add (.name (cs "C") true)) s0 (by decide +kernel), notOnly h (.bin (.const 1) .other (.const 1)) s0 (by decide +kernel),
    notOnly h (.attr (.name (cs "X") true) (cs "y")) s0 (by decide +kernel), notOnly h (.node 1 (.name (cs "B") true)) s0 (by decide +kernel)⟩
/-- Wrong `_signature_fromstr`: `skip_bound_arg` is always on, or off; a module is kept without it; the first parameter keeps its kind; without a marker the first goes too; `__objclass__` is not asked; the parse error passes, or every one is caught; the module is not looked at; the class is another; defaults are left out;
an annotation is dropped; a missing first parameter is no error. -/
theorem fromstrWrong : let S := FromstrIs Wq; let f := fromstr Wq
    ¬ Only S (fun i => f { i with skip := true }) ∧ ¬ Only S (fun i => f { i with skip := false }) ∧ ¬ Only S (fromstr { Wq with isinst := fun _ _ => pure false }) ∧ ¬ Only S (fun i => do let r ← f i; pure (r.1, { r.2 with params := r.2.params.map fun p => if p.kind = .posOnly then { p with kind := .posKw } else p })) ∧
    ¬ Only S (fun i => do let r ← f i; pure (r.1, { r.2 with params := if i.sig = cs "p" then r.2.params.tail else r.2.params })) ∧ ¬ Only S (fromstr { Wq with get := fun o n => if n = "__objclass__" then err "AttributeError" [] else Wq.get o n }) ∧ ¬ Only S (fromstr { Wq with isSyntaxError := fun _ => false }) ∧ ¬ Only S (fromstr { Wq with isSyntaxError := fun _ => true }) ∧
    ¬ Only S (fromstr { Wq with sysModule := fun _ => pure 0 }) ∧ ¬ Only S (fun i => f { i with cls := 1 }) ∧ ¬ Only S (fromstr { Wq with parse := fun p => (Wq.parse p).map fun a => { a with defaults := [] } }) ∧ ¬ Only S (fromstr { Wq with parse := fun p => (Wq.parse p).map fun a => { a with args := a.args.map fun x => (x.1, false) } }) ∧
    ¬ Only S (fromstr { Wq with isValueError := fun _ => false }) ∧ ¬ Only S (fun i => tryX (f i) fun e => match e with | .py "AssertionError" _ => some (pure (i.cls, ⟨[], none⟩)) | _ => none) := by
  have h := fromstrE Wq
  exact ⟨notOnly h ⟨3, 41, cs "m", false⟩ s0 (by decide +kernel), notOnly h ⟨3, 41, cs "m", true⟩ s0 (by decide +kernel), notOnly h ⟨3, 40, cs "m", false⟩ s0 (by decide +kernel), notOnly h ⟨3, 42, cs "m", true⟩ s0 (by decide +kernel), notOnly h ⟨3, 40, cs "p", true⟩ s0 (by decide +kernel), notOnly h ⟨3, 41, cs "p", true⟩ s0 (by decide +kernel),
    notOnly h ⟨3, 40, cs "e", true⟩ s0 (by decide +kernel), notOnly h ⟨3, 40, cs "o", true⟩ s0 (by decide +kernel), notOnly h ⟨3, 40, cs "p", true⟩ s0 (by decide +kernel), notOnly h ⟨3, 40, cs "p", true⟩ s0 (by decide +kernel), notOnly h ⟨3, 40, cs "p", true⟩ s0 (by decide +kernel), notOnly h ⟨3, 40, cs "n", true⟩ s0 (by decide +kernel),
    notOnly h ⟨3, 40, cs "v", true⟩ s0 (by decide +kernel), notOnly h ⟨3, 41, cs "z", true⟩ s0 (by decide +kernel)⟩
def FromstrRow : Prop := (∀ (ω U : Type) (_ : DecidableEq U) (W : SQ ω U), Only (FromstrIs W) (fromstr W) ∧ ∀ m, Only (fun e s (R : Out (Exc U) ω (Expr U)) k => VisitIs W R m e k s) (visit W m)) ∧ (type_of% visitWrong) ∧ (type_of% fromstrWrong)
theorem fromstrRow_proven : FromstrRow := ⟨fun _ _ _ W => ⟨fromstrE W, visitE W⟩, visitWrong, fromstrWrong⟩
end PyLean.CoreLibs.InspectMod
