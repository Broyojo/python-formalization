import PyLean.TextLibs.Pyd.Scan

/-! Wrong functions for the laws of Scan.lean, and the statement of the entry -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

def ScanRunLaw (p : V → Option V → Option V → Option V → M V) : Prop := ∀ c a b d k f e, Arg a .none k → Arg b .none f → Arg d .none e → ∀ w s, ScanRunAt c k f e w s (p c a b d w s)
theorem scanRun_here : ScanRunLaw scanRunA := fun _ _ _ _ _ _ _ h1 h2 h3 _ _ => by rw [arg_iff.1 h1, arg_iff.1 h2, arg_iff.1 h3]; exact scanRun_iff.2 rfl
/-- The interpreter has these modules. -/
def hasS (l : List String) : S := have_ [("sys.builtin_module_names", V.list (l.map st))]
theorem scanRun_wrong {p} (l) (a b d : Option V) (w) (h : look ["self.quit"] (p (.obj 1) a b d w (hasS l)) ≠ look ["self.quit"] (scanRunA (.obj 1) a b d w (hasS l))) : ¬ScanRunLaw p := fun L =>
  law_wrong (fun _ _ _ => scanRun_iff) ["self.quit"] w (hasS l) h (L (.obj 1) a b d _ _ _ (arg_iff.2 rfl) (arg_iff.2 rfl) (arg_iff.2 rfl) w (hasS l))
/-- A module a.b of the path, and what is asked about it -/
def pathW (l : List A) : World := tell (found ["a.b"] :: l)
/-- The callback of a scan that found something is a call of 1. -/
def isBack (c : Call) : Bool := c.fn == cs "call" && c.args.head? == some (.obj 1)
/-- The callback does not learn the path. -/
theorem scanRun_wrong1 : ¬ScanRunLaw (fun c a b d => altered (fun x => if isBack x = true then { x with args := (x.args.set 1 .none) } else x) (scanRunA c a b d)) :=
  scanRun_wrong [] (some (st "a")) none none (pathW [o 2, o 3, o 4, yes, o 5, tx "", o 6, tx "x", yes, o 7, tx "/a"]) (by decide +kernel)
/-- An empty word is as no word. -/
theorem scanRun_wrong2 : ¬ScanRunLaw (fun c a b d => scanRunA c (if a = some (st "") then none else a) b d) := scanRun_wrong ["a"] (some (st "")) none none (tell [o 2, tx "x"]) (by decide +kernel)
/-- The case of the word counts. -/
theorem scanRun_wrong3 : ¬ScanRunLaw (fun c a b d => do
    puts [(cs "self.quit", .bool false)]
    let _ ← eachP (builtinStep c (dflt a .none)) (← listM (← modA "sys" "builtin_module_names"))
    let _ ← call "pkgutil.walk_packages" [] [(cs "onerror", dflt d .none)]
    if (dflt b .none).truth = true then do let _ ← call "call" [dflt b .none]; return .none else return .none) := scanRun_wrong ["a"] (some (st "A")) none none (tell [o 2, tx "x", ok, found []]) (by decide +kernel)
/-- `__main__` is found too. -/
theorem scanRun_wrong4 : ¬ScanRunLaw (fun c a b d => do let _ ← call "call" [c, .none, st "__main__", st ""]; scanRunA c a b d) := scanRun_wrong ["__main__"] none none none (tell [found []]) (by decide +kernel)
/-- onerror is not handed to the walk. -/
theorem scanRun_wrong5 : ¬ScanRunLaw (fun c a b d => altered (renamed "pkgutil.walk_packages" fun x => { x with kw := [(cs "onerror", .none)] }) (scanRunA c a b d)) := scanRun_wrong [] none none (some (.obj 2)) (tell [found []]) (by decide +kernel)
/-- A module whose source cannot be read ends the scan. -/
theorem scanRun_wrong6 : ¬ScanRunLaw (fun c a b d w s => match scanRunA c a b d w s with | (.ok _, u) => if u.log.length = 7 then (.error (builtinX "OSError" []), u) else (.ok .none, u) | r => r) :=
  scanRun_wrong [] (some (st "a")) none none (pathW [o 2, o 3, o 4, yes, o 5, .error (builtinX "OSError" [])]) (by decide +kernel)
/-- A module that cannot be loaded is not reported. -/
theorem scanRun_wrong7 : ¬ScanRunLaw (fun c a b _ => scanRunA c a b none) := scanRun_wrong [] (some (st "a")) none (some (.obj 9)) (pathW [o 2, o 3, o 4, no, gone]) (by decide +kernel)
/-- The completer is not called. -/
theorem scanRun_wrong8 : ¬ScanRunLaw (fun c a _ d => scanRunA c a none d) := scanRun_wrong [] none (some (.obj 3)) none (tell [found []]) (by decide +kernel)
/-- A scanner that was told to quit before looks at nothing. -/
theorem scanRun_wrong9 : ¬ScanRunLaw (fun c a b d w s => if s.attrs (cs "self.quit") = none then scanRunA c a b d w { s with attrs := fun n => if n = cs "self.quit" then some (.bool true) else s.attrs n } |> fun r => (r.1, { r.2 with attrs := fun n => if n = cs "self.quit" then some (.bool true) else r.2.attrs n }) else scanRunA c a b d w s) :=
  scanRun_wrong [] none none none (tell [found []]) (by decide +kernel)

def AproposLaw (p : V → M V) : Prop := ∀ k w s, AproposAt k w s (p k w s)
theorem apropos_here : AproposLaw apropos := fun _ _ _ => apropos_iff.2 rfl
theorem apropos_wrong {p} (k : V) (w) (d : look [] (p k w ab) ≠ look [] (apropos k w ab)) : ¬AproposLaw p := fun L => law_wrong (fun _ _ _ => apropos_iff) [] w ab d (L k w ab)
/-- The context, its value, the filter, the scanner, its method, and what it finds -/
def aprW (l : List V) : World := tell [o 2, o 3, ok, o 4, o 5, duo (V.list l) .none]
/-- One that is found: path, name, description -/
def hit (n d : V) : V := V.list [.meth (cs "callback"), st "/x", n, d]
/-- A package is printed as a module. -/
theorem apropos_wrong1 : ¬AproposLaw (fun k => altered (renamed "print" fun c => if c.args = [st "a (package)", st ""] then { c with args := [st "a.__init__", st ""] } else c) (apropos k)) := apropos_wrong (st "k") (aprW [hit (st "a.__init__") (st "")]) (by decide +kernel)
/-- A dash is printed without a description. -/
theorem apropos_wrong2 : ¬AproposLaw (fun k => altered (renamed "print" fun c => if c.args = [st "a", st ""] then { c with args := [st "a", st "- "] } else c) (apropos k)) := apropos_wrong (st "k") (aprW [hit (st "a") (st "")]) (by decide +kernel)
/-- The key is not handed on. -/
theorem apropos_wrong3 : ¬AproposLaw (fun _ => apropos .none) := apropos_wrong (st "k") (aprW []) (by decide +kernel)
/-- Warnings are not ignored. -/
theorem apropos_wrong4 : ¬AproposLaw (fun k => altered (renamed "warnings.filterwarnings" fun c => { c with args := [st "default"] }) (apropos k)) := apropos_wrong (st "k") (aprW []) (by decide +kernel)
/-- The scanner gets no onerror. -/
theorem apropos_wrong5 : ¬AproposLaw (fun k => altered (renamed "call" fun c => { c with kw := [] }) (apropos k)) := apropos_wrong (st "k") (aprW []) (by decide +kernel)
def ScanHere : Prop := ScanRunLaw scanRunA ∧ AproposLaw apropos
theorem scanHere : ScanHere := ⟨scanRun_here, apropos_here⟩
end PyLean.TextLibs.Pdb.Out.Dt.Pd
