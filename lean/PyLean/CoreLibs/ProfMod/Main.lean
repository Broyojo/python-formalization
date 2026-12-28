import PyLean.CoreLibs.ProfMod.Tracing

/-! `main` of Lib/profile.py and of Lib/profiling/tracing/__init__.py, CPython 3.15.2. The option parser, the files, `compile`, `runctx` and `sys.exit` are any functions; the options that the parser gets are data. -/

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace PyLean.CoreLibs.ProfMod.M
open PyLean.CoreLibs.PstatsMod

/-- A default: None, False, an int; what `parse_args` gives for the sort: an int or a text -/
inductive Val where
  | none | false | int (n : Int) | text (t : Txt)
  deriving DecidableEq, Repr
/-- One `add_option` -/
structure Option' where
  names : List Txt
  dest : Txt
  help : Txt
  default : Val
  storeTrue : Bool := false
  choices : List Txt := []
  deriving DecidableEq, Repr
structure Parser where
  usage : Txt
  interspersed : Bool
  options : List Option'
  deriving DecidableEq, Repr
/-- profile.py, :567-576 -/
def parserP : Parser := ⟨tx "profile.py [-o output_file_path] [-s sort] [-m module | scriptfile] [arg] ...", false, [
  ⟨[tx "-o", tx "--outfile"], tx "outfile", tx "Save stats to <outfile>", .none, false, []⟩,
  ⟨[tx "-m"], tx "module", tx "Profile a library module.", .false, true, []⟩,
  ⟨[tx "-s", tx "--sort"], tx "sort", tx "Sort order when printing to stdout, based on pstats.Stats class", .int (-1), false, []⟩]⟩
/-- `sorted` of texts -/
def sorted (l : List Txt) : List Txt := l.foldr (fun a l => l.takeWhile (fun b => ltTxt b a) ++ a :: l.dropWhile fun b => ltTxt b a) []
/-- profiling/tracing/__init__.py, :153-163 -/
def parserC : Parser := ⟨tx "cProfile.py [-o output_file_path] [-s sort] [-m module | scriptfile] [arg] ...", false, [
  ⟨[tx "-o", tx "--outfile"], tx "outfile", tx "Save stats to <outfile>", .none, false, []⟩,
  ⟨[tx "-s", tx "--sort"], tx "sort", tx "Sort order when printing to stdout, based on pstats.Stats class", .int 2, false, sorted sortDefault.keys⟩,
  ⟨[tx "-m"], tx "module", tx "Profile a library module", .false, true, []⟩]⟩
/-- What `parse_args` gives -/
structure Opts where
  outfile : Option Txt
  module : Bool
  sort : Val
  deriving DecidableEq, Repr
/-- A value among the globals -/
inductive GV where
  | none | text (t : Txt) | runModule | spec (name origin : Txt) | other (id : Nat)
  deriving DecidableEq, Repr
/-- What is run: the text of the call of `run_module`, or a code object -/
inductive Prog where
  | text (t : Txt) | code (id : Nat)
  deriving DecidableEq, Repr
/-- The dict of globals, by identity: a new dict of `main` itself, or the very `__dict__` of the module that is now `sys.modules['__main__']`; and what it holds -/
inductive Which where
  | own | module
  deriving DecidableEq, Repr
structure Scope where
  which : Which
  names : Dict Txt GV
  deriving DecidableEq, Repr
/-- The parts of `sys` that change -/
structure Sys where
  argv : List Txt
  path : List Txt
  stdout : Bool := true
  /-- `sys.modules['__main__']` is the new module -/
  newMain : Bool := false
  deriving DecidableEq, Repr
structure World (ω : Type) where
  usage : Parser → ω → Option Exc × ω
  parse : Parser → List Txt → ω → R (Opts × List Txt) × ω
  abspath : Txt → ω → R Txt × ω
  opens : Txt → ω → R Nat × ω
  read : Nat → ω → R Nat × ω
  /-- `compile(source, name, 'exec')`, with `module='__main__'` or without -/
  compile : Nat → Txt → Bool → ω → R Nat × ω
  close : Nat → ω → Option Exc × ω
  /-- the dict of the module that `module_from_spec` makes for the name and the origin -/
  fromSpec : Txt → Txt → Dict Txt GV
  runctx : Prog → Scope → Option Txt → Val → Sys → ω → R Unit × (Sys × ω)
  /-- the errno of a BrokenPipeError (which may be None), none for any other exception -/
  broken : Exc → Option (Option Int)
variable {ω : Type} (W : World ω)
/-- `SystemExit(n)`, `SystemExit(None)` -/
def exited (n : Option Int) : Exc := .raised (tx "SystemExit") (match n with | some n => dec n | none => tx "None")
/-- `posixpath.dirname` -/
def dirname (p : Txt) : Txt :=
  let head := p.take (p.length - (basename p).length)
  if head ≠ [] ∧ head ≠ List.replicate head.length 47 then (head.reverse.dropWhile (· == 47)).reverse else head
/-- `with io.open_code(progname) as fp: code = compile(fp.read(), progname, 'exec')` -/
def compiled (c : Bool) (prog : Txt) (w : ω) : R Nat × ω := match W.opens prog w with
  | (.error e, w) => (.error e, w)
  | (.ok f, w) =>
    let r : R Nat × ω := match W.read f w with
      | (.error e, w) => (.error e, w)
      | (.ok src, w) => W.compile src prog c w
    match W.close f r.2 with
    | (some e, w) => (.error e, w)
    | (none, w) => (r.1, w)
/-- The names of a script; `new` has those of the new module. -/
def names (c : Bool) (prog : Txt) (new : Dict Txt GV) : Dict Txt GV :=
  if c then (((new.set (tx "__spec__") .none).set (tx "__file__") (.text prog)).set (tx "__name__") (.text (tx "__main__"))).set (tx "__package__") .none
  else [(tx "__spec__", .spec (tx "__main__") prog), (tx "__file__", .text prog), (tx "__name__", .text (tx "__main__")), (tx "__package__", .none)]
/-- The globals: `module.__dict__` itself, :190-206, or a dict display, profile.py, :601-606 -/
def globals (c : Bool) (prog : Txt) (new : Dict Txt GV) : Scope := ⟨if c then .module else .own, names c prog new⟩
/-- The code and the globals: profile.py, :591-610; tracing, :178-206 -/
def prepare (c module : Bool) (a : Txt) (s : Sys) (w : ω) : R (Prog × Scope) × (Sys × ω) :=
  if module then (.ok (.text (tx "run_module(modname, run_name='__main__')"), ⟨.own, [(tx "run_module", .runModule), (tx "modname", .text a)]⟩), (s, w))
  else
    let s := { s with path := dirname a :: s.path }
    match compiled W c a w with
    | (.error e, w) => (.error e, (s, w))
    | (.ok code, w) => (.ok (.code code, globals c a (W.fromSpec (tx "__main__") a)), ({ s with newMain := s.newMain || c }, w))
def outFile (o : Option Txt) (w : ω) : R (Option Txt) × ω := match o with
  | none => (.ok none, w)
  | some f => match W.abspath f w with | (.error e, w) => (.error e, w) | (.ok f, w) => (.ok (some f), w)
/-- After the parsing -/
def rest (c : Bool) (p : Parser) (o : Opts) (s : Sys) (w : ω) : R Parser × (Sys × ω) := match outFile W o.outfile w with
  | (.error e, w) => (.error e, (s, w))
  | (.ok outfile, w) => match s.argv with
    | [] => match W.usage p w with
      | (some e, w) => (.error e, (s, w))
      | (none, w) => (.ok p, (s, w))
    | a :: _ => match prepare W c o.module a s w with
      | (.error e, r) => (.error e, r)
      | (.ok (code, globs), (s, w)) => match W.runctx code globs outfile o.sort s w with
        | (.ok _, r) => (.ok p, r)
        | (.error e, (s, w)) => match W.broken e with
          | some n => (.error (exited n), ({ s with stdout := false }, w))
          | none => (.error e, (s, w))
/-- `main()`, profile.py, :563-619, and with `c` that of tracing, :147-216. It returns the parser. -/
def main (c : Bool) (s : Sys) (w : ω) : R Parser × (Sys × ω) :=
  let p := if c then parserC else parserP
  if s.argv.drop 1 = [] then match W.usage p w with
    | (some e, w) => (.error e, (s, w))
    | (none, w) => (.error (exited (some 2)), (s, w))
  else match W.parse p (s.argv.drop 1) w with
  | (.error e, w) => (.error e, (s, w))
  | (.ok (o, args), w) => rest W c p o { s with argv := args } w

/-! ### The law -/

/-- The names that a script sees: for cProfile those of a new module with four of them set (no `__spec__`), in its own dict; else just the four, with a spec -/
def Named (c : Bool) (prog : Txt) (new g : Dict Txt GV) : Prop :=
  g.get (tx "__file__") = some (.text prog) ∧ g.get (tx "__name__") = some (.text (tx "__main__")) ∧ g.get (tx "__package__") = some .none ∧
  g.get (tx "__spec__") = some (if c then .none else .spec (tx "__main__") prog) ∧
  (c = true → (∀ k, k ∉ [tx "__file__", tx "__name__", tx "__package__", tx "__spec__"] → g.get k = new.get k) ∧ g.keys = [tx "__spec__", tx "__file__", tx "__name__", tx "__package__"].foldl addTo new.keys) ∧
  (c = false → g.keys = [tx "__spec__", tx "__file__", tx "__name__", tx "__package__"])
/-- For cProfile the globals are the very dict of the module in `sys.modules`, so that the two never differ, whatever the program sets; profile.py makes a dict of its own. -/
def Globals (c : Bool) (prog : Txt) (new : Dict Txt GV) (g : Scope) : Prop := (g.which = .module ↔ c = true) ∧ Named c prog new g.names
/-- `d` is the directory of `p`: `p` is `d`, slashes and a name without one; without a slash `d` is empty; `d` ends with a slash only if it has nothing else. -/
def IsDir (d p : Txt) : Prop := ∃ n name, p = d ++ List.replicate n 47 ++ name ∧ 47 ∉ name ∧ ((n = 0 ∧ d = List.replicate d.length 47) ∨ (0 < n ∧ d ≠ [] ∧ d.getLast? ≠ some 47))
/-- The program is read and compiled with the file open; the file is closed in any case, and an exception of closing wins. -/
inductive Compiled (c : Bool) (prog : Txt) (w : ω) : R Nat → ω → Prop
  | noFile (e v) : W.opens prog w = (.error e, v) → Compiled c prog w (.error e) v
  | noRead (f v e u x) : W.opens prog w = (.ok f, v) → W.read f v = (.error e, u) → W.close f u = (none, x) → Compiled c prog w (.error e) x
  | made (f v src u r x y) : W.opens prog w = (.ok f, v) → W.read f v = (.ok src, u) → W.compile src prog c u = (r, x) → W.close f x = (none, y) → Compiled c prog w r y
  | noClose (f v e' u e x) : W.opens prog w = (.ok f, v) → W.read f v = (.error e', u) → W.close f u = (some e, x) → Compiled c prog w (.error e) x
  | noCloseMade (f v src u r x e y) : W.opens prog w = (.ok f, v) → W.read f v = (.ok src, u) → W.compile src prog c u = (r, x) → W.close f x = (some e, y) → Compiled c prog w (.error e) y
/-- What is run, and `sys` then -/
inductive Prepared (c : Bool) (a : Txt) (s : Sys) (w : ω) : Bool → R (Prog × Scope) → Sys → ω → Prop
  | module (g) : g = ⟨.own, [(tx "run_module", .runModule), (tx "modname", .text a)]⟩ → Prepared c a s w true (.ok (.text (tx "run_module(modname, run_name='__main__')"), g)) s w
  | failed (d e v) : IsDir d a → Compiled W c a w (.error e) v → Prepared c a s w false (.error e) { s with path := d :: s.path } v
  | script (d code v g) : IsDir d a → Compiled W c a w (.ok code) v → Globals c a (W.fromSpec (tx "__main__") a) g →
      Prepared c a s w false (.ok (.code code, g)) { s with path := d :: s.path, newMain := s.newMain || c } v
/-- The absolute name of the output file, if one is given; it is taken before anything runs. -/
inductive OutFile (w : ω) : Option Txt → R (Option Txt) → ω → Prop
  | no : OutFile w none (.ok none) w
  | yes (f a v) : W.abspath f w = (.ok a, v) → OutFile w (some f) (.ok (some a)) v
  | fails (f e v) : W.abspath f w = (.error e, v) → OutFile w (some f) (.error e) v
/-- After the parsing: `sys.argv` is what the parser left. -/
inductive Rest (c : Bool) (p : Parser) (o : Opts) (s : Sys) (w : ω) : R Parser → Sys → ω → Prop
  | noOut (e v) : OutFile W w o.outfile (.error e) v → Rest c p o s w (.error e) s v
  | nothing (f v x u) : OutFile W w o.outfile (.ok f) v → s.argv = [] → W.usage p v = (x, u) → Rest c p o s w (match x with | some e => .error e | none => .ok p) s u
  | notReady (f v a l e s' u) : OutFile W w o.outfile (.ok f) v → s.argv = a :: l → Prepared W c a s v o.module (.error e) s' u → Rest c p o s w (.error e) s' u
  | ran (f v a l code g s₁ u s' x) : OutFile W w o.outfile (.ok f) v → s.argv = a :: l → Prepared W c a s v o.module (.ok (code, g)) s₁ u → W.runctx code g f o.sort s₁ u = (.ok (), (s', x)) → Rest c p o s w (.ok p) s' x
  | pipe (f v a l code g s₁ u e n s' x) : OutFile W w o.outfile (.ok f) v → s.argv = a :: l → Prepared W c a s v o.module (.ok (code, g)) s₁ u → W.runctx code g f o.sort s₁ u = (.error e, (s', x)) → W.broken e = some n →
      Rest c p o s w (.error (exited n)) { s' with stdout := false } x
  | raised (f v a l code g s₁ u e s' x) : OutFile W w o.outfile (.ok f) v → s.argv = a :: l → Prepared W c a s v o.module (.ok (code, g)) s₁ u → W.runctx code g f o.sort s₁ u = (.error e, (s', x)) → W.broken e = none → Rest c p o s w (.error e) s' x
/-- `main`: without arguments the usage and SystemExit(2); else the parser takes them. -/
inductive MainWay (c : Bool) (s : Sys) (w : ω) : R Parser → Sys → ω → Prop
  | noArgs (x v) : s.argv.length ≤ 1 → W.usage (if c then parserC else parserP) w = (x, v) → MainWay c s w (.error (x.getD (exited (some 2)))) s v
  | noParse (a l e v) : s.argv = a :: l → l ≠ [] → W.parse (if c then parserC else parserP) l w = (.error e, v) → MainWay c s w (.error e) s v
  | parsed (a l o args v r s' u) : s.argv = a :: l → l ≠ [] → W.parse (if c then parserC else parserP) l w = (.ok (o, args), v) → Rest W c (if c then parserC else parserP) o { s with argv := args } v r s' u → MainWay c s w r s' u
def MainLaw (c : Bool) (f : ∀ {ω : Type}, World ω → Sys → ω → R Parser × (Sys × ω)) : Prop := ∀ (ω : Type) (W : World ω) s w, MainWay W c s w (f W s w).1 (f W s w).2.1 (f W s w).2.2
end PyLean.CoreLibs.ProfMod.M
