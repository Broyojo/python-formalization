import PyLean.CoreLibs.LineMod.Model

/-! A scripted world: a call writes a line to the log and takes its outcome from a tape of its kind; it may change the cache first. -/

namespace PyLean.CoreLibs.LineMod.Tape

open PyLean PyLean.CoreLibs.LineMod
open PyLean.CoreLibs.GettextMod (Str cs ofStr)
open PyLean.CoreLibs.GettextMod.Mo (put)
open PyLean.CoreLibs.Functools.Eff (EM raise)

/-- None, a str, a scripted object, or a code object: file name, qualified name, first line, constants. -/
inductive Val where
  | none | str (s : Str) | obj (k : Nat) | code (file qual : Str) (line : Int) (consts : List Val)
abbrev Items (A : Type) := List (Nat × Except Nat A)
structure TS where
  log : List String := []
  stat : Items (Int × Nat) := []
  text : Items (Option Str) := []
  lines : Items (List Str) := []
  obj : Items Val := []
  flag : Items Bool := []
  dirs : List Val := []
  finders : Bool := true
abbrev M := Mod TS Val Nat

def exc : Nat → PyExc
  | 0 => .named "OSError" "S" | 1 => .named "ImportError" "S" | 2 => .valueError "S"
  | 3 => .named "UnicodeDecodeError" "'a' codec can't decode byte 0x78 in position 0: S" | 4 => .named "SyntaxError" "S" | 5 => .named "MemoryError" "S"
  | 6 => .typeError "S" | 7 => .named "AttributeError" "S" | 8 => .named "KeyboardInterrupt" "S" | _ => .named "LookupError" "S"
def Val.show : Val → String
  | .none => "None" | .str s => ofStr s | .obj k => "S" ++ toString k | .code _ q _ _ => "code " ++ ofStr q
/-- 1: `cache.clear()`; 2: `cache['/act'] = (1, 1, ['act\n'], '/act')`; 3: `cache.pop('/a', None)`. -/
def act (k : Nat) (s : M) : M := match k with
  | 1 => { s with cache := [] }
  | 2 => { s with cache := put (cs "/act") (.full 1 (some 1) [cs "act\n"] (.str (cs "/act"))) s.cache }
  | 3 => { s with cache := erase (cs "/a") s.cache }
  | _ => s
def say (line : String) (s : M) : M := { s with ext := { s.ext with log := line :: s.ext.log } }
def pop {A : Type} (line : String) (g : TS → Items A) (p : Items A → TS → TS) (dflt : A) : EM M A := fun s =>
  let s := say line s
  match g s.ext with
  | [] => (.ok dflt, s)
  | (k, r) :: t => (match r with | .ok a => .ok a | .error k => .error (exc k), act k { s with ext := p t s.ext })
def flag (line : String) : EM M Bool := pop line (·.flag) (fun t s => { s with flag := t }) true
def text (line : String) : EM M (Option Str) := pop line (·.text) (fun t s => { s with text := t }) none
def obj (line : String) (dflt : Val) : EM M Val := pop line (·.obj) (fun t s => { s with obj := t }) dflt
/-- A function, or None. -/
def func : Val → Val | .none => .none | .obj k => .obj k | _ => .obj 9
/-- `posixpath.dirname`. -/
def dirname (p : Str) : Str :=
  let head := (p.reverse.dropWhile (· ≠ 47)).reverse
  if head.all (· = 47) then head else (head.reverse.dropWhile (· = 47)).reverse
def sameStr : Val → Val → Bool | .str a, .str b => a = b | _, _ => false
/-- `s.splitlines()` for ASCII. -/
def splitlines : Str → Str → List Str
  | acc, [] => if acc = [] then [] else [acc]
  | acc, 13 :: 10 :: s => acc :: splitlines [] s
  | acc, c :: s => if (10 ≤ c ∧ c ≤ 13) ∨ (28 ≤ c ∧ c ≤ 30) then acc :: splitlines [] s else splitlines (acc ++ [c]) s

def world : Ops TS Val Nat Unit Val where
  none := .none
  isNone | .none => true | _ => false
  none_is := rfl
  str := .str
  isA e c := e.className = c ∨ (e.className = "UnicodeDecodeError" ∧ c = "ValueError")
  splitlines := splitlines []
  stat v := pop s!"stat {v.show}" (·.stat) (fun t s => { s with stat := t }) (1, 1)
  same a b := a = b
  source a b := text s!"{a.show}({b.show})"
  importers := fun s => (.ok s.ext.finders, s)
  getData v := do pure (func (← obj s!"finder {v.show}" .none))
  data a b := obj s!"{a.show}({b.show})" .none
  decode v := do pure ((← text s!"decode {v.show}").getD [])
  dirname | .str s => pure (.str (dirname s)) | _ => raise (.typeError "S")
  isRoot a b := pure (sameStr a b)
  isabs f := pure (f.head? = some 47)
  sysPath := fun s => (.ok s.ext.dirs, s)
  join d f := obj s!"join {d.show} {ofStr f}" (.str (cs "dir/" ++ f))
  open_ v := do let _ ← flag s!"open {v.show}"; pure ()
  readlines _ := pop "readlines" (·.lines) (fun t s => { s with lines := t }) []
  close _ := do let _ ← flag "close"; pure ()
  attr
    | .obj k, n => fun s => match obj s!"S{k}.{n}" .none s with
      | (.error e, s) => if e.className = "AttributeError" then (.ok .none, s) else (.error e, s)
      | (.ok v, s) => (.ok (if n = "get_source" then func v else v), s)
    | _, _ => pure .none
  truth | .none => pure false | .str s => pure (s ≠ []) | .obj k => flag s!"bool S{k}" | .code .. => pure true
  isMain | .str s => pure (s = cs "__main__") | .obj _ => flag "eq" | _ => pure false
  differ | .str a, .str b => pure (a ≠ b) | _, _ => flag "ne"
  warn m := do let _ ← flag s!"warn {m}"; pure ()
  filename | .code f _ _ _ => f | _ => []
  qualname | .code _ q _ _ => q | _ => []
  firstline | .code _ _ l _ => l | _ => 0
  consts | .code _ _ _ l => l | _ => []
  code | .code f q l c => some (.code f q l c) | _ => none

structure Shown where
  parts : List String
  time : Option Nat
  lines : List Str
  deriving DecidableEq
def shown : Entry Val Nat → Shown
  | .lazy a b => ⟨[a.show, b.show], none, []⟩
  | .full a b l c => ⟨[toString a, c.show], b, l⟩
/-- The outcome, the log and the caches. -/
structure View (A : Type) where
  out : A ⊕ String
  log : List String
  cache : List (Str × Shown)
  inter : List (Key × Shown)
  deriving DecidableEq
def view {A B : Type} (sh : A → B) (r : Py A × M) : View B :=
  ⟨match r.1 with | .ok a => .inl (sh a) | .error e => .inr (e.className ++ e.message), r.2.ext.log, r.2.cache.map fun (k, e) => (k, shown e),
    r.2.inter.map fun (k, e) => (k, shown e)⟩
end PyLean.CoreLibs.LineMod.Tape
