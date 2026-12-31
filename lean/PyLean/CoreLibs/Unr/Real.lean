import PyLean.CoreLibs.Unr.Deep
import PyLean.CoreLibs.Exs.Real

/-! The world of the difftest: that of Exs/Real.lean with a sys.stderr that keeps what is written, sys.unraisablehook, an audit hook and traceback._print_exception_bltin that do what the case says -/

namespace PyLean.CoreLibs.Unr.Real

open PyLean.CoreLibs.Blt PyLean.CoreLibs.Hamt PyLean.CoreLibs.Exs PyLean.CoreLibs.Exs.Real PyLean.CoreLibs.Unr
open PyLean.CoreLibs.Osv (codes u8)

/-- 21 is AttributeError; the classes of the case begin with 22. -/
def more : Array Cls := #[{ name := "AttributeError", base := 8 }]
/-- What sys and traceback hold. `o 90` is the file that keeps its text, `o 91` a hook of Python code, `o 92` the default hook. -/
structure Cfg where
  stderr : Option V := some (.o 90)
  /-- texts whose write() raises; flush() raises -/
  fails : List (List Nat) := []
  flush : Bool := false
  hook : Option V := some (.o 92)
  hookAct : Act := .val .none
  audit : Option Act := none
  /-- missing; not callable; a call -/
  print : Option (Option Act) := some (some (.val .none))
  /-- the `__module__` of a class that is computed, and its `__str__` -/
  mods : List (Nat × Act) := []
  strs : List (Nat × Act) := []
section
variable (C : Array Cls) (R : Array Act) (G : Cfg)
/-- A line of the log with objects -/
def note (t : String) (l : List V) : M Unit := fun s => (.ok (), { s with out := { s.out with seqs := s.out.seqs.push l, log := s.out.log.push s!"{t}@{s.out.seqs.size}" } })
def strOf : Nat → Nat → Option Act
  | 0, _ => .none
  | k + 1, n => if n < 22 then .none else ((G.strs.find? (·.1 = n)).map (·.2)).or (strOf k (cls C n).base)
def strU (v : V) : M (List Nat) := match v with
  | .e n => fun s => match strOf C G 40 (exOf n s).cls with
    | .some a => (thn (thn (say "str") fun _ => act a "str") fun r => ret (match r with | .s l => l | _ => [])) s
    | .none => match (exOf n s).args with
      | [] => ret [] s
      | [x] => if sub C (exOf n s).cls 2 = true then reprV C R 60 x s else strV C R x s
      | l => thn (reprL C R 60 l) (fun l => ret (codes "(" ++ join l ++ codes ")")) s
  | v => strV C R v
def reprU (v : V) : M (List Nat) := match v with | .o 91 => ret (codes "HOOK") | .o 92 => ret (codes "<built-in function unraisablehook>") | v => reprV C R 60 v
def text (l : List Nat) : M Unit := if l ∈ G.fails then thn (act (.exc 5) "write") fun _ => ret () else say s!"w{l}"
def attr (f : V) (n : String) : M Unit := fun s => if f = .o 90 then (.ok (), s) else raiseX 21 [.s (codes s!"'{nameOf C (typeOf C f s)}' object has no attribute '{n}'")] .none s
def marker : V := .by_ [1]
def fieldsOf (a : V) (s : T) : V × V × V × V × V := match itemsOf a s with | [_, t, v, b, m, o] => (t, v, b, m, o) | _ => (.none, .none, .none, .none, .none)
def world0 : World V Out where
  toWorld := Exs.Real.world C R
  initArgs n d l k := say s!"{n}|{d}|{l.map fun x => x.1 ++ "=" ++ x.2}|{k}"
  newArgs := fun (t, v, b, m, o) s => let (a, s) := Exs.Real.newTuple [marker, t, v, b, m, o] s; (.ok a, s)
  isArgs a s := (itemsOf a s).head? = some marker
  fields := fieldsOf
  write f x raw := thn (attr C f "write") fun _ => thn (if raw = true then strU C R G x else reprU C R x) (text G)
  writeStr f t := thn (attr C f "write") fun _ => text G (codes t)
  flush f := thn (attr C f "flush") fun _ => thn (say "flush") fun _ => if G.flush = true then thn (act (.exc 0) "flush") fun _ => ret () else ret ()
  tbPrint b f := match b with | .tb _ => thn (attr C f "write") fun _ => text G (codes "Traceback (most recent call last):\n") | _ => raiseX 1 [] .none
  printFn := match G.print with | .none => raiseX 21 [] .none | .some .none => ret (.i 5) | .some (.some _) => ret (.o 93)
  callable v _ := decide (v = .o 93)
  call2 _ v _ := thn (note "print" [v]) fun _ => match G.print with | .some (.some a) => act a "print" | _ => ret .none
  isTb v _ := match v with | .tb _ => true | _ => false
  isType v _ := match v with | .c _ => true | _ => false
  moduleOf v := match v with
    | .c n => match G.mods.find? (·.1 = n) with
      | .some (_, a) => thn (say "mod") fun _ => act a "mod"
      | .none => ret (.s (codes (if n < 22 ∧ n ≠ 12 ∧ n ≠ 20 then "builtins" else "m")))
    | _ => raiseX 21 [] .none
  qualname v := ret (.s (codes (nameOf C v)))
  isStr v _ := match v with | .s _ => true | _ => false
  eqStr v t _ := decide (v = .s (codes t))
  stderr := ret G.stderr
  hook := ret G.hook
  audit _ _ := match G.audit with | .none => ret () | .some a => thn (thn (say "audit") fun _ => act a "audit") fun _ => ret ()
  frameTb _ := some (ret (.tb 99))
/-- A call of the default hook from outside -/
def default (a : V) : M V := fun s => match ((default_ (world0 C R G) a).run 300 s) with
  | some (.ok (some r), s) => (.ok r, s)
  | some (.ok .none, s) => match s.cur with
    | some e => (.error e, { s with cur := .none })
    | .none => raiseX 1 [.s (codes "<built-in function unraisablehook> returned NULL without setting an exception")] .none s
  | _ => raiseX 1 [.s (codes "CRASH")] .none s
def callHook (h a : V) : M V := match h with
  | .o 91 => fun s => let (t, v, b, m, o) := fieldsOf a s; thn (note "hook" [t, v, b, m, o]) (fun _ => act G.hookAct "hook") s
  | .o 92 => default C R G a
  | h => fun s => raiseX 0 [.s (codes s!"'{nameOf C (typeOf C h s)}' object is not callable")] .none s
def world : World V Out := { world0 C R G with toWorld := { Exs.Real.world C R with callOne := callHook C R G } }
end
end PyLean.CoreLibs.Unr.Real
