import PyLean.CoreLibs.Gkw.Fast
import PyLean.CoreLibs.Gta.Real
import PyLean.TypeObj.ExcCore

/-! The world of the difftest difftest/corelibs_gkw.py: that of Gta with dicts that are looked up, names of keywords, and the search for a name that is meant -/

namespace PyLean.CoreLibs.Gkw.Real

open PyLean.CoreLibs.Gta PyLean.CoreLibs.Gta.Real

structure Kcfg extends Cfg where
  /-- the strs of the table that are the shared ones of their texts; what `__str__()` of an object of a subclass of str does -/
  interned : List Nat := []
  strs : List (Nat × Act) := []
  main : Bool := true
  thread : Bool := true
section
variable (G : Kcfg)
def isStr (o : O) (s : R) : Bool := match valOf o s with | .str .. => true | _ => false
def lookup (d : O) (t : List Nat) (s : R) : Option O := match valOf d s with
  | .dict _ l => (l.find? fun p => isStr p.1 s && textOf (valOf p.1 s) == t).map (·.2)
  | _ => none
def codes (t : T) : List Nat := t.map Char.toNat
def chars (l : List Nat) : T := l.map Char.ofNat
def items (o : O) (s : R) : List O := match valOf o s with | .tup _ l => l | .list l => l | _ => []
def suggest (l k : O) (s : R) : Except (Exc O) (Option O) × R :=
  let name := String.ofList (chars (textOf (valOf k s)))
  let dir := (items l s).map fun o => (o, String.ofList (chars (textOf (valOf o s))))
  (.ok ((TypeObj.calcSuggestion (dir.map (·.2)) name).bind fun m => (dir.find? (·.2 = m)).map (·.1)), s)
def str (o : O) (s : R) : Except (Exc O) T × R := match G.strs.find? (·.1 = o) with
  | none => (.ok (chars (textOf (valOf o s))), s)
  | some (_, a) => Gta.Real.bind (call "str" o a s) fun r s => if isStr r s then (.ok (chars (textOf (valOf r s))), s) else err "TypeError" (full G.toCfg o s ++ cs ".__str__() must return a str, not " ++ full G.toCfg r s) s
def world : Gkw.World O Out := {
  toWorld := Gta.Real.world G.toCfg
  getName := fun d t s => (.ok (lookup d (codes t) s), s)
  getItem := fun d k s => (.ok (lookup d (textOf (valOf k s)) s), s)
  eqName := fun o t s => isStr o s && textOf (valOf o s) == codes t
  eqStr := fun o p s => isStr o s && isStr p s && textOf (valOf o s) == textOf (valOf p s)
  contains := fun t k s => (.ok ((items t s).any fun o => textOf (valOf o s) == textOf (valOf k s)), s)
  toList := fun t s => let (o, s) := alloc (.list (items t s)) s; (.ok o, s)
  suggest := suggest
  str := str G
  text := fun o s => chars (textOf (valOf o s))
  roomTuple := fun _ s => (.ok (), s)
  newStr := fun t s => let (o, s) := alloc (.str none (codes t)) s; (.ok o, s)
  intern := fun o s => ((G.interned.find? fun p => textOf (valOf p s) == textOf (valOf o s)).getD o, s)
  mkTuple := fun l s => alloc (.tup none l) s
  isMain := fun _ => G.main
  newThread := fun _ => G.thread
  swap := fun b s => say (if b then "to main" else "back") s }
end
end PyLean.CoreLibs.Gkw.Real
