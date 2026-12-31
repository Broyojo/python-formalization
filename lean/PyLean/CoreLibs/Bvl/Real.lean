import PyLean.CoreLibs.Bvl.Model
import PyLean.CoreLibs.Smb.Model

/-! The world of the difftest difftest/corelibs_bvl.py: the objects of the case are the first ones of a table, and each new object is put behind them. -/

namespace PyLean.CoreLibs.Bvl.Real

open PyLean.Binary64 (F64)
open PyLean.CoreLibs.Gta

inductive Val | none | orig (k : Nat) | int (n : Int) | bool (b : Bool) | float (x : F64) | cplx (x y : F64) | bytes (b : B) | str (t : List Nat) | tup (l : List Nat) | list (l : List Nat) | dict (l : List (Nat × Nat))
  deriving DecidableEq
structure Out where
  tab : List Val := [.none]
  log : List String := []
  refs : List Nat := []
  deriving DecidableEq
abbrev O := Nat
abbrev R := St O Out
def valOf (o : O) (s : R) : Val := s.out.tab.getD o .none
def new (v : Val) (s : R) : Except (Exc O) O × R := (.ok s.out.tab.length, { s with out := { s.out with tab := s.out.tab ++ [v] } })
def set (o : O) (v : Val) (s : R) : R := { s with out := { s.out with tab := s.out.tab.set o v } }
def err {α : Type} (cls : String) (t : String) (s : R) : Except (Exc O) α × R := (.error (.new cls (cs t)), s)
/-- What an object looks like -/
def shown : Nat → O → R → String
  | 0, _, _ => "?"
  | k + 1, o, s =>
    let all (l : List Nat) : String := " ".intercalate (l.map fun o => shown k o s)
    match valOf o s with
    | .none => "None" | .orig k => s!"v{k}" | .int n => s!"int {n}" | .bool b => s!"bool {b}" | .float x => s!"float {x.bits}" | .cplx x y => s!"complex {x.bits} {y.bits}" | .bytes b => s!"bytes {b}" | .str t => s!"str {t}"
    | .tup l => s!"({all l})" | .list l => s!"[{all l}]" | .dict l => "{" ++ " ".intercalate (l.map fun p => shown k p.1 s ++ "=" ++ shown k p.2 s) ++ "}"
/-- The class of the first object in o that has no hash -/
def noHash : Nat → O → R → Option String
  | 0, _, _ => .none
  | k + 1, o, s => match valOf o s with | .list _ => some "list" | .dict _ => some "dict" | .tup l => l.findSome? fun o => noHash k o s | _ => .none
/-- 1 for True, 1.0 and 1+0j: a key is the same as another one that is equal to it. The doubles of the test are 0, 1, -1, NaN, which is equal to nothing, and some that are no int of the test. -/
def fltKey (o : O) (x : F64) : String :=
  let b := x.bits
  if b % 9223372036854775808 = 0 then "int 0" else if b = 4607182418800017408 then "int 1" else if b = 13830554455654793216 then "int -1" else if b % 9223372036854775808 > 9218868437227405312 then s!"nan {o}" else s!"float {b}"
def key : Nat → O → R → String
  | 0, _, _ => "?"
  | k + 1, o, s => match valOf o s with
    | .bool b => if b then "int 1" else "int 0"
    | .float x => fltKey o x
    | .cplx x y => if fltKey o y = "int 0" then fltKey o x else s!"complex {fltKey o x} {fltKey o y}"
    | .tup l => s!"({" ".intercalate (l.map fun o => key k o s)})"
    | _ => shown 1 o s
def setItem (d k v : O) (s : R) : Except (Exc O) Unit × R := match noHash 60 k s with
  | some t => err "TypeError" s!"cannot use '{match valOf k s with | .tup _ => "tuple" | _ => t}' as a dict key (unhashable type: '{t}')" s
  | .none => match valOf d s with
    | .dict l =>
      let q := key 60 k s
      (.ok (), set d (.dict (if l.any fun p => key 60 p.1 s = q then l.map fun p => if key 60 p.1 s = q then (p.1, v) else p else l ++ [(k, v)])) s)
    | _ => (.ok (), s)
/-- PyUnicode_FromStringAndSize(); the UnicodeDecodeError is made by a call, which sees that an exception is set. -/
def str (b : B) (s : R) : Except (Exc O) O × R := match Smb.strict b with
  | some t => new (.str (t.map Char.toNat)) s
  | .none => if s.cur.isSome = true then err "SystemError" "<class 'UnicodeDecodeError'> returned a result with an exception set" s else (.error (.undecodable b), s)
def world : Bvl.World O Out where
  none := 0
  bool b := if b then 1 else 2
  long n := new (.int n)
  float x := new (.float x)
  complex x y := new (.cplx x y)
  bytes b := new (.bytes b)
  str := str
  wide w := new (.str w)
  ordinal n s := if 0 ≤ n ∧ n < 0x110000 then new (.str [n.toNat]) s else err "ValueError" "chr() arg not in range(0x110000)" s
  newTuple n := new (.tup (List.replicate n 0))
  newList n := new (.list (List.replicate n 0))
  newDict := new (.dict [])
  put o i w s := match valOf o s with | .tup l => set o (.tup (l.set i w)) s | .list l => set o (.list (l.set i w)) s | _ => s
  setItem := setItem
  incref o s := { s with out := { s.out with refs := o :: s.out.refs } }
  convert f a s :=
    let s := { s with out := { s.out with log := s!"conv {f} {a} {s.cur.isSome}" :: s.out.log } }
    match f with
    | 0 => match new (.int a) s with | (.ok o, s) => (some o, s) | (.error _, s) => (.none, s)
    | 1 => (.none, { s with cur := some (.new "ValueError" (cs "conv")) })
    | _ => (.none, s)
  alloc _ _ := true
end PyLean.CoreLibs.Bvl.Real
