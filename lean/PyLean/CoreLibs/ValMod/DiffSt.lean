import PyLean.CoreLibs.CalStat.DiffStat
import PyLean.CoreLibs.ValMod.KdVal
import PyLean.CoreLibs.ValMod.NtVal
import PyLean.CoreLibs.ValMod.Request

/-! `valmod.*` cases of statistics and namedtuple, see difftest/corelibs_values_num.py. A Fraction is the tuple `("q", numerator, denominator)`, a float `("f", numerator, denominator)`, `("f", "nan")`, `("f", "inf")`, `("f", "-inf")` or `("f", "-0.0")`. -/

namespace PyLean.CoreLibs.ValMod.St
open PyLean PyLean.CoreLibs.CalStat
open PyLean.TextLibs.Sh (T)

def strIn (t : T) : String := String.ofList (t.map Char.ofNat)
def strOut (s : String) : V := .str (s.toList.map Char.toNat)
def numIn : V → Val
  | .int i => .int i
  | .str t => .str (strIn t)
  | .tup [.str k, .int n, .int d] => if strIn k = "q" then .frac (mkRat n d.toNat) else if n = 0 then .flt (.zero false) else .flt (.fin (mkRat n d.toNat))
  | .tup [_, .str t] => match strIn t with | "inf" => .flt (.inf false) | "-inf" => .flt (.inf true) | "-0.0" => .flt (.zero true) | _ => .flt .nan
  | _ => .none
def fltOut : Flt → V
  | .nan => .tup [strOut "f", strOut "nan"]
  | .inf b => .tup [strOut "f", strOut (if b then "-inf" else "inf")]
  | .zero true => .tup [strOut "f", strOut "-0.0"]
  | .zero false => .tup [strOut "f", .int 0, .int 1]
  | .fin q => .tup [strOut "f", .int q.num, .int q.den]
def numOut : Val → V
  | .int i => .int i
  | .flt x => fltOut x
  | .frac q => .tup [strOut "q", .int q.num, .int q.den]
  | _ => .none
def listIn (l : List V) : List PyN := l.map fun v => (numIn v).toN
def tblIn (l : List V) : List (Flt × Flt) := l.filterMap fun v => match v with
  | .tup [a, b] => (match numIn a, numIn b with | .flt x, .flt y => some (x, y) | _, _ => none)
  | _ => none
def strsIn (l : List V) : List String := l.filterMap fun v => match v with | .str t => some (strIn t) | _ => none
def intsIn (l : List V) : List Int := l.filterMap fun v => match v with | .int t => some t | _ => none
def uniIn (l : List V) : Coll.UniId :=
  let t := l.filterMap fun v => match v with | .tup [.str a, .bool b, .str c] => some (strIn a, b, strIn c) | _ => none
  ⟨fun s => ((t.find? (·.1 == s)).map (·.2.1)).getD true, fun s => ((t.find? (·.1 == s)).map (·.2.2)).getD s⟩
def out {α : Type} (f : α → V) (r : Py α) : Option (Except V V) := some (match r with | .ok v => .ok (f v) | .error e => .error (excOf e))
def stRun (fn : String) (a : List V) : Option (Except V V) := match fn, a with
  | "median_grouped", [.lst d, w] => out fltOut (medianGrouped (listIn d) (numIn w))
  | "_rank", [.lst d, .bool rev, s] => out (fun r => .lst (r.map numOut)) (rankOf (d.map numIn) rev "average" (numIn s))
  | "kde", [.lst d, .lst d', h, .str k, .bool c, x, .lst t] => out numOut (kdeAt (diffLibm (tblIn t)) (listIn d) (listIn d') (numIn h) (strIn k) c (numIn x))
  | "namedtuple", [.str tn, .lst n, .bool r, d, .lst u] =>
    out (fun T : Coll.NT Int => .tup [strOut T.typename, .lst (T.fields.map strOut), .lst (T.args.map strOut), .lst (T.defaults.map .int), .lst (T.fieldDefaults.map fun p => .tup [strOut p.1, .int p.2]), strOut T.doc])
      (Coll.namedtuple (uniIn u) (strIn tn) (.list (strsIn n)) r (match d with | .lst l => some (intsIn l) | _ => none))
  | _, _ => none
end PyLean.CoreLibs.ValMod.St
