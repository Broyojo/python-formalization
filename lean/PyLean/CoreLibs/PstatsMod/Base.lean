import PyLean.Core
import PyLean.Binary64.Model

/-!
Lib/pstats.py, CPython 3.15.2: the data, and the functions that compute on them.

A text is a list of code points. A time is an int or a float (`Num`, with exact binary64 values); a count is an int. A function is the triple (file, line, name). A dict is the list of its items in order, each key once.
-/

namespace PyLean.CoreLibs.PstatsMod
open PyLean.Binary64

abbrev Txt := List Nat
def tx (s : String) : Txt := s.toList.map Char.toNat

/-- An exception: the class and its arguments as texts, or one that came from outside. -/
inductive Exc where
  | typeError (t : Txt) | keyError (k : Txt ⊕ Int) | keyObj (id : Nat) | keyFunc (file : Txt) (line : Int) (name : Txt) | indexError (t : Txt) | ext (id : Nat)
  /-- another class with one text; an AssertionError of Lib/profile.py: its text, the function, the frames -/
  | raised (cls t : Txt) | assertion (t : Txt) (file : Txt) (line : Int) (name : Txt) (frames : List Nat)
  deriving DecidableEq, Repr
abbrev R (α : Type) := Except Exc α

/-! ### Numbers -/

inductive Num where
  | i (n : Int) | f (x : F64)
  deriving DecidableEq, Repr
namespace Num
def toF : Num → F64 | i n => F64.ofInt n | f x => x
/-- `a + b` -/
def add : Num → Num → Num
  | i a, i b => i (a + b)
  | a, b => f (F64.add a.toF b.toF)
/-- `a / n` for an int `n` that is not 0; two ints give the float nearest to the quotient, and `0 / n` is `-0.0` for a negative `n` (Objects/longobject.c:4709, :4854) -/
def div (a : Num) (n : Int) : F64 := match a with
  | i m => if m = 0 then F64.zero (decide (n < 0)) else F64.ofRat ((m : Rat) / (n : Rat))
  | f x => F64.div x (F64.ofInt n)
/-- `a - b` -/
def sub : Num → Num → Num
  | i a, i b => i (a - b)
  | a, b => f (F64.sub a.toF b.toF)
def isFloat : Num → Bool | i _ => false | f _ => true
def isNaN : Num → Bool | i _ => false | f x => x.isNaN
/-- The value: a rational, or below or above all of them -/
def val : Num → Int × Rat
  | i n => (0, n)
  | f x => if x.isInf then (if x.sign then (-1, 0) else (1, 0)) else (0, x.toRat)
/-- `a < b` -/
def lt (a b : Num) : Bool := !a.isNaN && !b.isNaN && (decide (a.val.1 < b.val.1) || (decide (a.val.1 = b.val.1) && decide (a.val.2 < b.val.2)))
end Num

/-- Decimal digits -/
def digits (n : Nat) : Txt := (Nat.toDigits 10 n).map Char.toNat
def dec (n : Int) : Txt := if n < 0 then 45 :: digits n.natAbs else digits n.natAbs
/-- `sys.get_int_max_str_digits()` is 4300: an int from here on, or from the negative of it on, has no decimal text. -/
def limit : Nat := 10 ^ 4300
attribute [irreducible] limit
def Long (n : Int) : Prop := limit ≤ n.natAbs
instance (n : Int) : Decidable (Long n) := inferInstanceAs (Decidable (limit ≤ n.natAbs))
def tooLong : Exc := .raised (tx "ValueError") (tx "Exceeds the limit (4300 digits) for integer string conversion; use sys.set_int_max_str_digits() to increase the limit")
/-- `str(n)`, `'%d' % n`, `'%r' % n`, Objects/longobject.c (long_to_decimal_string_internal) -/
def decR (n : Int) : R Txt := if Long n then .error tooLong else .ok (dec n)
def noFloat : Exc := .raised (tx "OverflowError") (tx "int too large to convert to float")
/-- `a / n` for `n` that is not 0: next to a float the int is converted first, and refused if the nearest float would be infinite. -/
def divR (a : Num) (n : Int) : R F64 := match a with
  | .i m => .ok (Num.div (.i m) n)
  | .f x => if (F64.ofInt n).isInf then .error noFloat else .ok (Num.div (.f x) n)
/-- The integer nearest to `q`, the even one if two are. -/
def halfEven (q : Rat) : Nat :=
  let n := q.floor.toNat
  let r := q - n
  if r < 1 / 2 then n else if 1 / 2 < r then n + 1 else if n % 2 = 0 then n else n + 1
/-- `'%.3f' % x` -/
def fix3 (a : Num) : Txt :=
  let x := a.toF
  if x.isNaN then tx "nan" else
  let s : Txt := if x.sign then [45] else []
  if x.isInf then s ++ tx "inf" else
  let m := halfEven (x.abs.toRat * 1000)
  s ++ digits (m / 1000) ++ [46, 48 + m / 100 % 10, 48 + m / 10 % 10, 48 + m % 10]
def rjust (w : Nat) (t : Txt) : Txt := List.replicate (w - t.length) 32 ++ t
def ljust (w : Nat) (t : Txt) : Txt := t ++ List.replicate (w - t.length) 32
/-- `f8`, :640-641 -/
def f8 (x : Num) : Txt := rjust 8 (fix3 x)

/-! ### Dicts -/

abbrev Dict (K V : Type) := List (K × V)
def Dict.keys {K V : Type} (d : Dict K V) : List K := d.map (·.1)
section
variable {K V : Type} [DecidableEq K]
def Dict.get (d : Dict K V) (k : K) : Option V := match d with
  | [] => none
  | (a, v) :: d => if a = k then some v else Dict.get d k
/-- `d[k] = v` -/
def Dict.set (d : Dict K V) (k : K) (v : V) : Dict K V := match d with
  | [] => [(k, v)]
  | (a, x) :: d => if a = k then (a, v) :: d else (a, x) :: Dict.set d k v
/-- `s.add(k)`, with the elements in some order -/
def addTo (s : List K) (k : K) : List K := if k ∈ s then s else s ++ [k]
end

/-! ### Functions and their entries -/

structure Func where
  file : Txt
  line : Int
  name : Txt
  deriving DecidableEq, Repr

/-- What a dict of callers has: a count (profile), or `(nc, cc, tt, ct)` (cProfile). -/
inductive Caller where
  | calls (n : Int) | prof (nc cc : Int) (tt ct : Num)
  deriving DecidableEq, Repr
abbrev Callers := Dict Func Caller
/-- `(cc, nc, tt, ct, callers)` -/
structure Entry where
  cc : Int
  nc : Int
  tt : Num
  ct : Num
  callers : Callers
  deriving DecidableEq, Repr
abbrev Stats := Dict Func Entry

/-- The text of `func_std_string` -/
def stdString (f : Func) : Txt :=
  if f.file = tx "~" ∧ f.line = 0 then
    if f.name.head? = some 60 ∧ f.name.getLast? = some 62 then 123 :: ((f.name.drop 1).dropLast ++ [125]) else f.name
  else f.file ++ 58 :: (dec f.line ++ 40 :: (f.name ++ [41]))
/-- `func_std_string`, :588-597 -/
def stdR (f : Func) : R Txt :=
  if f.file = tx "~" ∧ f.line = 0 then
    .ok (if f.name.head? = some 60 ∧ f.name.getLast? = some 62 then 123 :: ((f.name.drop 1).dropLast ++ [125]) else f.name)
  else match decR f.line with
    | .error e => .error e
    | .ok d => .ok (f.file ++ 58 :: (d ++ 40 :: (f.name ++ [41])))
/-- `os.path.basename`, Lib/posixpath.py -/
def basename (p : Txt) : Txt := (p.reverse.takeWhile (· != 47)).reverse
/-- `func_strip_path`, :581-583 -/
def stripPath (f : Func) : Func := ⟨basename f.file, f.line, f.name⟩
/-- `func_get_function_name`, :585-586 -/
def functionName (f : Func) : Txt := f.name

/-- `caller + old` for one function in both dicts, :619-624: `tuple(i + j for i, j in zip(caller, old))`, or `old += caller` -/
def addCaller (caller old : Caller) : R Caller :=
  match caller, old with
  | .prof a b c d, .prof a' b' c' d' => .ok (.prof (a + a') (b + b') (c.add c') (d.add d'))
  | .prof .., .calls _ => .error (.typeError (tx "'int' object is not iterable"))
  | .calls n, .calls m => .ok (.calls (m + n))
  | .calls _, .prof .. => .error (.typeError (tx "can only concatenate tuple (not \"int\") to tuple"))
/-- The second loop of `add_callers` -/
def addCallersLoop : Callers → Callers → R Callers
  | new, [] => .ok new
  | new, (f, c) :: s => match new.get f with
    | some old => match addCaller c old with
      | .ok v => addCallersLoop (new.set f v) s
      | .error e => .error e
    | none => addCallersLoop (new.set f c) s
/-- `add_callers`, :612-627 -/
def addCallers (target source : Callers) : R Callers :=
  addCallersLoop (target.foldl (fun d p => d.set p.1 p.2) []) source
/-- `add_func_stats`, :605-610 -/
def addFuncStats (t s : Entry) : R Entry :=
  match addCallers t.callers s.callers with
  | .ok c => .ok ⟨s.cc + t.cc, s.nc + t.nc, s.tt.add t.tt, s.ct.add t.ct, c⟩
  | .error e => .error e
/-- `count_calls`, :629-634 -/
def countCalls (d : Callers) : R Int :=
  let rec go : Int → Callers → R Int
    | n, [] => .ok n
    | n, (_, .calls m) :: d => go (n + m) d
    | _, (_, .prof ..) :: _ => .error (.typeError (tx "unsupported operand type(s) for +=: 'int' and 'tuple'"))
  go 0 d

/-! ### The object -/

/-- `fcn_list`: None, 0 or a list -/
inductive Order where
  | none | zero | list (l : List Func)
  deriving DecidableEq, Repr
/-- The indices with their directions, and the description -/
abbrev SortDef := List (Nat × Int) × Txt
/-- `type(self)`, and the attributes; `sort_type` is missing at first. -/
structure Obj where
  sampled : Bool := false
  stats : Stats := []
  topLevel : List Func := []
  totalCalls : Int := 0
  primCalls : Int := 0
  totalTt : Num := .i 0
  maxNameLen : Nat := 0
  files : List Txt := []
  fcnList : Order := .none
  allCallees : Option (Dict Func (Dict Func Caller)) := none
  sortArg : Dict Txt SortDef := []
  sortType : Option Txt := none
  deriving DecidableEq, Repr
/-- The list if `fcn_list` is true -/
def Order.on : Order → Option (List Func)
  | .list (a :: l) => some (a :: l)
  | _ => .none

/-- One round of the loop of `get_top_level_stats`, :164-171 -/
def topStep (o : Obj) (p : Func × Entry) : Obj × R Unit :=
  let o := { o with totalCalls := o.totalCalls + p.2.nc, primCalls := o.primCalls + p.2.cc, totalTt := o.totalTt.add p.2.tt
                    topLevel := if (p.2.callers.get ⟨tx "jprofile", 0, tx "profiler"⟩).isSome then addTo o.topLevel p.1 else o.topLevel }
  match stdR p.1 with
  | .error e => (o, .error e)
  | .ok s => ({ o with maxNameLen := if s.length > o.maxNameLen then s.length else o.maxNameLen }, .ok ())
def topLoop : Obj → Stats → Obj × R Unit
  | o, [] => (o, .ok ())
  | o, p :: l => match topStep o p with
    | (o, .error e) => (o, .error e)
    | (o, .ok _) => topLoop o l
/-- `get_top_level_stats`, :163-171 -/
def topLevelStats (o : Obj) : Obj × R Unit := topLoop o o.stats

/-- The loop over the items of the other object, :190-196: `stats` as it is at the end or at the exception -/
def addLoop : Stats → Stats → Stats × R Unit
  | st, [] => (st, .ok ())
  | st, (f, s) :: l => match addFuncStats ((st.get f).getD ⟨0, 0, .i 0, .i 0, []⟩) s with
    | .ok v => addLoop (st.set f v) l
    | .error e => (st, .error e)
/-- One item that is a Stats object of the same type, :180-196 -/
def addOne (o i : Obj) : Obj × R Unit :=
  let r := addLoop o.stats i.stats
  ({ o with files := o.files ++ i.files, totalCalls := o.totalCalls + i.totalCalls, primCalls := o.primCalls + i.primCalls, totalTt := o.totalTt.add i.totalTt
            topLevel := i.topLevel.foldl addTo o.topLevel, maxNameLen := if o.maxNameLen < i.maxNameLen then i.maxNameLen else o.maxNameLen
            fcnList := .none, stats := r.1 }, r.2)

/-- The callers under their stripped names, :292-294 -/
def stripCallers (c : Callers) : Callers := c.foldl (fun d p => d.set (stripPath p.1) p.2) []
/-- The first loop of `strip_dirs`, :287-300: the dict and the longest name -/
def stripLoop : Stats → Stats → Nat → (Stats × Nat) × R Unit
  | st, [], w => ((st, w), .ok ())
  | st, (f, s) :: l, w =>
    let g := stripPath f
    match stdR g with
    | .error e => ((st, w), .error e)
    | .ok t =>
      let w := if t.length > w then t.length else w
      let s := { s with callers := stripCallers s.callers }
      match st.get g with
      | some old => match addFuncStats old s with
        | .ok v => stripLoop (st.set g v) l w
        | .error e => ((st, w), .error e)
      | none => stripLoop (st.set g s) l w
/-- `strip_dirs`, :283-310 -/
def stripDirs (o : Obj) : Obj × R Unit :=
  match stripLoop [] o.stats 0 with
  | ((st, _), .error e) => ({ o with stats := st }, .error e)
  | ((st, w), .ok _) => ({ o with stats := st, topLevel := o.topLevel.foldl (fun s f => addTo s (stripPath f)) [], maxNameLen := w, fcnList := .none, allCallees := none }, .ok ())
/-- `reverse_order`, :278-281 -/
def reverseOrder (o : Obj) : Obj := match o.fcnList with
  | .list (a :: l) => { o with fcnList := .list (a :: l).reverse }
  | _ => o
/-- `calc_callees`, :312-323 -/
def calcCallees (o : Obj) : Obj :=
  match o.allCallees with
  | some (_ :: _) => o
  | _ => { o with allCallees := some (o.stats.foldl (fun all p =>
      let all := if (all.get p.1).isSome then all else all.set p.1 []
      p.2.callers.foldl (fun all q =>
        let all := if (all.get q.1).isSome then all else all.set q.1 []
        all.set q.1 (((all.get q.1).getD []).set p.1 q.2)) all) []) }

/-! ### Sorting -/

def sortDefault : Dict Txt SortDef := [
  (tx "calls", [(1, -1)], tx "call count"), (tx "ncalls", [(1, -1)], tx "call count"), (tx "cumtime", [(3, -1)], tx "cumulative time"),
  (tx "cumulative", [(3, -1)], tx "cumulative time"), (tx "filename", [(4, 1)], tx "file name"), (tx "line", [(5, 1)], tx "line number"),
  (tx "module", [(4, 1)], tx "file name"), (tx "name", [(6, 1)], tx "function name"), (tx "nfl", [(6, 1), (4, 1), (5, 1)], tx "name/file/line"),
  (tx "pcalls", [(0, -1)], tx "primitive call count"), (tx "stdname", [(7, 1)], tx "standard name"), (tx "time", [(2, -1)], tx "internal time"),
  (tx "tottime", [(2, -1)], tx "internal time")]
/-- `sort_arg_dict` of a SampledStats, :532-546 -/
def sortSampled : Dict Txt SortDef := [
  (tx "samples", [(1, -1)], tx "sample count"), (tx "nsamples", [(1, -1)], tx "sample count"), (tx "cumtime", [(3, -1)], tx "cumulative time"),
  (tx "cumulative", [(3, -1)], tx "cumulative time"), (tx "filename", [(4, 1)], tx "file name"), (tx "line", [(5, 1)], tx "line number"),
  (tx "module", [(4, 1)], tx "file name"), (tx "name", [(6, 1)], tx "function name"), (tx "nfl", [(6, 1), (4, 1), (5, 1)], tx "name/file/line"),
  (tx "psamples", [(0, -1)], tx "primitive call count"), (tx "stdname", [(7, 1)], tx "standard name"), (tx "time", [(2, -1)], tx "internal time"),
  (tx "tottime", [(2, -1)], tx "internal time")]
/-- The loop over the prefixes of a word of length `n`, `n - 1`, ..., 1, :229-234 -/
def fragments (word : Txt) (tup : SortDef) : Nat → Dict Txt SortDef × List Txt → Dict Txt SortDef × List Txt
  | 0, s => s
  | n + 1, (d, bad) => if (d.get (word.take (n + 1))).isSome then (d, addTo bad (word.take (n + 1))) else fragments word tup n (d.set (word.take (n + 1)) tup, bad)
/-- `get_sort_arg_defs`, :222-237, over the class's table -/
def sortArgDefs (table : Dict Txt SortDef) (o : Obj) : Obj :=
  match o.sortArg with
  | _ :: _ => o
  | [] =>
    let r := table.foldl (fun s p => fragments p.1 p.2 p.1.length s) ([], [])
    { o with sortArg := r.1.filter fun p => decide (p.1 ∉ r.2) }

/-- An argument of `sort_stats`: an int (or a bool), a text, a SortKey with its value, or any other object, with the exception that it makes as a key of a dict, if it does: for a list the TypeError "cannot use 'list' as a dict key (unhashable type: 'list')" -/
inductive Field where
  | int (isBool : Bool) (n : Int) | text (t : Txt) | key (value : Txt) | other (ty id : Nat) (unhashable : Option Exc)
  deriving DecidableEq, Repr
/-- Which type -/
def Field.ty : Field → Nat
  | .int false _ => 0 | .int true _ => 1 | .text _ => 2 | .key _ => 3 | .other t _ _ => t + 4

/-- What stands in a tuple that is compared -/
inductive Cell where
  | num (x : Num) | txt (t : Txt)
  deriving DecidableEq, Repr
def ltTxt : Txt → Txt → Bool
  | _, [] => false
  | [], _ :: _ => true
  | a :: l, b :: m => if a = b then ltTxt l m else decide (a < b)
/-- `<`; a number and a text do not meet in one column -/
def Cell.lt : Cell → Cell → Bool
  | .num a, .num b => a.lt b
  | .txt a, .txt b => ltTxt a b
  | _, _ => false
/-- `TupleComp.compare`, :567-575 -/
def compare {α : Type} (lt : α → α → Bool) : List (Nat × Int) → (Nat → α) → (Nat → α) → Int
  | [], _, _ => 0
  | (i, d) :: l, a, b => if lt (a i) (b i) then -d else if lt (b i) (a i) then d else compare lt l a b
/-- The tuple of :264-266, without the last item, the function itself -/
def cell (p : Func × Entry) : Nat → Cell
  | 0 => .num (.i p.2.cc) | 1 => .num (.i p.2.nc) | 2 => .num p.2.tt | 3 => .num p.2.ct
  | 4 => .txt p.1.file | 5 => .num (.i p.1.line) | 6 => .txt p.1.name | _ => .txt (stdString p.1)
/-- `list.sort` with `cmp_to_key(TupleComp(sel).compare)`: a stable sort that asks only for `<`, which is a negative answer -/
def sortBy (sel : List (Nat × Int)) (l : Stats) : List Func :=
  (l.mergeSort fun a b => !decide (compare Cell.lt sel (cell b) (cell a) < 0)).map (·.1)

/-- The loop over the words, :254-259 -/
def fieldLoop (defs : Dict Txt SortDef) : List Field → List (Nat × Int) → Txt → Txt → (List (Nat × Int) × Txt) × R Unit
  | [], sel, ty, _ => ((sel, ty), .ok ())
  | w :: l, sel, ty, conn =>
    let get (t : Txt) := match defs.get t with
      | some (s, d) => fieldLoop defs l (sel ++ s) (ty ++ conn ++ d) (tx ", ")
      | none => ((sel, ty), .error (.keyError (.inl t)))
    match w with
    | .text t | .key t => get t
    | .int _ n => ((sel, ty), .error (.keyError (.inr n)))
    | .other _ i none => ((sel, ty), .error (.keyObj i))
    | .other _ _ (some e) => ((sel, ty), .error e)
/-- `func_std_string(func)` for each item of the table, :262-266 -/
def nameAll : Stats → R Unit
  | [] => .ok ()
  | (f, _) :: l => match stdR f with | .error e => .error e | .ok _ => nameAll l
/-- `sort_stats`, :239-276 -/
def sortStats (table : Dict Txt SortDef) (o : Obj) (field : List Field) : Obj × R Unit :=
  match field with
  | [] => ({ o with fcnList := .zero }, .ok ())
  | a :: l =>
    let field : R (List Field) := match a, l with
      | .int _ n, [] => if n = -1 then .ok [.text (tx "stdname")] else if n = 0 then .ok [.text (tx "calls")] else if n = 1 then .ok [.text (tx "time")]
          else if n = 2 then .ok [.text (tx "cumulative")] else .error (.keyError (.inr n))
      | a, l => if l.all fun b => b.ty == a.ty then .ok (a :: l) else .error (.typeError (tx "Can't have mixed argument type"))
    match field with
    | .error e => (o, .error e)
    | .ok field =>
      let o := sortArgDefs table o
      match fieldLoop o.sortArg field [] [] [] with
      | ((_, ty), .error e) => ({ o with sortType := some ty }, .error e)
      | ((sel, ty), .ok _) => match nameAll o.stats with
        | .error e => ({ o with sortType := some ty }, .error e)
        | .ok _ => ({ o with sortType := some ty, fcnList := .list (sortBy sel o.stats) }, .ok ())

/-! ### Selection and the profile -/

/-- A restriction: a text, a float, an int (or a bool), or any other object -/
inductive Sel where
  | text (t : Txt) | float (x : F64) | int (isBool : Bool) (n : Int) | other (id : Nat)
  deriving DecidableEq, Repr
/-- `re.compile(t)`: none for a PatternError, else what `rex.search(s)` finds, or another exception (OverflowError, RecursionError); and `repr()` -/
structure Outside where
  search : Txt → R (Option (Txt → Bool))
  repr : Sel → Txt
/-- `count * sel + .5`, `int()` of it -/
def share (n : Nat) (x : F64) : Int := (F64.add (F64.mul (F64.ofInt n) x) (F64.ofRat (1 / 2))).truncInt
/-- The loop :341-343 -/
def matching (rex : Txt → Bool) : List Func → R (List Func)
  | [] => .ok []
  | f :: l => match stdR f with
    | .error e => .error e
    | .ok s => match matching rex l with
      | .error e => .error e
      | .ok r => .ok (if rex s then f :: r else r)
/-- `eval_print_amount`, :331-355 -/
def evalPrintAmount (W : Outside) (sel : Sel) (l : List Func) (msg : Txt) : R (List Func × Txt) :=
  let done (new : List Func) : List Func × Txt :=
    if l.length ≠ new.length then (new, msg ++ tx "   List reduced from " ++ digits l.length ++ tx " to " ++ digits new.length ++ tx " due to restriction <" ++ W.repr sel ++ tx ">\n") else (new, msg)
  match sel with
  | .text t => match W.search t with
    | .error e => .error e
    | .ok none => .ok (l, msg ++ tx "   <Invalid regular expression " ++ W.repr sel ++ tx ">\n")
    | .ok (some rex) => match matching rex l with
      | .error e => .error e
      | .ok new => .ok (done new)
  | .float x => .ok (if F64.le (F64.zero false) x && F64.lt x F64.one then done (l.take (share l.length x).toNat) else done l)
  | .int _ n => .ok (if 0 ≤ n ∧ n < l.length then done (l.take n.toNat) else done l)
  | .other _ => .ok (done l)

/-- `float(f8(x))`: the float nearest to the decimal text -/
def round3 (a : Num) : F64 :=
  let x := a.toF
  if x.isFinite then (let v := F64.ofRat ((halfEven (x.abs.toRat * 1000) : Rat) / 1000); if x.sign then v.neg else v) else if x.isNaN then F64.qnan else x
structure FuncProfile where
  ncalls : Txt
  tottime : F64
  percallTottime : Num
  cumtime : F64
  percallCumtime : Num
  fileName : Txt
  lineNumber : Int
  deriving DecidableEq, Repr
structure StatsProfile where
  totalTt : Num
  funcProfiles : Dict Txt FuncProfile
  deriving DecidableEq, Repr
/-- `ncalls`: the calls, and the primitive ones after a slash if they are others, :371, :510-512, :492-495 -/
def callsText (e : Entry) : Txt := if e.nc = e.cc then dec e.nc else dec e.nc ++ 47 :: dec e.cc
def callsR (nc cc : Int) : R Txt := match decR nc with
  | .error e => .error e
  | .ok a => if nc = cc then .ok a else match decR cc with
    | .error e => .error e
    | .ok b => .ok (a ++ 47 :: b)
/-- `-1 if n == 0 else float(f8(t/n))` -/
def perR (t : Num) (n : Int) : R Num := if n = 0 then .ok (.i (-1)) else match divR t n with
  | .error e => .error e
  | .ok v => .ok (.f (round3 (.f v)))
/-- One round of the loop, :369-388 -/
def funcProfile (f : Func) (e : Entry) : R FuncProfile := do
  let c ← callsR e.nc e.cc
  let a ← perR e.tt e.nc
  let b ← perR e.ct e.cc
  return ⟨c, round3 e.tt, a, round3 e.ct, b, f.file, f.line⟩
/-- The functions in the order of a report -/
def listed (o : Obj) : List Func := match o.fcnList.on with | some l => l | none => o.stats.keys
/-- `get_stats_profile`, :357-390 -/
def getStatsProfile (o : Obj) : R StatsProfile :=
  let l := listed o
  if l.isEmpty then .ok ⟨.i 0, []⟩ else
  let rec go : List Func → Dict Txt FuncProfile → R (Dict Txt FuncProfile)
    | [], d => .ok d
    | f :: l, d => match o.stats.get f with
      | none => .error (.keyFunc f.file f.line f.name)
      | some e => match funcProfile f e with
        | .error e => .error e
        | .ok p => go l (d.set f.name p)
  match go l [] with
  | .error e => .error e
  | .ok d => .ok ⟨.f (round3 o.totalTt), d⟩
end PyLean.CoreLibs.PstatsMod
