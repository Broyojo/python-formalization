import PyLean.Core

/-!
`list.sort()` (and so `sorted()`), Objects/listobject.c of CPython 3.15.2, as the sequence of `<`
comparisons it makes, for a comparison that can raise.

`list_sort_impl` (:2965-3200) returns at once for fewer than two elements (:3129-3130). Otherwise it
cuts the list into runs: `count_run` (:1972-2063) finds the natural run at the front, and when that
run is shorter than `minrun` the run is extended by `binarysort` (:1834-1954). For a list of fewer
than `MAX_MINRUN = 64` elements `merge_init` sets `mr_e = 0` (:2283-2288), so `minrun_next`
(:2768-2775) gives the list's length: the list is one run, `binarysort` finishes it, and nothing is
merged. `listSort` is exactly that path. For 64 elements or more CPython cuts the list into several
runs and merges them (`merge_at`, galloping); the model sorts it as one run all the same, so on such
lists it makes its comparisons in another order than CPython (the sorted result is the same when `<`
is a strict total order, `listSort_eq`). The theorems that pin which comparison raises say which of
them hold at any length.

`IFLT` (:1736) stops the sort at the first comparison that raises and passes the exception on; the
comparison is `PyObject_RichCompareBool(v, w, Py_LT)` (`safe_object_compare`, :2788-2792) or, when
all elements have one type, that type's `tp_richcompare` (`unsafe_object_compare`), both
`v.__lt__(w)` for the objects sorted here; `lt v w` stands for it.
-/

namespace PyLean.Ipaddress

open PyLean

/-- The `IF_NEXT_SMALLER` loops of `count_run` (:2003-2006 and :2052-2055) from a run whose last
element is `last`: the next element `y` is compared as `y < last` (`lo[n] < lo[n-1]`); `True`
ends the run, else `y` joins it. Gives the elements that joined and the rest of the list. -/
def scanAsc {α : Type} (lt : α → α → Py Bool) (last : α) : List α → Py (List α × List α)
  | [] => .ok ([], [])
  | y :: ys => do
    if ← lt y last then return ([], y :: ys)
    else
      let r ← scanAsc lt y ys
      return (y :: r.1, r.2)

/-- `REVERSE_LAST_NEQ` (:1984-1990) on the first `n = arr.length` slots: when `neq` is positive,
reverse the last `neq + 1` of them. -/
def revLastNeq {α : Type} (arr : List α) (neq : Nat) : List α :=
  if neq = 0 then arr
  else arr.take (arr.length - (neq + 1)) ++ (arr.drop (arr.length - (neq + 1))).reverse

/-- The descending loop of `count_run` (:2031-2044): `arr` holds the first `n` slots and `prev`
is `lo[n-1]` (an element no reversal has moved yet). `IF_NEXT_SMALLER`, `y < prev`, ends a group
of equal elements (`REVERSE_LAST_NEQ`) and takes `y`; else `IF_NEXT_LARGER`, `prev < y`, ends the
run; else `y` is equal and joins the group (`++neq`). -/
def scanDesc {α : Type} (lt : α → α → Py Bool) (arr : List α) (neq : Nat) (prev : α) :
    List α → Py (List α × Nat × List α)
  | [] => .ok (arr, neq, [])
  | y :: ys => do
    if ← lt y prev then scanDesc lt (revLastNeq arr neq ++ [y]) 0 y ys
    else if ← lt prev y then return (arr, neq, y :: ys)
    else scanDesc lt (arr ++ [y]) (neq + 1) y ys

/-- `count_run` from :2024: the run so far `run` (in array order) and `y = lo[n]`, which is
strictly less than `lo[n-1]`, so `++n` (:2024); the descending loop (:2031-2044), the last
`REVERSE_LAST_NEQ` (:2045), the reversal of the whole run (:2046), and the ascending extension
(:2052-2055) from the run's new last element. -/
def descRun {α : Type} (lt : α → α → Py Bool) (run : List α) (y : α) (ys : List α) :
    Py (List α × List α) := do
  let r ← scanDesc lt (run ++ [y]) 0 y ys
  let arr := (revLastNeq r.1 r.2.1).reverse
  let s ← scanAsc lt (arr.getLastD y) r.2.2
  return (arr ++ s.1, s.2)

/-- `count_run(ms, lo, nremaining)`, :1972-2063, on the whole list: the run at the front, as it
is in the array afterwards (ascending), and the untouched rest. The ascending scan (:2003-2006);
if it reaches the end, the run is the list (:2007-2008); if it took more than one element,
`lo[0] < lo[n-1]` (:2020) means a strict ascent somewhere and the run ends there (:2021), else the
run is all equal and is reversed in place (:2022) before the descending part. -/
def countRun {α : Type} (lt : α → α → Py Bool) : List α → Py (List α × List α)
  | [] => .ok ([], [])
  | x :: xs => do
    let r ← scanAsc lt x xs
    match r.2 with
    | [] => return (x :: r.1, [])
    | y :: ys =>
      if r.1.isEmpty then descRun lt [x] y ys
      else if ← lt x ((x :: r.1).getLastD x) then return (x :: r.1, y :: ys)
      else descRun lt (x :: r.1).reverse y ys

/-- The binary search of `binarysort`, :1907-1931: `M = (L + R) >> 1`, `pivot < a[M]` sets
`R = M`, else `L = M + 1`, `do ... while (L < R)`. `fuel` bounds the passes (`a.length + 1` is
enough: each pass shrinks `R - L`). -/
def bsearch {α : Type} (lt : α → α → Py Bool) (pivot : α) (a : List α) :
    Nat → Nat → Nat → Py Nat
  | 0, _, _ => .error .modelFuel
  | fuel + 1, L, R => do
    let M := (L + R) / 2
    if ← lt pivot (a.getD M pivot) then
      if L < M then bsearch lt pivot a fuel L M else return L
    else
      if M + 1 < R then bsearch lt pivot a fuel (M + 1) R else return M + 1

/-- One pass of `binarysort`'s outer loop, :1898-1949: search `a[0:ok]` from `L = 0`, `R = ok`
and put the pivot at `L`. -/
def binIns {α : Type} (lt : α → α → Py Bool) (a : List α) (pivot : α) : Py (List α) := do
  let L ← bsearch lt pivot a (a.length + 1) 0 a.length
  return a.take L ++ pivot :: a.drop L

/-- `list.sort()` without `key` or `reverse` (see the module note): fewer than two elements return
unchanged (:3129-3130); else `count_run` (:3147) and, when the run is shorter than the list,
`binarysort` of the rest into it (:3150-3158, the call at :3155). -/
def listSort {α : Type} (lt : α → α → Py Bool) (l : List α) : Py (List α) :=
  if l.length < 2 then .ok l
  else do
    let r ← countRun lt l
    r.2.foldlM (binIns lt) r.1

end PyLean.Ipaddress
