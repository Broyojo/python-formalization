import PyLean.CoreLibs.PstatsMod.Base

/-! Lib/pstats.py: the reports, for any stream that takes the texts one after another and may raise at each; loading, adding and the factory, over any files. -/

namespace PyLean.CoreLibs.PstatsMod

section
variable {σ : Type}

/-- `stream.write(t)`: none, or the exception that it raises -/
abbrev Stream (σ : Type) := Txt → σ → Option Nat × σ
/-- What runs on the object and the stream -/
abbrev P (σ α : Type) := Obj × σ → R α × (Obj × σ)
instance : Monad (P σ) where
  pure a := fun s => (.ok a, s)
  bind m k := fun s => match m s with | (.ok a, s) => k a s | (.error e, s) => (.error e, s)
def self : P σ Obj := fun s => (.ok s.1, s)
def setSelf (o : Obj) : P σ Unit := fun s => (.ok (), (o, s.2))
def raise {α : Type} (e : Exc) : P σ α := fun s => (.error e, s)
variable (W : Stream σ)
def wr (t : Txt) : P σ Unit := fun s => match W t s.2 with | (none, u) => (.ok (), (s.1, u)) | (some e, u) => (.error (.ext e), (s.1, u))
/-- These texts are written in this order, up to the first exception. -/
def wrs : List Txt → P σ Unit
  | [] => pure ()
  | t :: l => do wr W t; wrs l
/-- What `print(*args, end=fin)` writes -/
def piece (args : List Txt) (fin : Txt := [10]) : List Txt := args.intersperse [32] ++ [fin]
def pr (args : List Txt) (fin : Txt := [10]) : P σ Unit := wrs W (piece args fin)
def each {α : Type} (l : List α) (f : α → P σ Unit) : P σ Unit := match l with
  | [] => pure ()
  | a :: l => do f a; each l f
def spaces (n : Nat) : Txt := List.replicate n 32
/-- `self.stats[func]` -/
def entryOf (f : Func) : P σ Entry := do match (← self).stats.get f with | some e => pure e | none => raise (.keyFunc f.file f.line f.name)

/-- The list and the message before the restrictions, :394-399 -/
def startOf (o : Obj) : List Func × Txt := match o.fcnList.on with
  | some l => (l, tx "   Ordered by: " ++ (o.sortType.getD []) ++ [10])
  | none => (o.stats.keys, tx "   Random listing order was used\n")
/-- `get_print_list`, :392-414 -/
def getPrintList (X : Outside) (sel : List Sel) : P σ (Nat × List Func) := do
  let o ← self
  let r := sel.foldl (fun r s => evalPrintAmount X s r.1 r.2) (startOf o)
  if r.1.isEmpty then return (0, r.1)
  pr W [r.2]
  let width := if r.1.length < o.stats.length then r.1.foldl (fun w f => if (stdString f).length > w then (stdString f).length else w) 0 else o.maxNameLen
  return (width + 2, r.1)

/-- `print_title`, :505-507, and of SampledStats, :551-553 -/
def printTitle : P σ Unit := do
  if (← self).sampled then pr W [tx " nsamples  tottime persample cumtime persample"] [32]
  else pr W [tx "   ncalls  tottime  percall  cumtime  percall"] [32]
  pr W [tx "filename:lineno(function)"]
/-- `print_line`, :509-525 -/
def printLine (f : Func) : P σ Unit := do
  let e ← entryOf f
  let c := dec e.nc
  let c := if e.nc ≠ e.cc then c ++ [47] ++ dec e.cc else c
  pr W [rjust 9 c] [32]
  pr W [f8 e.tt] [32]
  (if e.nc = 0 then pr W [spaces 8] [32] else pr W [f8 (.f (e.tt.div e.nc))] [32])
  pr W [f8 e.ct] [32]
  (if e.cc = 0 then pr W [spaces 8] [32] else pr W [f8 (.f (e.ct.div e.cc))] [32])
  pr W [stdString f]
/-- `print_stats`, :416-437; `top` is the set in the order in which it is walked. -/
def printStats (X : Outside) (amount : List Sel) : P σ Unit := do
  let o ← self
  each o.files fun t => pr W [t]
  (if o.files ≠ [] then pr W [] else pure ())
  let indent := spaces 8
  each o.topLevel fun f => pr W [indent, functionName f]
  pr W [indent, dec o.totalCalls, tx "function calls"] [32]
  (if o.totalCalls ≠ o.primCalls then pr W [tx "(" ++ dec o.primCalls ++ tx " primitive calls)"] [32] else pure ())
  pr W [tx "in " ++ fix3 o.totalTt ++ tx " seconds"]
  pr W []
  let r ← getPrintList W X amount
  if r.2.isEmpty then return ()
  printTitle W
  each r.2 (printLine W)
  pr W []
  pr W []

/-- `print_call_subheading`, :477-478, and of SampledStats, :548-549 -/
def printCallSubheading (n : Nat) : P σ Unit := do
  if (← self).sampled then pr W [spaces n ++ tx "    nsamples  tottime  cumtime"] else pr W [spaces n ++ tx "    ncalls  tottime  cumtime"]
/-- Is the first caller of the first function that has one a tuple? :468-473 -/
def newStyle : Stats → Bool
  | [] => false
  | (_, e) :: l => match e.callers with
    | [] => newStyle l
    | (_, .prof ..) :: _ => true
    | (_, .calls _) :: _ => false
/-- `print_call_heading`, :465-475 -/
def printCallHeading (n : Nat) (title : Txt) : P σ Unit := do
  pr W [ljust n (tx "Function ") ++ title]
  if newStyle (← self).stats then printCallSubheading W n
/-- `<` on the triples -/
def Func.lt (a b : Func) : Bool :=
  if a.file = b.file then (if a.line = b.line then ltTxt a.name b.name else decide (a.line < b.line)) else ltTxt a.file b.file
/-- `sorted(d.keys())` -/
def sortedKeys (d : Callers) : List Func := d.keys.mergeSort fun a b => !b.lt a
/-- One round of the loop at :486-503; `first`: `indent` is still empty. -/
def callRow (n : Nat) (d : Callers) (first : Bool) (f : Func) : P σ Unit := do
  let ind := if first then 0 else 1
  match d.get f with
  | none => raise (.keyFunc f.file f.line f.name)
  | some (.prof nc cc tt ct) =>
    let s := if nc ≠ cc then dec nc ++ [47] ++ dec cc else dec nc
    let s := rjust (7 + 2 * ind) s ++ [32] ++ f8 tt ++ [32] ++ f8 ct ++ [32, 32] ++ stdString f
    pr W [spaces (ind * (n + 1)) ++ s]
  | some (.calls c) => do
    let e ← entryOf f
    let s := stdString f ++ [40] ++ dec c ++ [41, 32] ++ f8 e.ct
    pr W [spaces (ind * (n + 3)) ++ s]
def callRows (n : Nat) (d : Callers) : Bool → List Func → P σ Unit
  | _, [] => pure ()
  | first, f :: l => do callRow W n d first f; callRows n d false l
/-- `print_call_line`, :480-503 -/
def printCallLine (n : Nat) (source : Func) (d : Callers) (arrow : Txt) : P σ Unit := do
  pr W [ljust n (stdString source) ++ arrow] [32]
  if d.isEmpty then pr W [] else callRows W n d true (sortedKeys d)
/-- `print_callees`, :439-452 -/
def printCallees (X : Outside) (amount : List Sel) : P σ Unit := do
  let r ← getPrintList W X amount
  if r.2.isEmpty then return ()
  setSelf (calcCallees (← self))
  printCallHeading W r.1 (tx "called...")
  let all := ((← self).allCallees).getD []
  each r.2 fun f => printCallLine W r.1 f ((all.get f).getD []) (tx "->")
  pr W []
  pr W []
/-- `print_callers`, :454-463 -/
def printCallers (X : Outside) (amount : List Sel) : P σ Unit := do
  let r ← getPrintList W X amount
  if r.2.isEmpty then return ()
  printCallHeading W r.1 (tx "was called by...")
  each r.2 fun f => do
    let e ← entryOf f
    printCallLine W r.1 f e.callers (tx "<-")
  pr W []
  pr W []
end
end PyLean.CoreLibs.PstatsMod
