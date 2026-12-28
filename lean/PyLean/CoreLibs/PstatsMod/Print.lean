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
/-- What a computation gives, or its exception -/
def lift {α : Type} (r : R α) : P σ α := fun s => (r, s)
/-- `print` of arguments whose `str()` may raise: each is asked for when its turn comes, after those before it are written. -/
def prR : List (R Txt) → P σ Unit
  | [] => pure ()
  | t :: l => do wr W (← lift t); prR l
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
/-- The restrictions one after another, :401-402 -/
def choose (X : Outside) : List Sel → List Func × Txt → R (List Func × Txt)
  | [], r => .ok r
  | s :: l, r => match evalPrintAmount X s r.1 r.2 with
    | .error e => .error e
    | .ok r => choose X l r
/-- The longest name, :409-413 -/
def widest : List Func → Nat → R Nat
  | [], w => .ok w
  | f :: l, w => match stdR f with
    | .error e => .error e
    | .ok s => widest l (if s.length > w then s.length else w)
/-- `get_print_list`, :392-414 -/
def getPrintList (X : Outside) (sel : List Sel) : P σ (Nat × List Func) := do
  let o ← self
  let r ← lift (choose X sel (startOf o))
  if r.1.isEmpty then return (0, r.1)
  pr W [r.2]
  let width ← lift (if r.1.length < o.stats.length then widest r.1 0 else .ok o.maxNameLen)
  return (width + 2, r.1)

/-- `print_title`, :505-507, and of SampledStats, :551-553 -/
def printTitle : P σ Unit := do
  if (← self).sampled then pr W [tx " nsamples  tottime persample cumtime persample"] [32]
  else pr W [tx "   ncalls  tottime  percall  cumtime  percall"] [32]
  pr W [tx "filename:lineno(function)"]
/-- `f8(t/n)`, or 8 spaces without calls, :515-518, :520-523 -/
def average (t : Num) (n : Int) : R Txt := if n = 0 then .ok (spaces 8) else match divR t n with
  | .error e => .error e
  | .ok v => .ok (f8 (.f v))
/-- `print_line`, :509-525 -/
def printLine (f : Func) : P σ Unit := do
  let e ← entryOf f
  let c ← lift (callsR e.nc e.cc)
  pr W [rjust 9 c] [32]
  pr W [f8 e.tt] [32]
  pr W [← lift (average e.tt e.nc)] [32]
  pr W [f8 e.ct] [32]
  pr W [← lift (average e.ct e.cc)] [32]
  pr W [← lift (stdR f)]
/-- The head of `print_stats`, :417-427; `top` is the set in the order in which it is walked. -/
def printHead (o : Obj) : P σ Unit := do
  each o.files fun t => pr W [t]
  (if o.files ≠ [] then pr W [] else pure ())
  each o.topLevel fun f => pr W [spaces 8, functionName f]
  prR W [.ok (spaces 8), .ok [32], decR o.totalCalls, .ok [32], .ok (tx "function calls"), .ok [32]]
  (if o.totalCalls ≠ o.primCalls then do
    let d ← lift (decR o.primCalls)
    pr W [tx "(" ++ d ++ tx " primitive calls)"] [32]
  else pure ())
  pr W [tx "in " ++ fix3 o.totalTt ++ tx " seconds"]
  pr W []
/-- `print_stats`, :416-437 -/
def printStats (X : Outside) (amount : List Sel) : P σ Unit := do
  printHead W (← self)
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
/-- One round of the loop at :486-503; `first`: `indent` is still empty. The compiler makes `'%s(%r) %s' % (name, value, ...)` with a literal format into an f-string, so `value` becomes a text before the entry of `func` is looked up. -/
def callRow (n : Nat) (d : Callers) (first : Bool) (f : Func) : P σ Unit := do
  let ind := if first then 0 else 1
  let name ← lift (stdR f)
  match d.get f with
  | none => raise (.keyFunc f.file f.line f.name)
  | some (.prof nc cc tt ct) =>
    let s ← lift (callsR nc cc)
    let s := rjust (7 + 2 * ind) s ++ [32] ++ f8 tt ++ [32] ++ f8 ct ++ [32, 32] ++ name
    pr W [spaces (ind * (n + 1)) ++ s]
  | some (.calls c) => do
    let c ← lift (decR c)
    let e ← entryOf f
    let s := name ++ [40] ++ c ++ [41, 32] ++ f8 e.ct
    pr W [spaces (ind * (n + 3)) ++ s]
def callRows (n : Nat) (d : Callers) : Bool → List Func → P σ Unit
  | _, [] => pure ()
  | first, f :: l => do callRow W n d first f; callRows n d false l
/-- `print_call_line`, :480-503 -/
def printCallLine (n : Nat) (source : Func) (d : Callers) (arrow : Txt) : P σ Unit := do
  let name ← lift (stdR source)
  pr W [ljust n name ++ arrow] [32]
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
