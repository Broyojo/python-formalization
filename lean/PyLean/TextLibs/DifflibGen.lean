import PyLean.TextLibs.DifflibRatio
import PyLean.TextLibs.DifflibText
import PyLean.CoreLibs.Functools.Eff

/-!
`_check_types`, `unified_diff` and `context_diff` (`Lib/difflib.py:1101-1292`) as generators over objects that run code: the
truth test, `x[0]`, `repr`, `format` and `+` of any argument or line can change the state and raise.

Limits: `a` and `b` are lists or tuples when they get to the matcher (a `str` is refused before); the matcher asks the lines
for `__hash__` and `__eq__` as in `DifflibObj.lean`, without a state; `isinstance` goes by the class; `n` is not negative.
-/

namespace PyLean.TextLibs.Difflib

open PyLean
open PyLean.CoreLibs.Functools.Eff (EM raise Then then_run bind_run pure_run raise_run ite_run Stops)

/-! ### Generators -/

/-- What is left of a generator: finished, about to raise, about to yield, or about to run something, which picks how it goes
on by the state and changes the state. -/
inductive Prog (σ β : Type) where
  | done
  | fail (e : PyExc)
  | yield (x : β) (k : Prog σ β)
  | run (w : σ → σ) (k : σ → Prog σ β)

namespace Prog
variable {σ β γ : Type}

/-- `x = m; k(x)`. -/
def act (m : EM σ γ) (k : γ → Prog σ β) : Prog σ β :=
  .run (fun s => (m s).2) fun s => match (m s).1 with
    | .ok x => k x
    | .error e => .fail e

/-- `g; h`. -/
def append : Prog σ β → Prog σ β → Prog σ β
  | .done, h => h
  | .fail e, _ => .fail e
  | .yield x k, h => .yield x (k.append h)
  | .run w k, h => .run w fun s => (k s).append h

instance : Append (Prog σ β) := ⟨append⟩

/-- `for x in l: f(x)`. -/
def each (l : List γ) (f : γ → Prog σ β) : Prog σ β := l.foldr (fun x g => f x ++ g) .done

/-- `next()`: `none` is `StopIteration`. An exception finishes the generator. -/
def next : Prog σ β → σ → (Py (Option β) × σ) × Prog σ β
  | .done, s => ((.ok none, s), .done)
  | .fail e, s => ((.error e, s), .done)
  | .yield x k, s => ((.ok (some x), s), k)
  | .run w k, s => (k s).next (w s)

/-- The outcomes of the first `n` calls of `next()`, and the state after each. -/
def runs : Nat → Prog σ β → σ → List (Py (Option β) × σ)
  | 0, _, _ => []
  | n + 1, g, s => (g.next s).1 :: runs n (g.next s).2 (g.next s).1.2

theorem done_append (g : Prog σ β) : (.done : Prog σ β) ++ g = g := rfl
theorem yield_append (x : β) (k g : Prog σ β) : Prog.yield x k ++ g = .yield x (k ++ g) := rfl
theorem act_append (m : EM σ γ) (k : γ → Prog σ β) (g : Prog σ β) : act m k ++ g = act m fun x => k x ++ g := by
  show Prog.append (act m k) g = _
  simp only [act, append]
  congr 1
  funext s
  cases (m s).1 <;> rfl

theorem append_done (g : Prog σ β) : g ++ (.done : Prog σ β) = g := by
  show g.append .done = g
  induction g with
  | done => rfl
  | fail e => rfl
  | yield x k ih => simp only [append, ih]
  | run w k ih => simp only [append, ih]

theorem append_assoc (g h i : Prog σ β) : g ++ h ++ i = g ++ (h ++ i) := by
  show (g.append h).append i = g.append (h.append i)
  induction g with
  | done => rfl
  | fail e => rfl
  | yield x k ih => simp only [append, ih]
  | run w k ih => simp only [append, ih]

theorem each_append (l m : List γ) (f : γ → Prog σ β) : each (l ++ m) f = each l f ++ each m f := by
  induction l with
  | nil => rfl
  | cons x r ih => simp only [each, List.cons_append, List.foldr_cons, append_assoc] at ih ⊢; rw [ih]

theorem each_each {δ : Type} (l : List γ) (f : γ → List δ) (h : δ → Prog σ β) : each l (fun x => each (f x) h) = each (l.flatMap f) h := by
  induction l with
  | nil => rfl
  | cons x r ih =>
    rw [List.flatMap_cons, each_append, ← ih]
    rfl

/-- A generator that only yields. -/
def ofList (l : List β) : Prog σ β := l.foldr .yield .done

theorem act_pure (m : EM σ γ) (k : γ → Prog σ β) (s : σ) (x : γ) (h : m s = (.ok x, s)) (n : Nat) : runs n (act m k) s = runs n (k x) s := by
  cases n with
  | zero => rfl
  | succ n => simp only [runs, act, next, h]

theorem runs_ofList (l : List β) (s : σ) : ∀ n, runs n (ofList l) s = (List.range n).map fun i => (.ok l[i]?, s) := by
  have h0 : ∀ n, runs n (.done : Prog σ β) s = (List.range n).map fun i => (.ok ([] : List β)[i]?, s) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [runs, next, ih, List.range_succ_eq_map, List.map_cons, List.map_map]
      rfl
  induction l with
  | nil => exact h0
  | cons x r ih =>
    intro n
    cases n with
    | zero => rfl
    | succ n =>
      have := ih n
      simp only [ofList, List.foldr_cons] at this ⊢
      simp only [runs, next, this, List.range_succ_eq_map, List.map_cons, List.map_map]
      rfl
end Prog

/-! ### Objects -/

/-- The strings of `get_theme(...).difflib` that `unified_diff` uses. -/
structure Theme where
  header : Str
  hunk : Str
  context : Str
  removed : Str
  added : Str
  reset : Str
  deriving DecidableEq, Repr

/-- What the diffs ask of objects `V`, with lines `L` among them, in a state `σ`. -/
structure DWorld (σ V L : Type) where
  /-- The truth test. -/
  truth : V → EM σ Bool
  /-- `x[0]`. -/
  first : V → EM σ V
  /-- `isinstance(x, str)`. -/
  isStr : V → Bool
  /-- `type(x).__name__`. -/
  ty : V → String
  /-- `'%r' % (x,)`. -/
  repr : V → EM σ String
  /-- `f'{x}'` and `'{}'.format(x)`. -/
  format : V → EM σ Str
  /-- `p + x` for a `str` literal `p`. -/
  add : Str → V → EM σ Str
  /-- A `str` literal, for the defaults. -/
  lit : Str → V
  /-- The items of a list, a line as an object, and what the matcher asks of lines. -/
  elems : V → List L
  line : L → V
  ops : Ops L
  /-- `can_colorize()`. -/
  canColorize : EM σ Bool
  /-- `get_theme(force_color=True).difflib` for True, `get_theme(force_no_color=True).difflib` for False. -/
  theme : Bool → EM σ Theme

variable {σ V L : Type}

/-! ### `_check_types` -/

/-- `Lib/difflib.py:1278-1283`. The message takes `x[0]` twice more, and then its `repr`. -/
def lineCheckM (W : DWorld σ V L) (x : V) : EM σ Unit := do
  if ← W.truth x then
    let y ← W.first x
    if !W.isStr y then
      let y ← W.first x
      let t := W.ty y
      let y ← W.first x
      let r ← W.repr y
      raise (.typeError s!"lines to compare must be str, not {t} ({r})")

/-- `Lib/difflib.py:1284-1289`. -/
def seqCheckM (W : DWorld σ V L) (x : V) : EM σ Unit :=
  if W.isStr x then raise (.typeError s!"input must be a sequence of strings, not {W.ty x}") else pure ()

/-- `Lib/difflib.py:1290-1292`. -/
def argsCheckM (W : DWorld σ V L) : List V → EM σ Unit
  | [] => pure ()
  | x :: r => do
    if !W.isStr x then
      let t ← W.repr x
      raise (.typeError s!"all arguments must be str, not: {t}")
    argsCheckM W r

/-- `_check_types(a, b, *args)`, `Lib/difflib.py:1271-1292`. -/
def checkTypesM (W : DWorld σ V L) (a b : V) (args : List V) : EM σ Unit := do
  lineCheckM W a
  lineCheckM W b
  seqCheckM W a
  seqCheckM W b
  argsCheckM W args

/-- `x and not isinstance(x[0], str)` in the state `s`, with the error it leads to; else `k` of the state. -/
def LineThen {β : Type} (W : DWorld σ V L) (x : V) (s : σ) (R : Py β × σ) (k : σ → Prop) : Prop :=
  Then (W.truth x s) R fun b s => (b = false → k s) ∧ (b = true → Then (W.first x s) R fun y s =>
    (W.isStr y = true → k s) ∧ (W.isStr y = false → Then (W.first x s) R fun y1 s => Then (W.first x s) R fun y2 s =>
      Then (W.repr y2 s) R fun r s => R = (.error (.typeError s!"lines to compare must be str, not {W.ty y1} ({r})"), s)))

/-- Every argument in turn. -/
def ArgsThen {β : Type} (W : DWorld σ V L) : List V → σ → Py β × σ → (σ → Prop) → Prop
  | [], s, _, k => k s
  | x :: r, s, R, k => (W.isStr x = true → ArgsThen W r s R k) ∧ (W.isStr x = false →
      Then (W.repr x s) R fun t s => R = (.error (.typeError s!"all arguments must be str, not: {t}"), s))

/-- `f` is `_check_types`: the five checks in order, for every `a`, `b` and `args`; the first that fails raises its message, and
an exception of a truth test, of an `x[0]` or of a `repr` comes out where it happens. -/
def CheckTypesIs (f : ∀ {σ V L : Type}, DWorld σ V L → V → V → List V → EM σ Unit) : Prop :=
  ∀ (σ V L : Type) (W : DWorld σ V L) (a b : V) (args : List V) (s : σ) (R : Py Unit × σ), R = f W a b args s →
    LineThen W a s R fun s => LineThen W b s R fun s =>
      (W.isStr a = true → R = (.error (.typeError s!"input must be a sequence of strings, not {W.ty a}"), s)) ∧
      (W.isStr a = false → W.isStr b = true → R = (.error (.typeError s!"input must be a sequence of strings, not {W.ty b}"), s)) ∧
      (W.isStr a = false → W.isStr b = false → ArgsThen W args s R fun s => R = (.ok (), s))

theorem then_det {β γ : Type} {r : Py γ × σ} {R R' : Py β × σ} {k k' : γ → σ → Prop} (h : Then r R k) (h' : Then r R' k')
    (hk : ∀ a s, k a s → k' a s → R = R') : R = R' := by
  obtain ⟨r, s⟩ := r
  cases r with
  | error e => exact (h.1 e s rfl).trans (h'.1 e s rfl).symm
  | ok a => exact hk a s (h.2 a s rfl) (h'.2 a s rfl)

theorem line_then (W : DWorld σ V L) (x : V) (m : EM σ Unit) (s : σ) (R : Py Unit × σ) (k : σ → Prop)
    (hR : R = (lineCheckM W x >>= fun _ => m) s) (h : ∀ s', R = m s' → k s') : LineThen W x s R k := by
  simp only [lineCheckM, bind_run] at hR
  refine ⟨fun e s1 h1 => by rw [hR, h1], fun b s1 h1 => ?_⟩
  rw [h1] at hR
  refine ⟨fun hb => h s1 (by rw [hR, hb]; rfl), fun hb => ?_⟩
  subst hb
  simp only [ite_true, bind_run] at hR
  refine ⟨fun e s2 h2 => by rw [hR, h2], fun y s2 h2 => ?_⟩
  rw [h2] at hR
  refine ⟨fun hy => h s2 (by rw [hR]; simp [hy, pure_run]), fun hy => ?_⟩
  simp only [hy, Bool.not_false, ite_true, bind_run] at hR
  refine ⟨fun e s3 h3 => by rw [hR, h3], fun y1 s3 h3 => ?_⟩
  rw [h3] at hR
  simp only at hR
  refine ⟨fun e s4 h4 => by rw [hR, h4], fun y2 s4 h4 => ?_⟩
  rw [h4] at hR
  simp only at hR
  refine ⟨fun e s5 h5 => by rw [hR, h5], fun r s5 h5 => ?_⟩
  rw [h5] at hR
  exact hR

theorem args_then (W : DWorld σ V L) : ∀ (l : List V) (s : σ) (R : Py Unit × σ), R = argsCheckM W l s →
    ArgsThen W l s R fun s => R = (.ok (), s) := by
  intro l
  induction l with
  | nil => intro s R hR; exact hR
  | cons x r ih =>
    intro s R hR
    simp only [argsCheckM] at hR
    refine ⟨fun hx => ih s R (by rw [hR]; simp [hx]), fun hx => ?_⟩
    simp only [hx, Bool.not_false, ite_true, bind_run] at hR
    refine ⟨fun e s1 h1 => by rw [hR, h1], fun t s1 h1 => ?_⟩
    rw [h1] at hR
    exact hR

def CheckTypesBody : Prop := CheckTypesIs checkTypesM
theorem checkTypesBody_proven : CheckTypesBody := by
  intro σ V L W a b args s R hR
  refine line_then W a _ s R _ hR fun s hR => line_then W b _ s R _ hR fun s hR => ?_
  simp only [seqCheckM, bind_run, ite_run, raise_run, pure_run] at hR
  refine ⟨fun h => ?_, fun h h' => ?_, fun h h' => ?_⟩
  · simpa [h] using hR
  · simpa [h, h'] using hR
  · exact args_then W args s R (by simpa [h, h'] using hR)

theorem line_det {β : Type} (W : DWorld σ V L) (x : V) (s : σ) (R R' : Py β × σ) (k k' : σ → Prop) (h : LineThen W x s R k)
    (h' : LineThen W x s R' k') (hk : ∀ s, k s → k' s → R = R') : R = R' := by
  refine then_det h h' fun b s h h' => ?_
  cases b with
  | false => exact hk s (h.1 rfl) (h'.1 rfl)
  | true =>
    refine then_det (h.2 rfl) (h'.2 rfl) fun y s h h' => ?_
    cases hy : W.isStr y with
    | true => exact hk s (h.1 hy) (h'.1 hy)
    | false =>
      exact then_det (h.2 hy) (h'.2 hy) fun _ s h h' => then_det h h' fun _ s h h' => then_det h h' fun _ s h h' => h.trans h'.symm

theorem args_det {β : Type} (W : DWorld σ V L) (R R' : Py β × σ) (k k' : σ → Prop) (hk : ∀ s, k s → k' s → R = R') : ∀ (l : List V) (s : σ),
    ArgsThen W l s R k → ArgsThen W l s R' k' → R = R' := by
  intro l
  induction l with
  | nil => intro s h h'; exact hk s h h'
  | cons x r ih =>
    intro s h h'
    cases hx : W.isStr x with
    | true => exact ih s (h.1 hx) (h'.1 hx)
    | false => exact then_det (h.2 hx) (h'.2 hx) fun _ s h h' => h.trans h'.symm

theorem checkTypes_unique {f : ∀ {σ V L : Type}, DWorld σ V L → V → V → List V → EM σ Unit} (h : CheckTypesIs f) (W : DWorld σ V L)
    (a b : V) (args : List V) (s : σ) : f W a b args s = checkTypesM W a b args s := by
  refine line_det W a s _ _ _ _ (h σ V L W a b args s _ rfl) (checkTypesBody_proven σ V L W a b args s _ rfl) fun s h h' => ?_
  refine line_det W b s _ _ _ _ h h' fun s h h' => ?_
  cases ha : W.isStr a with
  | true => exact (h.1 ha).trans (h'.1 ha).symm
  | false =>
    cases hb : W.isStr b with
    | true => exact (h.2.1 ha hb).trans (h'.2.1 ha hb).symm
    | false => exact args_det W _ _ _ _ (fun s h h' => h.trans h'.symm) args s (h.2.2 ha hb) (h'.2.2 ha hb)

/-! ### `unified_diff` -/

/-- The arguments of `unified_diff` and `context_diff` after `a` and `b`; `none` is left out. -/
structure DArgs (V : Type) where
  fromfile : Option V := none
  tofile : Option V := none
  fromfiledate : Option V := none
  tofiledate : Option V := none
  n : Option Nat := none
  lineterm : Option V := none

/-- `Lib/difflib.py:1146-1149`. -/
def themeM (W : DWorld σ V L) (color : Option V) : EM σ Theme := do
  let c ← match color with
    | none => pure false
    | some c => W.truth c
  let c ← if c then W.canColorize else pure false
  if c then W.theme true else W.theme false

/-- `'\t{}'.format(d) if d else ''`. -/
def dateM (W : DWorld σ V L) (d : V) : EM σ Str := do
  if ← W.truth d then
    let t ← W.format d
    pure (9 :: t)
  else pure []

/-- All of the groups that `SequenceMatcher(None, a, b).get_grouped_opcodes(n)` yields, or the exception of its first `next()`:
no later one raises. -/
def groupsM (W : DWorld σ V L) (a b : V) (n : Nat) : Py (List (List Op)) :=
  match makeO W.ops none (W.elems a) (W.elems b) true with
  | .error e => .error e
  | .ok s => (getGroupedO W.ops s n).2

/-- `yield p + f'{x}' + q`. -/
def yieldF (W : DWorld σ V L) (p : Str) (x : V) (q : Str) : Prog σ Str := .act (W.format x) fun t => .yield (p ++ t ++ q) .done
/-- `yield p + x`. -/
def yieldA (W : DWorld σ V L) (p : Str) (x : V) : Prog σ Str := .act (W.add p x) fun t => .yield t .done

/-- The header lines `yield f'{p}{file}{date}{lineterm}{reset}'`. -/
def headM (W : DWorld σ V L) (p : Str) (file : V) (date : Str) (lt : V) (reset : Str) : Prog σ Str :=
  .act (W.format file) fun f => .act (W.format lt) fun l => .yield (p ++ f ++ date ++ l ++ reset) .done

/-- The body of the `for group`, `Lib/difflib.py:1161-1176`. -/
def hunkUM (W : DWorld σ V L) (t : Theme) (a b lt : V) (g : List Op) : Prog σ Str :=
  let first := g.headD (.equal, 0, 0, 0, 0)
  let last := g.getLastD (.equal, 0, 0, 0, 0)
  yieldF W (t.hunk ++ toStr "@@ -" ++ fmtRangeU first.2.1 last.2.2.1 ++ toStr " +" ++ fmtRangeU first.2.2.2.1 last.2.2.2.2 ++
    toStr " @@") lt t.reset ++
  Prog.each g fun (tag, i1, i2, j1, j2) =>
    if tag = .equal then Prog.each (sliceL (W.elems a) i1 i2) fun x => yieldF W (t.context ++ [32]) (W.line x) t.reset
    else
      (if tag = .replace ∨ tag = .delete then Prog.each (sliceL (W.elems a) i1 i2) fun x => yieldF W (t.removed ++ [45]) (W.line x) t.reset
        else .done) ++
      (if tag = .replace ∨ tag = .insert then Prog.each (sliceL (W.elems b) j1 j2) fun x => yieldF W (t.added ++ [43]) (W.line x) t.reset
        else .done)

/-- The `for group` with its `started`, `Lib/difflib.py:1152-1176`. -/
def loopM (head : Prog σ Str) (hunk : List Op → Prog σ Str) : Bool → List (List Op) → Prog σ Str
  | _, [] => .done
  | started, g :: r => (if started then .done else head) ++ hunk g ++ loopM head hunk true r

/-- `unified_diff`, `Lib/difflib.py:1101-1176`. The call makes the generator and runs nothing. -/
def unifiedM (W : DWorld σ V L) (a b : V) (x : DArgs V) (color : Option V) : Prog σ Str :=
  let ff := x.fromfile.getD (W.lit [])
  let tf := x.tofile.getD (W.lit [])
  let fd := x.fromfiledate.getD (W.lit [])
  let td := x.tofiledate.getD (W.lit [])
  let lt := x.lineterm.getD (W.lit [10])
  .act (themeM W color) fun t => .act (checkTypesM W a b [ff, tf, fd, td, lt]) fun _ =>
    match groupsM W a b (x.n.getD 3) with
    | .error e => .fail e
    | .ok gs => loopM (.act (dateM W fd) fun fromdate => .act (dateM W td) fun todate =>
        headM W (t.header ++ toStr "--- ") ff fromdate lt t.reset ++ headM W (t.header ++ toStr "+++ ") tf todate lt t.reset)
        (hunkUM W t a b lt) false gs

/-- The body of the `for group` of `context_diff`, `Lib/difflib.py:1250-1269`. -/
def hunkCM (W : DWorld σ V L) (a b lt : V) (g : List Op) : Prog σ Str :=
  let first := g.headD (.equal, 0, 0, 0, 0)
  let last := g.getLastD (.equal, 0, 0, 0, 0)
  yieldA W (toStr "***************") lt ++
  yieldF W (toStr "*** " ++ fmtRangeC first.2.1 last.2.2.1 ++ toStr " ****") lt [] ++
  (if g.any (fun o => o.1 = .replace ∨ o.1 = .delete) then
    Prog.each g fun (tag, i1, i2, _, _) =>
      if tag ≠ .insert then Prog.each (sliceL (W.elems a) i1 i2) fun x => yieldA W (prefixC tag) (W.line x) else .done
    else .done) ++
  yieldF W (toStr "--- " ++ fmtRangeC first.2.2.2.1 last.2.2.2.2 ++ toStr " ----") lt [] ++
  (if g.any (fun o => o.1 = .replace ∨ o.1 = .insert) then
    Prog.each g fun (tag, _, _, j1, j2) =>
      if tag ≠ .delete then Prog.each (sliceL (W.elems b) j1 j2) fun x => yieldA W (prefixC tag) (W.line x) else .done
    else .done)

/-- `context_diff`, `Lib/difflib.py:1195-1269`. -/
def contextM (W : DWorld σ V L) (a b : V) (x : DArgs V) : Prog σ Str :=
  let ff := x.fromfile.getD (W.lit [])
  let tf := x.tofile.getD (W.lit [])
  let fd := x.fromfiledate.getD (W.lit [])
  let td := x.tofiledate.getD (W.lit [])
  let lt := x.lineterm.getD (W.lit [10])
  .act (checkTypesM W a b [ff, tf, fd, td, lt]) fun _ =>
    match groupsM W a b (x.n.getD 3) with
    | .error e => .fail e
    | .ok gs => loopM (.act (dateM W fd) fun fromdate => .act (dateM W td) fun todate =>
        headM W (toStr "*** ") ff fromdate lt [] ++ headM W (toStr "--- ") tf todate lt []) (hunkCM W a b lt) false gs

/-! ### The statements -/

/-- A line of a diff: `f'{p}{x}{q}'`, or `p + x`. -/
inductive Piece (V : Type) where
  | fmt (p : Str) (x : V) (q : Str)
  | add (p : Str) (x : V)

def Piece.gen (W : DWorld σ V L) : Piece V → Prog σ Str
  | .fmt p x q => yieldF W p x q
  | .add p x => yieldA W p x

/-- The line numbers of a side of a group: where its first opcode starts and its last one ends. -/
def spanA (g : List Op) : Nat × Nat := ((g.head?.map (·.2.1)).getD 0, (g.getLast?.map (·.2.2.1)).getD 0)
def spanB (g : List Op) : Nat × Nat := ((g.head?.map (·.2.2.2.1)).getD 0, (g.getLast?.map (·.2.2.2.2)).getD 0)

/-- The lines of one opcode in a unified diff: those of `a` with ' ' when it is equal; else those of `a` with '-', which an
insert has none of, and then those of `b` with '+', which a delete has none of. -/
def linesU (W : DWorld σ V L) (t : Theme) (a b : V) : Op → List (Piece V)
  | (.equal, i1, i2, _, _) => (sliceL (W.elems a) i1 i2).map fun x => .fmt (t.context ++ toStr " ") (W.line x) t.reset
  | (.delete, i1, i2, _, _) => (sliceL (W.elems a) i1 i2).map fun x => .fmt (t.removed ++ toStr "-") (W.line x) t.reset
  | (.insert, _, _, j1, j2) => (sliceL (W.elems b) j1 j2).map fun x => .fmt (t.added ++ toStr "+") (W.line x) t.reset
  | (.replace, i1, i2, j1, j2) => ((sliceL (W.elems a) i1 i2).map fun x => .fmt (t.removed ++ toStr "-") (W.line x) t.reset) ++
      (sliceL (W.elems b) j1 j2).map fun x => .fmt (t.added ++ toStr "+") (W.line x) t.reset

def piecesU (W : DWorld σ V L) (t : Theme) (a b lt : V) (g : List Op) : List (Piece V) :=
  .fmt (t.hunk ++ toStr "@@ -" ++ fmtRangeU (spanA g).1 (spanA g).2 ++ toStr " +" ++ fmtRangeU (spanB g).1 (spanB g).2 ++ toStr " @@")
    lt t.reset :: g.flatMap (linesU W t a b)

/-- A side of a group of a context diff: nothing when no opcode changes it, else the lines of all its opcodes but `skip`. -/
def sideP (W : DWorld σ V L) (skip : Tag) (side : Op → List L) (g : List Op) : List (Piece V) :=
  if g.all (fun o => o.1 = .equal ∨ o.1 = skip) then []
  else (g.filter (·.1 ≠ skip)).flatMap fun o => (side o).map fun x => .add (prefixC o.1) (W.line x)

def piecesC (W : DWorld σ V L) (a b lt : V) (g : List Op) : List (Piece V) :=
  [.add (toStr "***************") lt, .fmt (toStr "*** " ++ fmtRangeC (spanA g).1 (spanA g).2 ++ toStr " ****") lt []] ++
  sideP W .insert (fun o => sliceL (W.elems a) o.2.1 o.2.2.1) g ++
  [.fmt (toStr "--- " ++ fmtRangeC (spanB g).1 (spanB g).2 ++ toStr " ----") lt []] ++
  sideP W .delete (fun o => sliceL (W.elems b) o.2.2.2.1 o.2.2.2.2) g

/-- A diff after its checks: the exception of the matcher; nothing when there is no group; else the two dates, the two header
lines `m1` and `m2`, and the lines of every group. -/
def whole (W : DWorld σ V L) (a b : V) (x : DArgs V) (m1 m2 reset : Str) (lines : List Op → List (Piece V)) : Prog σ Str :=
  match groupsM W a b (x.n.getD 3) with
  | .error e => .fail e
  | .ok [] => .done
  | .ok gs =>
    .act (dateM W (x.fromfiledate.getD (W.lit []))) fun d1 => .act (dateM W (x.tofiledate.getD (W.lit []))) fun d2 =>
      headM W m1 (x.fromfile.getD (W.lit [])) d1 (x.lineterm.getD (W.lit [10])) reset ++
      headM W m2 (x.tofile.getD (W.lit [])) d2 (x.lineterm.getD (W.lit [10])) reset ++
      Prog.each (gs.flatMap lines) (Piece.gen W)

/-- `_check_types(a, b, fromfile, tofile, fromfiledate, tofiledate, lineterm)`. -/
def checkArgsM (W : DWorld σ V L) (a b : V) (x : DArgs V) : EM σ Unit :=
  checkTypesM W a b [x.fromfile.getD (W.lit []), x.tofile.getD (W.lit []), x.fromfiledate.getD (W.lit []), x.tofiledate.getD (W.lit []),
    x.lineterm.getD (W.lit [10])]

/-- `f` is `unified_diff`, by what each `next()` does. The first one takes the theme (`can_colorize` is asked only when `color` is
true), runs `_check_types` and the matcher, and goes on to the first line. Each object is formatted when its line comes. -/
def UnifiedIs (f : ∀ {σ V L : Type}, DWorld σ V L → V → V → DArgs V → Option V → Prog σ Str) : Prop :=
  ∀ (σ V L : Type) (W : DWorld σ V L) (a b : V) (x : DArgs V) (color : Option V) (k : Nat) (s : σ),
    (f W a b x color).runs k s = (Prog.act (match color with | none => pure false | some c => W.truth c) fun c =>
      Prog.act (if c then W.canColorize else pure false) fun c => Prog.act (W.theme c) fun t => Prog.act (checkArgsM W a b x) fun _ =>
        whole W a b x (t.header ++ toStr "--- ") (t.header ++ toStr "+++ ") t.reset
          (piecesU W t a b (x.lineterm.getD (W.lit [10])))).runs k s

/-- `f` is `context_diff`, by what each `next()` does. -/
def ContextIs (f : ∀ {σ V L : Type}, DWorld σ V L → V → V → DArgs V → Prog σ Str) : Prop :=
  ∀ (σ V L : Type) (W : DWorld σ V L) (a b : V) (x : DArgs V) (k : Nat) (s : σ),
    (f W a b x).runs k s = (Prog.act (checkArgsM W a b x) fun _ =>
      whole W a b x (toStr "*** ") (toStr "--- ") [] (piecesC W a b (x.lineterm.getD (W.lit [10])))).runs k s

/-! ### The proofs -/

theorem act_bind {β γ δ : Type} (m : EM σ γ) (f : γ → EM σ δ) (k : δ → Prog σ β) (s : σ) (n : Nat) :
    (Prog.act (m >>= f) k).runs n s = (Prog.act m fun x => Prog.act (f x) k).runs n s := by
  cases n with
  | zero => rfl
  | succ n =>
    simp only [Prog.runs, Prog.act, Prog.next, bind_run]
    rcases h : m s with ⟨r, s'⟩
    cases r <;> rfl

theorem act_congr {β γ : Type} (m : EM σ γ) (k k' : γ → Prog σ β) (h : ∀ x n s, (k x).runs n s = (k' x).runs n s) (n : Nat) (s : σ) :
    (Prog.act m k).runs n s = (Prog.act m k').runs n s := by
  cases n with
  | zero => rfl
  | succ n =>
    simp only [Prog.runs, Prog.act, Prog.next]
    rcases hm : m s with ⟨r, s'⟩
    cases r with
    | error e => rfl
    | ok x =>
      have := h x (n + 1) s'
      simp only [Prog.runs] at this
      exact this

theorem each_map {β γ δ : Type} (l : List γ) (f : γ → δ) (h : δ → Prog σ β) : Prog.each (l.map f) h = Prog.each l fun x => h (f x) := by
  simp only [Prog.each, List.foldr_map]

theorem loop_true (head : Prog σ Str) (hunk : List Op → Prog σ Str) : ∀ gs, loopM head hunk true gs = Prog.each gs hunk := by
  intro gs
  induction gs with
  | nil => rfl
  | cons g r ih => simp only [loopM, ite_true, Prog.done_append, ih]; rfl

theorem loop_false (head : Prog σ Str) (hunk : List Op → Prog σ Str) (g : List Op) (r : List (List Op)) :
    loopM head hunk false (g :: r) = head ++ Prog.each (g :: r) hunk := by
  simp only [loopM, Bool.false_eq_true, ite_false, loop_true, Prog.append_assoc]
  rfl

theorem each_congr {β γ : Type} (l : List γ) (f g : γ → Prog σ β) (h : ∀ x, f x = g x) : Prog.each l f = Prog.each l g := by
  rw [funext h]

theorem each_cons {β γ : Type} (x : γ) (l : List γ) (f : γ → Prog σ β) : Prog.each (x :: l) f = f x ++ Prog.each l f := rfl
theorem each_nil {β γ : Type} (f : γ → Prog σ β) : Prog.each [] f = .done := rfl

theorem headD_span (g : List Op) : (g.headD (.equal, 0, 0, 0, 0)).2.1 = (spanA g).1 ∧ (g.getLastD (.equal, 0, 0, 0, 0)).2.2.1 = (spanA g).2 ∧
    (g.headD (.equal, 0, 0, 0, 0)).2.2.2.1 = (spanB g).1 ∧ (g.getLastD (.equal, 0, 0, 0, 0)).2.2.2.2 = (spanB g).2 := by
  cases g with
  | nil => exact ⟨rfl, rfl, rfl, rfl⟩
  | cons x r =>
    simp only [spanA, spanB, List.getLastD_eq_getLast?, List.getLast?_cons, List.headD_cons, List.head?_cons, Option.map_some,
      Option.getD_some, and_self]

theorem hunkU_eq (W : DWorld σ V L) (t : Theme) (a b lt : V) (g : List Op) :
    hunkUM W t a b lt g = Prog.each (piecesU W t a b lt g) (Piece.gen W) := by
  obtain ⟨h1, h2, h3, h4⟩ := headD_span g
  simp only [hunkUM, piecesU, each_cons, h1, h2, h3, h4]
  congr 1
  rw [← Prog.each_each]
  apply each_congr
  rintro ⟨tag, i1, i2, j1, j2⟩
  cases tag <;> simp [linesU, each_map, Prog.each_append, Prog.append_done, Prog.done_append, Piece.gen, toStr]

theorem side_eq (W : DWorld σ V L) (skip : Tag) (side : Op → List L) (P : Op → Bool) (hP : ∀ o : Op, P o = !(decide (o.1 = .equal ∨ o.1 = skip)))
    (g : List Op) : (if g.any P then Prog.each g fun o => if o.1 ≠ skip then Prog.each (side o) fun x => yieldA W (prefixC o.1) (W.line x) else .done
      else .done) = Prog.each (sideP W skip side g) (Piece.gen W) := by
  have h1 : g.any P = !g.all (fun o => decide (o.1 = .equal ∨ o.1 = skip)) := by
    rw [List.not_all_eq_any_not]
    congr 1
    funext o
    exact hP o
  simp only [sideP, h1]
  cases g.all fun o => decide (o.1 = .equal ∨ o.1 = skip) with
  | true => rfl
  | false =>
    simp only [Bool.not_false, ite_true, Bool.false_eq_true, ite_false]
    clear h1
    induction g with
    | nil => rfl
    | cons o r ih =>
      rw [each_cons, ih, List.filter_cons]
      by_cases ho : o.1 = skip
      · simp [ho, Prog.done_append]
      · simp only [ho, ne_eq, not_false_eq_true, ite_true, decide_true, List.flatMap_cons, Prog.each_append, each_map]
        rfl

theorem hunkC_eq (W : DWorld σ V L) (a b lt : V) (g : List Op) : hunkCM W a b lt g = Prog.each (piecesC W a b lt g) (Piece.gen W) := by
  obtain ⟨h1, h2, h3, h4⟩ := headD_span g
  have s1 := side_eq W .insert (fun o => sliceL (W.elems a) o.2.1 o.2.2.1) (fun o => decide (o.1 = .replace ∨ o.1 = .delete))
    (by rintro ⟨t, _⟩; cases t <;> rfl) g
  have s2 := side_eq W .delete (fun o => sliceL (W.elems b) o.2.2.2.1 o.2.2.2.2) (fun o => decide (o.1 = .replace ∨ o.1 = .insert))
    (by rintro ⟨t, _⟩; cases t <;> rfl) g
  simp only [hunkCM, piecesC, h1, h2, h3, h4, Prog.each_append, ← s1, ← s2, each_cons, each_nil, Prog.append_done]
  rfl

theorem whole_eq (W : DWorld σ V L) (a b : V) (x : DArgs V) (m1 m2 reset : Str) (hunk : List Op → Prog σ Str) (lines : List Op → List (Piece V))
    (h : ∀ g, hunk g = Prog.each (lines g) (Piece.gen W)) :
    (match groupsM W a b (x.n.getD 3) with
      | .error e => .fail e
      | .ok gs => loopM (.act (dateM W (x.fromfiledate.getD (W.lit []))) fun fromdate => .act (dateM W (x.tofiledate.getD (W.lit []))) fun todate =>
          headM W m1 (x.fromfile.getD (W.lit [])) fromdate (x.lineterm.getD (W.lit [10])) reset ++
          headM W m2 (x.tofile.getD (W.lit [])) todate (x.lineterm.getD (W.lit [10])) reset) hunk false gs : Prog σ Str) =
      whole W a b x m1 m2 reset lines := by
  unfold whole
  cases groupsM W a b (x.n.getD 3) with
  | error e => rfl
  | ok gs =>
    cases gs with
    | nil => rfl
    | cons g r =>
      simp only [loop_false, Prog.act_append, Prog.append_assoc]
      rw [each_congr _ _ _ h, Prog.each_each]

theorem themeM_eq (W : DWorld σ V L) (color : Option V) : themeM W color =
    (match color with | none => pure false | some c => W.truth c) >>= fun c =>
      (if c then W.canColorize else pure false) >>= fun c => W.theme c := by
  funext s
  cases color with
  | none => rfl
  | some c =>
    simp only [themeM, bind_run]
    rcases W.truth c s with ⟨r, s⟩
    cases r with
    | error e => rfl
    | ok b =>
      cases b with
      | false => rfl
      | true =>
        simp only [ite_true, bind_run]
        rcases W.canColorize s with ⟨r, s⟩
        cases r with
        | error e => rfl
        | ok b => cases b <;> rfl

def UnifiedBody : Prop := UnifiedIs unifiedM
theorem unifiedBody_proven : UnifiedBody := by
  intro σ V L W a b x color k s
  simp only [unifiedM, themeM_eq]
  rw [act_bind]
  refine act_congr _ _ _ (fun c n s => ?_) k s
  rw [act_bind]
  refine act_congr _ _ _ (fun c n s => ?_) n s
  refine act_congr _ _ _ (fun t n s => ?_) n s
  refine act_congr _ _ _ (fun _ n s => ?_) n s
  rw [whole_eq W a b x _ _ _ _ _ (hunkU_eq W t a b _)]

theorem unified_unique {f : ∀ {σ V L : Type}, DWorld σ V L → V → V → DArgs V → Option V → Prog σ Str} (h : UnifiedIs f) (W : DWorld σ V L)
    (a b : V) (x : DArgs V) (color : Option V) (k : Nat) (s : σ) : (f W a b x color).runs k s = (unifiedM W a b x color).runs k s :=
  (h σ V L W a b x color k s).trans (unifiedBody_proven σ V L W a b x color k s).symm

def ContextBody : Prop := ContextIs contextM
theorem contextBody_proven : ContextBody := by
  intro σ V L W a b x k s
  refine act_congr _ _ _ (fun _ n s => ?_) k s
  rw [whole_eq W a b x _ _ _ _ _ (hunkC_eq W a b _)]

theorem context_unique {f : ∀ {σ V L : Type}, DWorld σ V L → V → V → DArgs V → Prog σ Str} (h : ContextIs f) (W : DWorld σ V L)
    (a b : V) (x : DArgs V) (k : Nat) (s : σ) : (f W a b x).runs k s = (contextM W a b x).runs k s :=
  (h σ V L W a b x k s).trans (contextBody_proven σ V L W a b x k s).symm

end PyLean.TextLibs.Difflib
