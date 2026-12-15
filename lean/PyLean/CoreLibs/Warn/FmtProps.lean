import PyLean.CoreLibs.Warn.Fmt

/-!
Properties of `WarningMessage`, `_formatwarnmsg_impl`, `formatwarning`, `showwarning` and
`_GlobalContext.__init__` (Lib/_py_warnings.py, CPython 3.15.2), for every environment.
-/

namespace PyLean.CoreLibs.Warn.Fmt

open PyLean PyLean.CoreLibs.Warn

/-! ## `WarningMessage.__init__` -/

/-- `WarningMessage(message, category, filename, lineno, file, line, source, module)` stores the
eight arguments unchanged and sets `_category_name` to `category.__name__` when `bool(category)`
is true and to `None` when it is false (a class whose metaclass makes it false gets `None`, not
its name); an exception from `bool(category)` or from `category.__name__` propagates. -/
def WmInitSpec : Prop :=
  ∀ (E : OEnv) (message category filename lineno file line source module : O),
    let mk := fun (cn : O) => ({ message, category, filename, lineno, file, line, source, module,
                                 catName := cn } : WM)
    (∀ e, truthO E category = .error e →
      wmInit E message category filename lineno file line source module = .error e) ∧
    (truthO E category = .ok false →
      wmInit E message category filename lineno file line source module = .ok (mk .none)) ∧
    (truthO E category = .ok true →
      wmInit E message category filename lineno file line source module = (nameO E category).map mk)

theorem wmInit_proven : WmInitSpec := by
  intro E message category filename lineno file line source module
  refine ⟨fun e h => ?_, fun h => ?_, fun h => ?_⟩ <;>
    simp [wmInit, h, bind, Except.bind, pure, Except.pure, Except.map] <;>
    cases nameO E category <;> rfl

/-! ## `WarningMessage.__str__` and `__repr__` -/

/-- The text of `__str__` from its six converted fields. -/
def strText (a b c d e f : String) : String :=
  "{message : " ++ a ++ ", category : " ++ b ++ ", module : " ++ c ++ ", filename : " ++ d ++
    ", lineno : " ++ e ++ ", line : " ++ f ++ "}"

/-- `str(WarningMessage)`: the `repr` of `message`, of `_category_name` (not of `category`), of
`module`, of `filename`, the `str` of `lineno`, and the `repr` of `line`, in that order, the first
conversion that raises propagating; `__repr__` is `<WarningMessage ...>` around it (for a subclass,
its `__qualname__` around its own `str`), and propagates its exception. -/
def WmStrSpec : Prop :=
  (∀ (E : OEnv) (m : WM),
    wmStr E m =
      ([reprO E m.message, reprO E m.catName, reprO E m.module, reprO E m.filename, strO E m.lineno,
        reprO E m.line].mapM id).map fun l => match l with
        | [a, b, c, d, e, f] => strText a b c d e f
        | _ => "") ∧
  (∀ (q : String) (s : Py String), wmRepr q s = s.map fun x => "<" ++ q ++ " " ++ x ++ ">")

theorem wmStr_proven : WmStrSpec := by
  refine ⟨fun E m => ?_, fun q s => ?_⟩
  · simp only [wmStr, List.mapM_cons, List.mapM_nil, id, bind, Except.bind, pure, Except.pure, Except.map]
    cases reprO E m.message <;> simp only
    cases reprO E m.catName <;> simp only
    cases reprO E m.module <;> simp only
    cases reprO E m.filename <;> simp only
    cases strO E m.lineno <;> simp only
    cases reprO E m.line <;> simp [strText]
  · cases s <;> rfl

/-- `__repr__` of a `WarningMessage` (not a subclass): exactly `<WarningMessage ` + `str()` + `>`,
which when it succeeds starts `<WarningMessage {message : `. -/
def WmReprSpec : Prop :=
  ∀ (E : OEnv) (m : WM) (r : String),
    wmRepr "WarningMessage" (wmStr E m) = .ok r ↔
      ∃ s, wmStr E m = .ok s ∧ r = "<WarningMessage " ++ s ++ ">"

theorem wmRepr_proven : WmReprSpec := by
  intro E m r
  cases h : wmStr E m with
  | error e => simp [wmRepr, bind, Except.bind]
  | ok s =>
    simp only [wmRepr, bind, Except.bind, pure, Except.pure, Except.ok.injEq]
    constructor
    · intro h'; exact ⟨s, rfl, h'.symm⟩
    · rintro ⟨s', h1, h2⟩; cases h1; exact h2.symm

/-! ## `_formatwarnmsg_impl` -/

/-- `if line: line = line.strip(); prefix + "%s\n" % line`, else nothing. -/
def lineTxt (E : OEnv) (pfx : String) (l : O) : Py String :=
  match truthO E l with
  | .error e => .error e
  | .ok false => .ok ""
  | .ok true => (stripO E l).bind fun l' => (strO E l').map fun t => pfx ++ t ++ "\n"

/-- The source line `_formatwarnmsg_impl` shows under the header: `msg.line` when it is not
`None`; else `linecache.getline(msg.filename, msg.lineno)`, or `None` when importing `linecache`
or the call raised an `Exception` (another `BaseException` propagates). -/
def srcLine (F : FEnv) (m : WM) : Py O :=
  if m.line = .none then
    match F.lcImport with
    | .error e => if isA F.H e "Exception" then .ok .none else .error e
    | .ok () => match F.getline m.filename m.lineno with
      | .ok l => .ok l
      | .error e => if isA F.H e "Exception" then .ok .none else .error e
  else .ok m.line

/-- The line a traceback frame shows: none at all when `msg.line` was given (reading the unbound
local `linecache` raises `UnboundLocalError`, which the `except Exception` takes) or when
`linecache` was unusable for the header; else `linecache.getline(frame.filename, frame.lineno)`,
`None` when that raises an `Exception`. -/
def frameLine (F : FEnv) (m : WM) (fr : O × O) : Py O :=
  if m.line ≠ .none then .ok .none
  else match F.lcImport, F.getline m.filename m.lineno with
    | .ok (), .ok _ => match F.getline fr.1 fr.2 with
      | .ok l => .ok l
      | .error e => if isA F.H e "Exception" then .ok .none else .error e
    | _, _ => .ok .none

/-- The rows of one traceback frame. -/
def frameTxt (F : FEnv) (m : WM) (fr : O × O) : Py String :=
  (strO F.E fr.1).bind fun x => (strO F.E fr.2).bind fun y =>
    ((frameLine F m fr).bind (lineTxt F.E "    ")).map fun t =>
      "  File \"" ++ x ++ "\", lineno " ++ y ++ "\n" ++ t

/-- `(suggest_tracemalloc, tb)`: `(False, None)` when importing `tracemalloc`, `is_tracing()` or
`get_object_traceback(source)` raised an `Exception` (another `BaseException` propagates). -/
def tmState (F : FEnv) (src : O) : Py (Bool × Option (List (O × O))) :=
  match F.tmImport with
  | .error e => if isA F.H e "Exception" then .ok (false, none) else .error e
  | .ok () => match F.isTracing with
    | .error e => if isA F.H e "Exception" then .ok (false, none) else .error e
    | .ok t => match F.getTb src with
      | .error e => if isA F.H e "Exception" then .ok (false, none) else .error e
      | .ok tb => .ok (!t, tb)

def catAll : List String → String
  | [] => ""
  | r :: rs => r ++ catAll rs

/-- The text `_formatwarnmsg_impl` returns, stated part by part: the header
`{filename}:{lineno}: {category.__name__}: {message}\n` (fields formatted in that order), the
source line, and for a `source` object either the allocation traceback (one block per frame) or,
when `tracemalloc` is not tracing, the hint to enable it. -/
def implSpec (F : FEnv) (m : WM) : Py String := do
  let c ← nameO F.E m.category
  let parts ← [fmtO F.E m.filename, fmtO F.E m.lineno, fmtO F.E c, fmtO F.E m.message].mapM id
  let hdr := match parts with
    | [a, b, cs, d] => a ++ ":" ++ b ++ ": " ++ cs ++ ": " ++ d ++ "\n"
    | _ => ""
  let lt ← (srcLine F m).bind (lineTxt F.E "  ")
  if m.source = .none then return hdr ++ lt
  let (sugg, tb) ← tmState F m.source
  match tb with
  | some frs =>
    let rows ← frs.mapM (frameTxt F m)
    return hdr ++ lt ++ "Object allocated at (most recent call last):\n" ++ catAll rows
  | none =>
    if sugg then
      let c' ← fmtO F.E c
      return hdr ++ lt ++ c' ++ ": Enable tracemalloc to get the object allocation traceback\n"
    else return hdr ++ lt

def EndsNL (s : String) : Prop := ∃ p, s = p ++ "\n"

/-- `_formatwarnmsg_impl(msg)` is `implSpec` for every message and environment whose exception
classes are CPython's builtin hierarchy (`HierOk`, a type invariant: `UnboundLocalError` is an
`Exception`); and, as the documentation of `formatwarning` says, the text it returns ends in a
newline. -/
def FormatImplSpec : Prop :=
  ∀ (F : FEnv) (m : WM), HierOk F.H →
    formatImpl F m = implSpec F m ∧ ∀ s, formatImpl F m = .ok s → EndsNL s

theorem bind_ok_inv {α β : Type} {x : Py α} {f : α → Py β} {v : β} (h : x.bind f = .ok v) :
    ∃ a, x = .ok a ∧ f a = .ok v := by
  cases x with
  | error e => simp [Except.bind] at h
  | ok a => exact ⟨a, rfl, h⟩

theorem map_ok_inv {α β : Type} {x : Py α} {f : α → β} {v : β} (h : x.map f = .ok v) :
    ∃ a, x = .ok a ∧ f a = v := by
  cases x with
  | error e => simp [Except.map] at h
  | ok a => simp [Except.map] at h; exact ⟨a, rfl, h⟩

theorem addLine_eq (E : OEnv) (pfx s : String) (l : O) :
    addLine E pfx s l = (lineTxt E pfx l).map (s ++ ·) := by
  unfold addLine lineTxt
  cases h1 : truthO E l with
  | error e => rfl
  | ok b =>
    cases b with
    | false => simp [bind, Except.bind, pure, Except.pure, Except.map]
    | true =>
      simp only [bind, Except.bind, ite_true, pure, Except.pure]
      cases h2 : stripO E l with
      | error e => rfl
      | ok l' => cases h3 : strO E l' <;> simp [h3, Except.map, String.append_assoc]

/-- The local `linecache` after the header line. -/
def lcOf (F : FEnv) (m : WM) : LC :=
  if m.line ≠ .none then .unbound
  else match F.lcImport, F.getline m.filename m.lineno with
    | .ok (), .ok _ => .mod
    | _, _ => .none

theorem unbound_caught (H : Hier) (h : HierOk H) : isA H unboundLC "Exception" = true := by
  unfold isA unboundLC; rw [h _ _ (by decide)]; decide

theorem frameLineM_eq (F : FEnv) (m : WM) (hH : HierOk F.H) (fr : O × O) :
    frameLineM F (lcOf F m) fr = frameLine F m fr := by
  unfold frameLineM lcOf frameLine
  by_cases hm : m.line = .none
  · simp only [hm, ne_eq, not_true_eq_false, ite_false]
    cases F.lcImport <;> cases F.getline m.filename m.lineno <;> simp [tryExc] <;>
      cases F.getline fr.1 fr.2 <;> rfl
  · simp [hm, tryExc, unbound_caught F.H hH]

theorem tbFrame_eq (F : FEnv) (m : WM) (hH : HierOk F.H) (s : String) (fr : O × O) :
    tbFrame F (lcOf F m) s fr = (frameTxt F m fr).map (s ++ ·) := by
  unfold tbFrame frameTxt
  rw [frameLineM_eq F m hH]
  cases h1 : strO F.E fr.1 with
  | error e => rfl
  | ok x =>
    cases h2 : strO F.E fr.2 with
    | error e => rfl
    | ok y =>
      simp only [bind, Except.bind]
      cases h3 : frameLine F m fr with
      | error e => rfl
      | ok l =>
        simp only [addLine_eq]
        cases h4 : lineTxt F.E "    " l <;> simp [Except.map, String.append_assoc]

theorem tbLoop_eq (F : FEnv) (m : WM) (hH : HierOk F.H) :
    ∀ (frs : List (O × O)) (s : String),
      tbLoop F (lcOf F m) s frs = (frs.mapM (frameTxt F m)).map (fun rows => s ++ catAll rows)
  | [], s => by simp [tbLoop, catAll, pure, Except.pure, Except.map]
  | fr :: frs, s => by
    simp only [tbLoop, tbFrame_eq F m hH, List.mapM_cons]
    cases h1 : frameTxt F m fr with
    | error e => rfl
    | ok t =>
      simp only [Except.map, bind, Except.bind]
      rw [tbLoop_eq F m hH frs]
      cases h2 : List.mapM (frameTxt F m) frs <;>
        simp [pure, Except.pure, Except.map, catAll, String.append_assoc]

theorem endsNL_append (a b : String) (h : EndsNL b) : EndsNL (a ++ b) := by
  obtain ⟨p, rfl⟩ := h; exact ⟨a ++ p, by simp [String.append_assoc]⟩

theorem lineTxt_ends (E : OEnv) (pfx : String) (l : O) (t : String) (h : lineTxt E pfx l = .ok t) :
    t = "" ∨ EndsNL t := by
  unfold lineTxt at h
  cases hb : truthO E l with
  | error e => simp [hb] at h
  | ok b =>
    cases b with
    | false => simp [hb] at h; exact .inl h
    | true =>
      simp only [hb] at h
      obtain ⟨l', _, h⟩ := bind_ok_inv h
      obtain ⟨u, _, h⟩ := map_ok_inv h
      exact .inr ⟨pfx ++ u, by rw [← h]⟩

theorem endsNL_lt (h : String) (hh : EndsNL h) (t : String) (ht : t = "" ∨ EndsNL t) : EndsNL (h ++ t) := by
  rcases ht with rfl | ht
  · simpa using hh
  · exact endsNL_append _ _ ht

theorem frameTxt_ends (F : FEnv) (m : WM) (fr : O × O) (t : String) (h : frameTxt F m fr = .ok t) :
    EndsNL t := by
  unfold frameTxt at h
  obtain ⟨x, _, h⟩ := bind_ok_inv h
  obtain ⟨y, _, h⟩ := bind_ok_inv h
  obtain ⟨u, hu, h⟩ := map_ok_inv h
  obtain ⟨l, _, hu⟩ := bind_ok_inv hu
  rw [← h]
  exact endsNL_lt _ ⟨"  File \"" ++ x ++ "\", lineno " ++ y, by simp [String.append_assoc]⟩ u
    (lineTxt_ends _ _ _ _ hu)

theorem catAll_ends (F : FEnv) (m : WM) :
    ∀ (frs : List (O × O)) (rows : List String) (s : String), EndsNL s →
      frs.mapM (frameTxt F m) = .ok rows → EndsNL (s ++ catAll rows)
  | [], rows, s, hs, h => by
    simp [pure, Except.pure] at h; subst h; simpa [catAll] using hs
  | fr :: frs, rows, s, hs, h => by
    simp only [List.mapM_cons, bind] at h
    obtain ⟨t, ht, h⟩ := bind_ok_inv h
    obtain ⟨rs, hr, h⟩ := bind_ok_inv h
    simp [pure, Except.pure] at h
    subst h
    have := catAll_ends F m frs rs (s ++ t) (endsNL_append _ _ (frameTxt_ends F m fr t ht)) hr
    simpa [catAll, String.append_assoc] using this

theorem lineStep_eq (F : FEnv) (m : WM) : lineStep F m = (srcLine F m).map (·, lcOf F m) := by
  unfold lineStep srcLine lcOf
  cases hl : m.line with
  | none =>
    simp only [ne_eq, not_true_eq_false, ite_false, ite_true]
    cases hi : F.lcImport with
    | error e => simp only [tryExc, Except.bind, Except.map]; split <;> rfl
    | ok u =>
      cases hg : F.getline m.filename m.lineno with
      | error e => simp only [tryExc, Except.bind, Except.map]; split <;> rfl
      | ok l => rfl
  | str _ => simp [Except.map]
  | int _ => simp [Except.map]
  | obj _ => simp [Except.map]

theorem tmStep_eq (F : FEnv) (src : O) : tmStep F src = tmState F src := by
  unfold tmStep tmState
  cases F.tmImport with
  | error e => rfl
  | ok u =>
    simp only [tryExc, bind, Except.bind, pure, Except.pure]
    cases F.isTracing with
    | error e => rfl
    | ok t => cases F.getTb src <;> rfl

theorem formatImpl_eq (F : FEnv) (m : WM) (hH : HierOk F.H) : formatImpl F m = implSpec F m := by
  unfold formatImpl implSpec
  rw [lineStep_eq, tmStep_eq]
  simp only [List.mapM_cons, List.mapM_nil, id, bind, Except.bind, pure, Except.pure, Except.map]
  cases nameO F.E m.category with
  | error e => rfl
  | ok c =>
  simp only
  cases fmtO F.E m.filename with
  | error e => rfl
  | ok a =>
  simp only
  cases fmtO F.E m.lineno with
  | error e => rfl
  | ok b =>
  simp only
  cases fmtO F.E c with
  | error e => rfl
  | ok cs =>
  simp only
  cases fmtO F.E m.message with
  | error e => rfl
  | ok d =>
  simp only
  cases srcLine F m with
  | error e => rfl
  | ok l =>
  simp only [addLine_eq, Except.map]
  cases lineTxt F.E "  " l with
  | error e => rfl
  | ok t =>
  simp only
  by_cases hs : m.source = .none
  · simp [hs, String.append_assoc]
  · simp only [hs, ite_false]
    cases tmState F m.source with
    | error e => rfl
    | ok st =>
    obtain ⟨sugg, tb⟩ := st
    simp only
    cases tb with
    | some frs =>
      simp only
      rw [tbLoop_eq F m hH]
      cases frs.mapM (frameTxt F m) <;> simp [Except.map, String.append_assoc]
    | none =>
      cases sugg with
      | false => simp [String.append_assoc]
      | true =>
        simp only [ite_true]

theorem implSpec_ends (F : FEnv) (m : WM) (s : String) (h : implSpec F m = .ok s) : EndsNL s := by
  unfold implSpec at h
  simp only [List.mapM_cons, List.mapM_nil, id, bind, Except.bind, pure, Except.pure] at h
  cases h1 : nameO F.E m.category with
  | error e => simp [h1] at h
  | ok c =>
  simp only [h1] at h
  cases h2 : fmtO F.E m.filename with
  | error e => simp [h2] at h
  | ok a =>
  simp only [h2] at h
  cases h3 : fmtO F.E m.lineno with
  | error e => simp [h3] at h
  | ok b =>
  simp only [h3] at h
  cases h4 : fmtO F.E c with
  | error e => simp [h4] at h
  | ok cs =>
  simp only [h4] at h
  cases h5 : fmtO F.E m.message with
  | error e => simp [h5] at h
  | ok d =>
  simp only [h5] at h
  have hh : EndsNL (a ++ ":" ++ b ++ ": " ++ cs ++ ": " ++ d ++ "\n") :=
    ⟨a ++ ":" ++ b ++ ": " ++ cs ++ ": " ++ d, rfl⟩
  cases h6 : srcLine F m with
  | error e => simp [h6] at h
  | ok l =>
  simp only [h6] at h
  cases h6' : lineTxt F.E "  " l with
  | error e => simp [h6'] at h
  | ok t =>
  simp only [h6'] at h
  have ht : t = "" ∨ EndsNL t := lineTxt_ends _ _ _ _ h6'
  have hht := endsNL_lt _ hh t ht
  by_cases hs : m.source = .none
  · simp only [hs, ite_true, Except.ok.injEq] at h; rw [← h]; exact hht
  · simp only [hs, ite_false] at h
    cases h7 : tmState F m.source with
    | error e => simp [h7] at h
    | ok st =>
    obtain ⟨sugg, tb⟩ := st
    simp only [h7] at h
    cases tb with
    | some frs =>
      simp only at h
      cases h8 : frs.mapM (frameTxt F m) with
      | error e => simp [h8] at h
      | ok rows =>
        simp only [h8, Except.ok.injEq] at h
        rw [← h]
        exact catAll_ends F m frs rows _ (endsNL_append _ _ ⟨"Object allocated at (most recent call last):", rfl⟩) h8
    | none =>
      cases sugg with
      | false => simp only [Bool.false_eq_true, ite_false, Except.ok.injEq] at h; rw [← h]; exact hht
      | true =>
        simp only [ite_true, Except.ok.injEq] at h
        rw [← h]
        exact endsNL_append _ _ ⟨": Enable tracemalloc to get the object allocation traceback", rfl⟩

theorem formatImpl_proven : FormatImplSpec := by
  intro F m hH
  refine ⟨formatImpl_eq F m hH, fun s h => ?_⟩
  rw [formatImpl_eq F m hH] at h
  exact implSpec_ends F m s h

/-! ## `formatwarning` -/

/-- `formatwarning(message, category, filename, lineno, line)`: `bool(category)` (and, when it is
true, `category.__name__`, as `WarningMessage` reads it) may raise; then the text is the header
`{filename}:{lineno}: {category.__name__}: {message}\n` and the source line (`line` when given,
else what `linecache.getline(filename, lineno)` returns), and nothing about `tracemalloc` (the
message has no `source`). As documented, the text ends in a newline. -/
def FormatwarningSpec : Prop :=
  ∀ (F : FEnv) (message category filename lineno line : O), HierOk F.H →
    formatwarning F message category filename lineno line =
      ((truthO F.E category).bind fun b => if b then (nameO F.E category).map fun _ => () else .ok ()).bind
        (fun _ => (nameO F.E category).bind fun c =>
          ([fmtO F.E filename, fmtO F.E lineno, fmtO F.E c, fmtO F.E message].mapM id).bind fun parts =>
            ((srcLine F { message, category, filename, lineno, file := .none, line, source := .none,
                          module := .none, catName := .none }).bind (lineTxt F.E "  ")).map fun t =>
              (match parts with
                | [a, b, cs, d] => a ++ ":" ++ b ++ ": " ++ cs ++ ": " ++ d ++ "\n"
                | _ => "") ++ t) ∧
    ∀ s, formatwarning F message category filename lineno line = .ok s → EndsNL s

theorem srcLine_cat (F : FEnv) (m : WM) (cn : O) : srcLine F { m with catName := cn } = srcLine F m := rfl

theorem formatwarning_proven : FormatwarningSpec := by
  intro F message category filename lineno line hH
  have heq : formatwarning F message category filename lineno line =
      (wmInit F.E message category filename lineno .none line).bind (implSpec F) := by
    unfold formatwarning
    simp only [bind]
    cases wmInit F.E message category filename lineno .none line with
    | error e => rfl
    | ok m => exact formatImpl_eq F m hH
  refine ⟨?_, fun s h => ?_⟩
  · rw [heq]
    unfold wmInit implSpec
    cases ht : truthO F.E category with
    | error e => simp [ht, bind, Except.bind]
    | ok b =>
      cases hn : nameO F.E category with
      | error e => cases b <;> simp [ht, hn, bind, Except.bind, pure, Except.pure, Except.map]
      | ok c =>
        have hs : ∀ cn, srcLine F ⟨message, category, filename, lineno, .none, line, .none, .none, cn⟩ =
            srcLine F ⟨message, category, filename, lineno, .none, line, .none, .none, .none⟩ := fun _ => rfl
        cases b <;>
        cases h1 : fmtO F.E filename <;> cases h2 : fmtO F.E lineno <;> cases h3 : fmtO F.E c <;>
        cases h4 : fmtO F.E message <;>
        simp [ht, hn, h1, h2, h3, h4, bind, Except.bind, pure, Except.pure, Except.map, List.mapM_cons,
          hs] <;>
        (generalize srcLine F _ = X; cases X <;> (try simp) <;>
          (generalize lineTxt F.E "  " _ = Y; cases Y <;> (try simp)))
  · rw [heq] at h
    obtain ⟨m, _, hm⟩ := bind_ok_inv h
    exact implSpec_ends F m s hm

/-! ## `showwarning` and `_GlobalContext.__init__` -/

/-- What showing does when the context does not record: the target is `file`, or `sys.stderr`
for `file=None` (the warning is lost when that is `None`); the text is exactly what
`formatwarning(message, category, filename, lineno, line)` returns; it is written with
`target.write(text)`, an `OSError` from the write being swallowed and any other exception
propagating. -/
def writeSpec (S : SEnv) (message category filename lineno file line : O) : Py Shown :=
  (if file = .none then S.stderr else .ok file).bind fun f =>
    if file = .none ∧ f = .none then .ok .lost
    else (formatwarning S.F message category filename lineno line).bind fun text =>
      match writeO S.F.E f text with
      | .ok () => .ok (.wrote f text)
      | .error e => if isA S.F.H e "OSError" then .ok (.swallowed f text e) else .error e

/-- `showwarning(message, category, filename, lineno, file, line)`: building the
`WarningMessage` may raise first (`bool(category)`, `category.__name__`); then a recording
context's log gets the message (with `file` and `line` as given, `source` and `module` `None`), a
context without a `log` attribute raises `AttributeError` naming the context's class
(`'_GlobalContext'`, or `'_Context'` for the one context-aware `catch_warnings` installed), and otherwise the warning is written as
`writeSpec` says: the text written is exactly `formatwarning(...)`'s. -/
def ShowwarningSpec : Prop :=
  ∀ (S : SEnv) (message category filename lineno file line : O), HierOk S.F.H →
    let init := wmInit S.F.E message category filename lineno file line
    showwarning S message category filename lineno file line =
      match S.log with
      | .list r => init.map (.logged r)
      | .missing => init.bind fun _ => .error (attrErr S.cls.name "log")
      | .none => init.bind fun _ => writeSpec S message category filename lineno file line

theorem formatImpl_file (F : FEnv) (m : WM) (f : O) : formatImpl F { m with file := f } = formatImpl F m := rfl

theorem wmInit_file (E : OEnv) (message category filename lineno file line : O) (m : WM)
    (h : wmInit E message category filename lineno file line = .ok m) :
    wmInit E message category filename lineno .none line = .ok { m with file := .none } ∧ m.file = file := by
  unfold wmInit at h ⊢
  simp only [bind, Except.bind, pure, Except.pure] at h ⊢
  cases h1 : truthO E category with
  | error e => simp [h1] at h
  | ok b =>
    cases b with
    | false => simp [h1] at h; subst h; (try simp)
    | true =>
      cases h2 : nameO E category with
      | error e => simp [h1, h2] at h
      | ok c => simp [h1, h2] at h; subst h; (try simp)

theorem showwarning_proven : ShowwarningSpec := by
  intro S message category filename lineno file line hH
  simp only
  unfold showwarning showImpl
  cases hl : S.log with
  | list r =>
    simp only [bind, Except.bind, Except.map]
  | missing =>
    simp only [bind, Except.bind]
  | none =>
    simp only [bind, Except.bind]
    cases hi : wmInit S.F.E message category filename lineno file line with
    | error e => rfl
    | ok m =>
      obtain ⟨hi', hf⟩ := wmInit_file _ _ _ _ _ _ _ m hi
      simp only
      unfold writeSpec writeTo formatwarning
      rw [hf]
      simp only [bind, Except.bind, hi']
      have hfmt : formatImpl S.F { m with file := .none } = formatImpl S.F m := formatImpl_file _ _ _
      rw [hfmt]
      by_cases hfn : file = .none
      · simp only [hfn, ite_true, true_and]
        cases S.stderr with
        | error e => rfl
        | ok f =>
          by_cases hf0 : f = .none
          · simp [hf0, pure, Except.pure]
          · simp only [hf0, ite_false]
            cases formatImpl S.F m with
            | error e => rfl
            | ok t => cases hw : writeO S.F.E f t <;> simp [hw, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
      · simp only [hfn, ite_false, false_and]
        cases formatImpl S.F m with
        | error e => rfl
        | ok t => cases hw : writeO S.F.E file t <;> simp [hw, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]

/-- `_GlobalContext()` sets `log = None` (and does not run `_Context.__init__`, whose
`self._filters = filters` would fail against the `_filters` property): with the global context
current, `showwarning` never records the warning and never fails on a missing `log`; it writes it
as `writeSpec` says. -/
def GlobalCtxSpec : Prop :=
  ∀ (S : SEnv) (message category filename lineno file line : O), HierOk S.F.H →
    showwarning { S with log := globalCtxInit } message category filename lineno file line =
      (wmInit S.F.E message category filename lineno file line).bind fun _ =>
        writeSpec S message category filename lineno file line

theorem globalCtx_proven : GlobalCtxSpec := by
  intro S message category filename lineno file line hH
  have := showwarning_proven { S with log := globalCtxInit } message category filename lineno file line hH
  simpa [globalCtxInit, writeSpec] using this

end PyLean.CoreLibs.Warn.Fmt
