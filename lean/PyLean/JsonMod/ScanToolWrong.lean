import PyLean.JsonMod.ScanToolTape

/-!
Wrong functions for `py_make_scanner`, `_colorize_json` and `main` of json.tool, each refuted by the statement of the body it is
a wrong version of, in a tape world.
-/

namespace PyLean.JsonMod.Any

open PyLean PyLean.JsonMod
open PyLean.JsonMod.DecObj (JM Exn Out raise lift)

section
variable {σ O : Type}

/-! ### `py_make_scanner` -/

/-- `memo.clear()` only after a value. -/
def scannerW1 (W : ScanWorld σ O) (me context : O) : JM σ O (O → O → JM σ O O) := do
  let c ← makeScannerP W context
  return fun string idx => do
    let r ← scanOnceP W c me string idx
    let _ ← W.op (.meth "clear") [c.memo]
    return r
/-- A number always goes to `parse_int`. -/
def scannerW2 (W : ScanWorld σ O) (me context : O) : JM σ O (O → O → JM σ O O) := do
  let c ← makeScannerP W context
  return scanOuterP W { c with parseFloat := c.parseInt } me
/-- The hooks change places. -/
def scannerW3 (W : ScanWorld σ O) (me context : O) : JM σ O (O → O → JM σ O O) := do
  let c ← makeScannerP W context
  return scanOuterP W { c with objectHook := c.objectPairsHook, objectPairsHook := c.objectHook } me
/-- The attributes are read at each scan. -/
def scannerW4 (W : ScanWorld σ O) (me context : O) : JM σ O (O → O → JM σ O O) :=
  pure fun string idx => scannerP W me context string idx
/-- The `StopIteration` has no index. -/
def scannerW5 (W : ScanWorld σ O) (me context : O) : JM σ O (O → O → JM σ O O) := do
  let c ← makeScannerP W context
  return fun string idx s => match scanOuterP W c me string idx s with
    | (.error (.stop _), s) => (.error (.stop W.none), s)
    | r => r

/-- A context whose attributes are eleven scripted objects. -/
def ctx11 (rest : List Act) : St := on (((List.range 11).map fun k => Act.ret (N (k + 1))) ++ rest)

/-- What a scanner made in the world of the difftests does with `t` at `i`. -/
def runScanner (f : {σ O : Type} → ScanWorld σ O → O → O → JM σ O (O → O → JM σ O O)) (t : String) (i : Int) (tape : List Act) :
    Out St V V :=
  (do let scan ← f (scanTape 4300) (.glob "_scan_once") (N 0); scan (S t) (I i) : JM St V V) (ctx11 tape)

theorem runScanner_eq {f : {σ O : Type} → ScanWorld σ O → O → O → JM σ O (O → O → JM σ O O)} (h : MakeScannerIs f) (t : String)
    (i : Int) (tape : List Act) : runScanner f t i tape = runScanner pyMakeScanner t i tape := by
  have e : f (scanTape 4300) (.glob "_scan_once") (N 0) = pyMakeScanner (scanTape 4300) (.glob "_scan_once") (N 0) :=
    funext fun s => makeScanner_unique h _ _ _ s
  exact congrFun (congrArg (fun m => (m >>= fun scan => scan (S t) (I i) : JM St V V)) e) (ctx11 tape)

theorem scannerW1_refuted : ¬MakeScannerIs scannerW1 := fun h =>
  absurd (runScanner_eq h "x" 0 []) (by decide +kernel)
theorem scannerW2_refuted : ¬MakeScannerIs scannerW2 := fun h =>
  absurd (runScanner_eq h "1.5" 0 []) (by decide +kernel)
theorem scannerW3_refuted : ¬MakeScannerIs scannerW3 := fun h =>
  absurd (runScanner_eq h "{" 0 []) (by decide +kernel)
theorem scannerW4_refuted : ¬MakeScannerIs scannerW4 := fun h => by
  have := congrArg (fun r => r.2.log.length) (makeScanner_unique h (scanTape 4300) (N 0) (N 0) (on []))
  exact absurd this (by decide +kernel)
theorem scannerW5_refuted : ¬MakeScannerIs scannerW5 := fun h =>
  absurd (runScanner_eq h "x" 0 [.ret (N 20)]) (by decide +kernel)

/-! ### `_colorize_json` -/

/-- The theme is read once for the whole text. -/
def colorizeW1 (W : OWorld σ O) (theme : O) (s : PStr) : JM σ O PStr := do
  let r ← W.getattr theme "reset"
  colorizeP { W with getattr := fun _ _ => pure r } theme s
/-- Without the reset. -/
def colorizeW2 (W : OWorld σ O) (theme : O) (s : PStr) : JM σ O PStr :=
  colorizeP { W with getattr := fun _ _ => pure (W.str []), format := fun o s => match W.format o s with
    | (.ok t, s') => (.ok t, s')
    | r => r } theme s
/-- A key has the colour of a string. -/
def colorizeW3 (W : OWorld σ O) (theme : O) (s : PStr) : JM σ O PStr :=
  colorizeP { W with op := fun _ _ => W.op .item [theme, W.str (cs "string")] } theme s
/-- The text as it is. -/
def colorizeW4 (_ : OWorld σ O) (_ : O) (s : PStr) : JM σ O PStr := pure s

theorem colorize_eq {f : {σ O : Type} → OWorld σ O → O → PStr → JM σ O PStr} (h : ColorizeIs f) (t : String) (s : St) :
    f (tape 4300) (N 0) (cs t) s = colorizeP (tape 4300) (N 0) (cs t) s :=
  congrFun (colorize_unique h _ _ _ _ (Nat.lt_succ_self _)) s

theorem colorizeW1_refuted : ¬ColorizeIs colorizeW1 := fun h =>
  absurd (colorize_eq h " " (on [])) (by decide +kernel)
theorem colorizeW2_refuted : ¬ColorizeIs colorizeW2 := fun h =>
  absurd (colorize_eq h "1" (on [.ret (S "<"), .ret (S ">")])) (by decide +kernel)
theorem colorizeW3_refuted : ¬ColorizeIs colorizeW3 := fun h =>
  absurd (colorize_eq h "\"a\":" (on [.ret (S "<"), .ret (S ">")])) (by decide +kernel)
theorem colorizeW4_refuted : ¬ColorizeIs colorizeW4 := fun h =>
  absurd (colorize_eq h "1" (on [.ret (S "<"), .ret (S ">")])) (by decide +kernel)

/-! ### `main` -/

/-- Any exception becomes `SystemExit`. -/
def mainW1 (W : ToolWorld σ O) (o : Options) (s : σ) : Except (Ended O) Unit × σ :=
  match mainBody W o s with
  | (.ok _, s) => (.ok (), s)
  | (.error e, s) => (.error (.systemExit e), s)
/-- `sys.stdin` is closed too. -/
def mainW2 (W : ToolWorld σ O) (o : Options) : σ → Except (Ended O) Unit × σ :=
  if o.infile = [45] then mainP { W with openFile := fun p w => if w then W.openFile p w else pure W.stdin }
    { o with infile := [] }
  else mainP W o
/-- `outfile` `-` is `sys.stdout`. -/
def mainW3 (W : ToolWorld σ O) (o : Options) : σ → Except (Ended O) Unit × σ :=
  mainP W (if o.outfile = some [45] then { o with outfile := none } else o)
/-- `outfile` is not closed when a document is bad. -/
def mainW4 (W : ToolWorld σ O) (o : Options) (s : σ) : Except (Ended O) Unit × σ :=
  match mainP { W with exit := fun _ => pure () } o s with
  | (.ok _, s) => match W.exit W.stdout s with
    | (.ok _, s) => (.ok (), s)
    | (.error e, s) => (.error (if isValueExn W e then .systemExit e else .exc e), s)
  | r => r
/-- Nothing is done. -/
def mainW5 (_ : ToolWorld σ O) (_ : Options) (s : σ) : Except (Ended O) Unit × σ := (.ok (), s)

abbrev TT : ToolWorld St V := toolTape 4300 fun _ => .none

theorem mainW1_refuted : ¬MainIs mainW1 := fun h =>
  absurd (main_unique h TT {} (on [.exc "OSError" "x"])) (by decide +kernel)
theorem mainW2_refuted : ¬MainIs mainW2 := fun h =>
  absurd (main_unique h TT {} (on [.exc "OSError" "x"])) (by decide +kernel)
theorem mainW3_refuted : ¬MainIs mainW3 := fun h =>
  absurd (main_unique h TT { outfile := some [45], opts := { jsonLines := true } } (on [.ret (.list .nil)])) (by decide +kernel)
theorem mainW4_refuted : ¬MainIs mainW4 := fun h =>
  absurd (main_unique h TT { opts := { jsonLines := true } } (on [.ret (.list .nil), .ret .none, .err 3])) (by decide +kernel)
theorem mainW5_refuted : ¬MainIs mainW5 := fun h =>
  absurd (main_unique h TT {} (on [.exc "OSError" "x"])) (by decide +kernel)

end
end PyLean.JsonMod.Any
