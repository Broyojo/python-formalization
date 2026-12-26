import PyLean.JsonMod.ToolObj

/-!
`main` of Lib/json/tool.py (:44-116) after `parser.parse_args()`, with any files, terminal and output stream. See
ToolObj.lean for the scope.
-/

namespace PyLean.JsonMod.Any

open PyLean PyLean.JsonMod
open PyLean.JsonMod.DecObj (JM Exn Out Then raise lift bind_run pure_run raise_run ite_run)

/-- What the world outside does. -/
structure ToolWorld (σ O : Type) extends OWorld σ O where
  stdin : O
  stdout : O
  /-- `open(path, encoding='utf-8')`, and with `'w'` when `write` is true: this creates or empties the file. -/
  openFile : PStr → (write : Bool) → JM σ O O
  read : O → JM σ O PStr
  readlines : O → JM σ O (List PStr)
  close : O → JM σ O Unit
  /-- `with f:`: `f.__enter__()`, and `f.__exit__(...)`, which closes the file and gives `None`. -/
  enter : O → JM σ O Unit
  exit : O → JM σ O Unit
  write : O → PStr → JM σ O Unit
  /-- `can_colorize(file=f)` and `get_theme(tty_file=f).syntax`. -/
  canColorize : O → JM σ O Bool
  theme : O → JM σ O O
  /-- The Python value of the text of a float or a constant. -/
  fl : PStr → EVal
  /-- `isinstance(e, ValueError)` for an exception object of the outside. -/
  isValue : O → Bool

/-- `options`: `infile`, `outfile` and the rest. -/
structure Options where
  infile : PStr := [45]
  outfile : Option PStr := none
  opts : ToolOpts := {}

/-- How `main` ends: an exception, or `SystemExit(e)` with the exception `e` as its argument. -/
inductive Ended (O : Type) where
  | exc (e : Exn O)
  | systemExit (e : Exn O)
  deriving DecidableEq

section
variable {σ O α β : Type}

/-- `isinstance(e, ValueError)`. -/
def isValueExn (W : ToolWorld σ O) : Exn O → Bool
  | .py e => isValueError e
  | .obj o => W.isValue o
  | .decode _ _ => true
  | _ => false

/-- `json.loads(text)`. -/
def loadsText (t : PStr) : Py JVal := jsonLoads loadsC {} (.str t)

/-- The documents, Lib/json/tool.py:90-95: a tuple of one, decoded now, or a generator that decodes each line when it is
asked for it. -/
def docsP (W : ToolWorld σ O) (lines : Bool) (f : O) : JM σ O (List (Py JVal)) :=
  if lines then do
    let ls ← W.readlines f
    return ls.map loadsText
  else do
    let t ← W.read f
    let v ← lift (loadsText t)
    return [.ok v]

/-- `for x in xs: f(x)`. -/
def eachP (f : β → JM σ O Unit) : List β → JM σ O Unit
  | [] => pure ()
  | x :: xs => do f x; eachP f xs

/-- `json.dump(obj, f, **dump_args)`: the chunks are written one by one; `iterencode` can raise after some of them. -/
def dumpP (W : ToolWorld σ O) (o : ToolOpts) (f : O) (v : JVal) : JM σ O Unit := do
  let y := jsonDump (toolArgs o) (fun _ _ => none) (v.toE W.fl)
  eachP (W.write f) y.1
  match y.2 with
  | some e => raise (.py e)
  | none => return ()

/-- The two loops, Lib/json/tool.py:105-114. -/
def outP (W : ToolWorld σ O) (o : ToolOpts) (f : O) (docs : List (Py JVal)) : JM σ O Unit := do
  if ← W.canColorize f then
    let t ← W.theme f
    eachP (fun d => do
      let v ← lift d
      let text ← lift (jsonDumps dumpsC (toolArgs o) (v.toE W.fl))
      let text ← colorizeP W.toOWorld t text
      W.write f text
      W.write f [10]) docs
  else
    eachP (fun d => do
      let v ← lift d
      dumpP W o f v
      W.write f [10]) docs

/-- The body of the outer `try`, Lib/json/tool.py:85-114. -/
def mainBody (W : ToolWorld σ O) (o : Options) : JM σ O Unit := do
  let infile ← if o.infile = [45] then pure W.stdin else W.openFile o.infile false
  let docs ← finallyX (docsP W o.opts.jsonLines infile) (if o.infile = [45] then pure () else W.close infile)
  let outfile ← match o.outfile with
    | none => pure W.stdout
    | some p => W.openFile p true
  W.enter outfile
  finallyX (outP W o.opts outfile docs) (W.exit outfile)

/-- `main()` after `parser.parse_args()`, Lib/json/tool.py:76-116. -/
def mainP (W : ToolWorld σ O) (o : Options) : σ → Except (Ended O) Unit × σ := fun s =>
  match mainBody W o s with
  | (.ok _, s) => (.ok (), s)
  | (.error e, s) => (.error (if isValueExn W e then .systemExit e else .exc e), s)

/-! ### What it does -/

/-- The keyword arguments for the encoder: `--compact` goes before any indent, and is the only option with separators of its
own. -/
def argsOf (o : ToolOpts) : EncArgs where
  sortKeys := o.sortKeys
  ensureAscii := o.ensureAscii
  indent := if o.compact then .none else match o.indent with
    | .num n => .int n
    | .tab => .str (cs "\t")
    | .none => .none
  separators := if o.compact then some (cs ",", cs ":") else none

/-- A step without effects: its value, or its exception. -/
def PyThen (r : Py α) (s : σ) (R : Out σ O β) (k : α → σ → Prop) : Prop :=
  match r with
  | .ok a => k a s
  | .error e => R = (.error (.py e), s)

/-- Something happens for each item in turn, from the state the item before left. -/
def EachThen (step : β → σ → (σ → Prop) → Prop) : List β → σ → (σ → Prop) → Prop
  | [], s, k => k s
  | x :: xs, s, k => step x s fun s => EachThen step xs s k

/-- What is written to `f` for a document: with colours, the text of `json.dumps` painted with the theme `t`; without, the
chunks of `json.dump`, one write each, after which the encoder may still raise. Then a newline, in a write of its own. -/
def DocThen (W : ToolWorld σ O) (o : ToolOpts) (f : O) (theme : Option O) (v : JVal) (s : σ) (R : Out σ O β) (k : σ → Prop) : Prop :=
  let newline (s : σ) : Prop := Then (W.write f (cs "\n") s) R fun _ s => k s
  match theme with
  | some t => PyThen (jsonDumps dumpsC (argsOf o) (v.toE W.fl)) s R fun text s =>
      Then (colorizeP W.toOWorld t text s) R fun text s => Then (W.write f text s) R fun _ s => newline s
  | none =>
      let y := jsonDump (argsOf o) (fun _ _ => none) (v.toE W.fl)
      EachThen (fun chunk s k => Then (W.write f chunk s) R fun _ s => k s) y.1 s fun s =>
        match y.2 with
        | some e => R = (.error (.py e), s)
        | none => newline s

/-- The outcome `R` of reading: the lines, none of them decoded, or the one document of the whole text, decoded. -/
def ReadSteps (W : ToolWorld σ O) (lines : Bool) (f : O) (s : σ) (R : Out σ O (List (Py JVal))) : Prop :=
  (lines = true → Then (W.readlines f s) R fun ls s => R = (.ok (ls.map loadsText), s)) ∧
  (lines = false → Then (W.read f s) R fun t s => PyThen (loadsText t) s R fun v s => R = (.ok [.ok v], s))

/-- The outcome `R` of the body of `with outfile`: the terminal is asked once, the theme read once if there are colours; each
document is decoded, when it is a line, only after those before it were written. -/
def WriteSteps (W : ToolWorld σ O) (o : ToolOpts) (f : O) (docs : List (Py JVal)) (s : σ) (R : Out σ O Unit) : Prop :=
  let all (theme : Option O) (s : σ) : Prop :=
    EachThen (fun d s k => PyThen d s R fun v s => DocThen W o f theme v s R k) docs s fun s => R = (.ok (), s)
  Then (W.canColorize f s) R fun c s =>
    if c then Then (W.theme f s) R fun t s => all (some t) s else all none s

/-- The outcome `R` of the `try` body. `-` is `sys.stdin` and is not closed; any other `infile` is opened, and closed whatever
happened while it was read, an exception of `close` taking the place of the one before. Only then is `outfile` opened, which
empties it, or `sys.stdout` taken, and entered; `__exit__` runs whatever happened in between, for `sys.stdout` too. -/
def BodySteps (W : ToolWorld σ O) (o : Options) (s : σ) (R : Out σ O Unit) : Prop :=
  let rest (docs : List (Py JVal)) (s : σ) : Prop :=
    let write (f : O) (s : σ) : Prop :=
      Then (W.enter f s) R fun _ s => ∃ w, WriteSteps W o.opts f docs s w ∧ Then (W.exit f w.2) R fun _ s => R = (w.1, s)
    match o.outfile with
    | none => write W.stdout s
    | some p => Then (W.openFile p true s) R write
  if o.infile = cs "-" then ∃ d, ReadSteps W o.opts.jsonLines W.stdin s d ∧ Then d R rest
  else Then (W.openFile o.infile false s) R fun f s =>
    ∃ d, ReadSteps W o.opts.jsonLines f s d ∧ Then (W.close f d.2) R fun _ s => Then (d.1, s) R rest

/-- `f` is `main` after the options are read: the `try` body, where a `ValueError` of any step, those of the streams included,
is `SystemExit` with that exception as its argument, and any other exception goes out. -/
def MainIs (f : {σ O : Type} → ToolWorld σ O → Options → σ → Except (Ended O) Unit × σ) : Prop :=
  ∀ (σ O : Type) (W : ToolWorld σ O) (o : Options) (s : σ), ∃ r, BodySteps W o s r ∧
    (∀ s', r = (.ok (), s') → f W o s = (.ok (), s')) ∧
    ∀ e s', r = (.error e, s') → f W o s = (.error (if isValueExn W e then .systemExit e else .exc e), s')

theorem args_eq (o : ToolOpts) : toolArgs o = argsOf o := by
  rcases o with ⟨a, b, c, d, e⟩
  cases e <;> cases d <;> rfl

theorem then_liftPy (r : Py α) (s : σ) (R : Out σ O β) (k : α → σ → Prop) :
    Then ((lift r : JM σ O α) s) R k ↔ PyThen r s R k := by
  cases r with
  | ok a => simp only [lift, then_pure, PyThen]
  | error e => simp only [lift, then_raise, PyThen]

theorem each_iff {f : β → JM σ O Unit} {step : β → σ → (σ → Prop) → Prop} {R : Out σ O α}
    (h : ∀ x s k, step x s k ↔ Then (f x s) R fun _ s => k s) :
    ∀ (xs : List β) (s : σ) (k : σ → Prop), EachThen step xs s k ↔ Then (eachP f xs s) R fun _ s => k s
  | [], s, k => by simp only [EachThen, eachP, then_pure]
  | x :: xs, s, k => by
    simp only [EachThen, eachP, then_bind, h]
    exact then_congr fun _ s => each_iff h xs s k

theorem doc_iff (W : ToolWorld σ O) (o : ToolOpts) (f : O) (theme : Option O) (v : JVal) (s : σ) (R : Out σ O β) (k : σ → Prop) :
    DocThen W o f theme v s R k ↔ Then ((match theme with
      | some t => do
        let text ← lift (jsonDumps dumpsC (toolArgs o) (v.toE W.fl))
        let text ← colorizeP W.toOWorld t text
        W.write f text
        W.write f [10]
      | none => do
        dumpP W o f v
        W.write f [10] : JM σ O Unit) s) R fun _ s => k s := by
  cases theme with
  | some t => simp only [DocThen, then_bind, then_liftPy, args_eq]; rfl
  | none =>
    simp only [DocThen, dumpP, args_eq, then_bind]
    rw [each_iff (f := W.write f) fun _ _ _ => Iff.rfl]
    refine then_congr fun _ s => ?_
    generalize (jsonDump (argsOf o) (fun _ _ => none) (v.toE W.fl)).2 = q
    cases q with
    | some e => simp only [then_raise]
    | none => simp only [then_pure]; rfl

theorem read_iff (W : ToolWorld σ O) (lines : Bool) (f : O) (s : σ) (R : Out σ O (List (Py JVal))) :
    ReadSteps W lines f s R ↔ R = docsP W lines f s := by
  rw [← then_last (docsP W lines f s) R]
  cases lines
  · simp only [ReadSteps, docsP, Bool.false_eq_true, false_implies, true_implies, true_and, ite_false, then_bind, then_pure,
      then_liftPy]
  · simp only [ReadSteps, docsP, true_implies, ite_true, then_bind, then_pure, Bool.true_eq_false, false_implies, and_true]

theorem write_iff (W : ToolWorld σ O) (o : ToolOpts) (f : O) (docs : List (Py JVal)) (s : σ) (R : Out σ O Unit) :
    WriteSteps W o f docs s R ↔ R = outP W o f docs s := by
  rw [← then_last (outP W o f docs s) R]
  have all (theme : Option O) (g : Py JVal → JM σ O Unit) (hg : ∀ d s (k : σ → Prop),
      (PyThen d s R fun v s => DocThen W o f theme v s R k) ↔ Then (g d s) R fun _ s => k s) (s : σ) :
      (EachThen (fun d s k => PyThen d s R fun v s => DocThen W o f theme v s R k) docs s fun s => R = (.ok (), s)) ↔
        Then (eachP g docs s) R fun a s => R = (.ok a, s) := each_iff hg docs s _
  simp only [WriteSteps, outP, then_bind, then_ite]
  refine then_congr fun c s => ite_iff (then_congr fun t s => all (some t) _ (fun d s k => ?_) s) (all none _ (fun d s k => ?_) s)
  · simp only [doc_iff, then_liftPy, then_bind]
  · simp only [doc_iff, then_liftPy, then_bind]

theorem body_iff (W : ToolWorld σ O) (o : Options) (s : σ) (R : Out σ O Unit) : BodySteps W o s R ↔ R = mainBody W o s := by
  rw [← then_last (mainBody W o s) R]
  have wr (f : O) (docs : List (Py JVal)) (s : σ) : (∃ w, WriteSteps W o.opts f docs s w ∧
      Then (W.exit f w.2) R fun _ s => R = (w.1, s)) ↔
      Then (finallyX (outP W o.opts f docs) (W.exit f) s) R fun a s => R = (.ok a, s) := by
    simp only [write_iff, exists_eq_left, then_finally]
    refine then_congr fun _ s' => ?_
    rcases (outP W o.opts f docs s).1 with e | a
    · simp only [then_error]
    · simp only [then_ok]
  unfold BodySteps mainBody
  simp only [then_bind, then_ite, then_pure, then_finally, read_iff, exists_eq_left, wr, show cs "-" = [45] from rfl]
  split
  · rename_i h
    refine then_congr fun docs s => ?_
    cases o.outfile <;> simp only [then_bind, then_pure, then_finally]
  · rename_i h
    refine then_congr fun f s => then_congr fun _ s => then_congr fun docs s => ?_
    cases o.outfile <;> simp only [then_bind, then_pure, then_finally]

theorem main_is : MainIs mainP := by
  intro σ O W o s
  refine ⟨mainBody W o s, (body_iff W o s _).2 rfl, fun s' h => ?_, fun e s' h => ?_⟩ <;> simp only [mainP, h]

theorem main_unique {f : {σ O : Type} → ToolWorld σ O → Options → σ → Except (Ended O) Unit × σ} (h : MainIs f)
    (W : ToolWorld σ O) (o : Options) (s : σ) : f W o s = mainP W o s := by
  obtain ⟨r, hr, h1, h2⟩ := h σ O W o s
  have hr := (body_iff W o s r).1 hr
  simp only [mainP]
  rw [← hr]
  rcases r with ⟨e | a, s'⟩
  · exact h2 e s' rfl
  · exact h1 s' rfl

end
end PyLean.JsonMod.Any
