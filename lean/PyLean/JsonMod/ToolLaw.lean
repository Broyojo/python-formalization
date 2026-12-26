import PyLean.JsonMod.ToolMain
import PyLean.JsonMod.ApiProps
import PyLean.JsonMod.ToolProps

/-!
`main` of Lib/json/tool.py with an input that can be read, no `outfile`, a theme whose colours are strings and a `write` that
does what it says or raises: the body over arbitrary streams (ToolMain.lean) gives the closed form `toolMain` of Tool.lean.
-/

namespace PyLean.JsonMod.Any

open PyLean PyLean.JsonMod
open PyLean.JsonMod.DecObj (JM Exn Out Then raise lift bind_run pure_run raise_run ite_run)

/-- The world of `toolMain`. The state is the text written so far. -/
def quiet (env : ToolEnv) (input : PStr) : ToolWorld PStr PStr where
  none := []
  bool _ := []
  int _ := []
  str t := t
  bytes t := t
  tuple _ := []
  list _ := []
  glob _ := []
  isNone _ := false
  getattr _ _ := pure ((env.theme.map Theme.reset).getD [])
  setattr _ _ _ := pure ()
  call _ _ := pure []
  op o l := match o, l with
    | .item, [_, c] => pure ((env.theme.map fun t => t.color (String.ofList (c.map Char.ofNat))).getD [])
    | _, _ => pure []
  next _ := pure none
  unpack2 _ := pure ([], [])
  truth _ := pure false
  isinst _ _ := pure false
  callable _ _ := false
  text t := pure t
  decimal _ t := pure t
  format t := pure t
  excIs _ _ := false
  stdin := [0]
  stdout := [1]
  openFile _ _ := pure []
  read _ := pure input
  readlines _ := pure (readLines input)
  close _ := pure ()
  enter _ := pure ()
  exit _ := pure ()
  write _ t := fun s => match env.wr t with
    | some e => (.error (.py e), s)
    | none => (.ok (), s ++ t)
  canColorize _ := pure env.theme.isSome
  theme _ := pure []
  fl := env.fl
  isValue _ := false

/-- After the outcome `r`, `f`. -/
def after {σ O α β : Type} (r : Out σ O α) (f : α → JM σ O β) : Out σ O β :=
  match r with
  | (.error e, s) => (.error e, s)
  | (.ok a, s) => f a s

section
variable {σ O α β : Type}

theorem bind_after (m : JM σ O α) (f : α → JM σ O β) (s : σ) : (m >>= f) s = after (m s) f := rfl
theorem after_ok (a : α) (s : σ) (f : α → JM σ O β) : after (.ok a, s) f = f a s := rfl
theorem after_error (e : Exn O) (s : σ) (f : α → JM σ O β) : after (.error e, s) f = (.error e, s) := rfl
theorem lift_ok (a : α) (s : σ) : (lift (.ok a) : JM σ O α) s = (.ok a, s) := rfl
theorem lift_error (e : PyExc) (s : σ) : (lift (.error e) : JM σ O α) s = (.error (.py e), s) := rfl
theorem after_pure (r : Out σ O Unit) : after r (fun _ s => (.ok (), s)) = r := by
  rcases r with ⟨_ | _, _⟩ <;> rfl

end

/-- What a `Yield` leaves: the text written, and the exception. -/
def left (y : Yield) (s : PStr) : Out PStr PStr Unit :=
  match y.2 with
  | some e => (.error (.py e), s ++ y.1.flatten)
  | none => (.ok (), s ++ y.1.flatten)

theorem left_then (a b : Yield) (s : PStr) : left (yThen a b) s = after (left a s) fun _ s => left b s := by
  rcases a with ⟨x, _ | e⟩
  · rcases b with ⟨y, _ | e⟩ <;> simp only [left, yThen, List.flatten_append, ← List.append_assoc] <;> rfl
  · rfl

theorem left_raise (e : PyExc) (s : PStr) : left (yRaise e) s = (.error (.py e), s) := by
  simp only [left, yRaise, List.flatten_nil, List.append_nil]

/-- One write. -/
def wr1 (env : ToolEnv) (t s : PStr) : Out PStr PStr Unit :=
  match env.wr t with
  | some e => (.error (.py e), s)
  | none => (.ok (), s ++ t)

theorem write_eq (env : ToolEnv) (input f t s : PStr) : (quiet env input).write f t s = wr1 env t s := rfl

theorem writes_left (env : ToolEnv) (input f : PStr) : ∀ (k : Nat) (l : List PStr) (s : PStr),
    eachP ((quiet env input).write f) l s = left (writeAll (fun _ c => env.wr c) k l) s
  | k, [], s => by simp only [eachP, writeAll, left, List.flatten_nil, List.append_nil]; rfl
  | k, c :: l, s => by
    simp only [eachP, writeAll, bind_after, write_eq, wr1]
    cases env.wr c with
    | some e => simp only [left, List.flatten_nil, List.append_nil, after_error]
    | none =>
      simp only [after_ok, writes_left env input f (k + 1) l, left, List.flatten_cons, List.append_assoc]

theorem dump_left (env : ToolEnv) (input f : PStr) (o : ToolOpts) (v : JVal) (s : PStr) :
    dumpP (quiet env input) o f v s = left (jsonDump (toolArgs o) (fun _ c => env.wr c) (v.toE env.fl)) s := by
  simp only [dumpP, bind_after, writes_left env input f 0, show (quiet env input).fl = env.fl from rfl]
  unfold jsonDump
  cases encoderOf (toolArgs o) with
  | error e => simp only [yRaise, writeAll, left, List.flatten_nil, List.append_nil, after_ok, raise_run]
  | ok cfg =>
    dsimp only
    rw [dumpTo_none]
    generalize iterencode cfg (v.toE env.fl) = y
    unfold dumpTo
    dsimp only
    rcases hw : writeAll (fun _ c => env.wr c) 0 y.1 with ⟨a, _ | e⟩
    · rcases y with ⟨y1, _ | e⟩ <;> simp only [left, after_ok, raise_run, pure_run]
    · simp only [left, after_error]

theorem color_name (g : CGroup) : String.ofList ((cs (groupColor g)).map Char.ofNat) = groupColor g := by
  cases g <;> decide +kernel

theorem colorize_quiet (env : ToolEnv) (th : Theme) (h : env.theme = some th) (input t : PStr) : ∀ (n : Nat) (s w : PStr),
    s.length < n → colorLoopP (quiet env input).toOWorld t n s w = (.ok (colorizeLoop th n s), w)
  | 0, _, _, hn => by omega
  | _ + 1, [], _, _ => rfl
  | n + 1, c :: r, w, hn => by
    simp only [List.length_cons] at hn
    simp only [colorLoopP, colorizeLoop]
    cases hm : colorMatch (c :: r) with
    | none =>
      simp only [bind_after, colorize_quiet env th h input t n r w (by omega), after_ok, pure_run]
    | some p =>
      obtain ⟨g, k⟩ := p
      have hk := PyLean.JsonMod.colorMatch_pos hm
      have hp : paintP (quiet env input).toOWorld t g ((c :: r).take k) w =
          (.ok (th.color (groupColor g) ++ (c :: r).take k ++ th.reset), w) := by
        show (Except.ok (((env.theme.map fun t => t.color (String.ofList ((cs (groupColor g)).map Char.ofNat))).getD []) ++
          (c :: r).take k ++ ((env.theme.map Theme.reset).getD [])), w) = _
        rw [h, color_name]; rfl
      simp only [bind_after, hp, after_ok, colorize_quiet env th h input t n ((c :: r).drop k) w
        (by simp only [List.length_drop, List.length_cons]; omega), pure_run]

/-- The part of a loop for one document. -/
def docP {σ O : Type} (W : ToolWorld σ O) (o : ToolOpts) (f : O) (theme : Option O) (v : JVal) : JM σ O Unit :=
  match theme with
  | some t => do
    let text ← lift (jsonDumps dumpsC (toolArgs o) (v.toE W.fl))
    let text ← colorizeP W.toOWorld t text
    W.write f text
    W.write f [10]
  | none => do
    dumpP W o f v
    W.write f [10]

theorem doc_left (env : ToolEnv) (input f t : PStr) (o : ToolOpts) (v : JVal) (s : PStr) :
    docP (quiet env input) o f (env.theme.map fun _ => t) v s = left (toolWrite o env v) s := by
  unfold docP toolWrite
  cases h : env.theme with
  | none =>
    simp only [Option.map_none, bind_after, dump_left, write_eq]
    generalize jsonDump (toolArgs o) (fun _ c => env.wr c) (v.toE env.fl) = y
    rcases y with ⟨a, _ | e⟩
    · simp only [left, after_ok, write_eq, wr1]
      cases env.wr [10] <;> simp
    · simp only [left, after_error]
  | some th =>
    simp only [Option.map_some, bind_after, show (quiet env input).fl = env.fl from rfl]
    cases jsonDumps dumpsC (toolArgs o) (v.toE env.fl) with
    | error e => simp only [lift_error, after_error, left_raise]
    | ok text =>
      simp only [lift_ok, after_ok, bind_after, colorizeP, colorize_quiet env th h input t _ text s (Nat.lt_succ_self _),
        write_eq, wr1, colorizeJson, left, dumpTo, writeAll]
      cases env.wr (colorizeLoop th (text.length + 1) text) <;> cases h10 : env.wr [10] <;>
        simp [after, write_eq, wr1, h10]

/-- The documents of the lines, or the one of the text, written one after the other. -/
theorem docs_left (env : ToolEnv) (input f t : PStr) (o : ToolOpts) : ∀ (ls : List PStr) (s : PStr),
    eachP (fun d => do let v ← lift d; docP (quiet env input) o f (env.theme.map fun _ => t) v) (ls.map loadsText) s =
      left (toolLines o env ls) s
  | [], s => by simp only [List.map_nil, eachP, toolLines, left, List.flatten_nil, List.append_nil]; rfl
  | l :: ls, s => by
    simp only [List.map_cons, eachP, toolLines, bind_after, loadsText]
    cases jsonLoads loadsC {} (.str l) with
    | error e => simp only [lift_error, after_error, left_raise]
    | ok v =>
      simp only [lift_ok, after_ok, doc_left, left_then]
      rcases left (toolWrite o env v) s with ⟨e | a, w⟩
      · rfl
      · exact docs_left env input f t o ls w

/-- For every option, text, theme of strings and `write` that can raise: what `main` over arbitrary streams writes to
`sys.stdout`, and how it ends, is what `toolMain` of Tool.lean says, `SystemExit` with the text of the `ValueError` included. -/
def MainQuiet : Prop :=
  ∀ (o : ToolOpts) (env : ToolEnv) (input : PStr),
    let r := mainP (quiet env input) { opts := o } []
    r.2 = (toolMain o env input).out ∧
    match r.1 with
    | .ok _ => (toolMain o env input).exit = none
    | .error (.systemExit (.py e)) => (toolMain o env input).exit = some (.named "SystemExit" e.message)
    | .error (.exc (.py e)) => (toolMain o env input).exit = some e
    | .error _ => False

/-- The write loop, whatever the documents. -/
theorem out_eq (env : ToolEnv) (input : PStr) (o : ToolOpts) (docs : List (Py JVal)) (s : PStr) :
    outP (quiet env input) o [1] docs s =
      eachP (fun d => do let v ← lift d; docP (quiet env input) o [1] (env.theme.map fun _ => []) v) docs s := by
  simp only [outP, bind_after, show (quiet env input).canColorize [1] s = (.ok env.theme.isSome, s) from rfl, after_ok]
  cases env.theme with
  | none => rfl
  | some th => rfl

/-- The body, once the documents are read. -/
theorem body_docs (env : ToolEnv) (input : PStr) (o : ToolOpts) :
    mainBody (quiet env input) { opts := o } [] =
      after (docsP (quiet env input) o.jsonLines [0] []) fun docs s => outP (quiet env input) o [1] docs s := by
  unfold mainBody
  simp only [ite_true, bind_after, pure_run, after_ok, finallyX, show (quiet env input).stdin = [0] from rfl]
  rcases docsP (quiet env input) o.jsonLines [0] [] with ⟨e | docs, s⟩
  · rfl
  · simp only [after_ok]
    show (match outP (quiet env input) o [1] docs s with | (r, s) => (r, s)) = _
    rfl

theorem mainQuiet_proven : MainQuiet := by
  intro o env input
  have body : ∃ y : Yield, mainBody (quiet env input) { opts := o } [] = left y [] ∧
      toolMain o env input = { out := y.1.flatten, exit := y.2.map toolExc } := by
    rw [body_docs]
    unfold toolMain docsP
    cases o.jsonLines with
    | true =>
      refine ⟨toolLines o env (readLines input), ?_, by simp only [ite_true]⟩
      rw [← docs_left env input [1] [] o (readLines input) [], ← out_eq]
      rfl
    | false =>
      simp only [Bool.false_eq_true, ite_false, jsonLoad, bind_after,
        show (quiet env input).read [0] [] = (.ok input, []) from rfl, after_ok, loadsText]
      cases jsonLoads loadsC {} (.str input) with
      | error e => exact ⟨yRaise e, by simp only [lift_error, after_error, left_raise]; rfl, rfl⟩
      | ok v =>
        refine ⟨toolWrite o env v, ?_, rfl⟩
        rw [← doc_left env input [1] [] o v []]
        simp only [lift_ok, after_ok, pure_run, out_eq, eachP, bind_after]
        exact after_pure _
  obtain ⟨y, h1, h2⟩ := body
  simp only [mainP, h1, h2]
  rcases y with ⟨a, _ | e⟩
  · exact ⟨rfl, rfl⟩
  · simp only [left]
    refine ⟨rfl, ?_⟩
    cases hv : isValueExn (quiet env input) (.py e) with
    | true => simp only [ite_true, toolExc, if_pos (show isValueError e = true from hv), Option.map_some]
    | false =>
      have h : ¬isValueError e = true := by rw [show isValueError e = false from hv]; decide
      simp only [Bool.false_eq_true, ite_false, toolExc, if_neg h, Option.map_some]

end PyLean.JsonMod.Any
