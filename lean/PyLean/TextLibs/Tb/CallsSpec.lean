import PyLean.TextLibs.Tb.Calls

/-!
What the bodies of Calls.lean do, on every path: each step is a call with its arguments, in order; an exception of a step is the outcome, with the
state that the step left, if nothing else is said. Each statement holds of exactly one outcome.
-/

namespace PyLean.TextLibs.Tb

open PyLean PyLean.CoreLibs.Cli

section
variable {U O α β : Type} (W : World U O)

/-- What `_colorize` answers; `gone` if it raises ImportError, and only then. -/
def OrGone (r : Res U O) (gone : O) (R : Res U O) : Prop := Tries r (Ret R) fun e s => if W.isExc "ImportError" e = true then Ret R gone s else Err R e s
def GetThemeSteps (stand : O) (a : Opt O × Opt O) (s : U) (R : Res U O) : Prop :=
  OrGone W (W.call "_colorize.get_theme(force_color=_, force_no_color=_)" [a.1.getD (W.bool false), a.2.getD (W.bool false)] s) stand R
def CanColorizeSteps (file : Opt O) (s : U) (R : Res U O) : Prop := OrGone W (W.call "_colorize.can_colorize(file=_)" [file.getD W.none] s) (W.bool false) R

/-- `file`, or what `sys.stderr` is now. -/
def OrStderr (file : O) (s : U) (R : Res U α) (k : O → U → Prop) : Prop := if W.isNone file = true then Then (W.call "sys.stderr" [] s) R k else k file s
/-- Each item that `o` gives is printed to `file`, without a newline, before the next is asked for. -/
def PrintAll (n : Nat) (o file : O) (s : U) (R : Res U Unit) : Prop :=
  Then (W.call "iter(_)" [o] s) R fun it s => ForThen W R (fun _ x s k => Then (W.call "print(_, file=_, end=_)" [x, file, W.str []] s) R fun _ s => k () s) it (Ret R) n () s
def PrintListSteps (n : Nat) (a : O × Opt O) (s : U) (R : Res U Unit) : Prop :=
  OrStderr W (a.2.getD W.none) s R fun file s => Then (W.call "StackSummary.from_list(_)" [a.1] s) R fun x s => Then (W.call "_.format()" [x] s) R fun x s =>
    PrintAll W n x file s R
def FormatListSteps (l : O) (s : U) (R : Res U O) : Prop := Then (W.call "StackSummary.from_list(_)" [l] s) R fun x s => R = W.call "_.format()" [x] s
def PrintTbSteps (a : O × Opt O × Opt O) (s : U) (R : Res U Unit) : Prop :=
  Then (W.call "extract_tb(_, limit=_)" [a.1, a.2.1.getD W.none] s) R fun x s => Then (W.call "print_list(_, file=_)" [x, a.2.2.getD W.none] s) R fun _ s => Ret R () s
def FormatTbSteps (a : O × Opt O) (s : U) (R : Res U O) : Prop :=
  Then (W.call "extract_tb(_, limit=_)" [a.1, a.2.getD W.none] s) R fun x s => R = W.call "_.format()" [x] s
def ExtractTbSteps (a : O × Opt O) (s : U) (R : Res U O) : Prop :=
  Then (W.call "_walk_tb_with_full_positions(_)" [a.1] s) R fun g s => R = W.call "StackSummary._extract_from_extended_frame_gen(_, limit=_)" [g, a.2.getD W.none] s

/-- Of `value` and `tb` both are given or neither. If neither, an exception stands for itself and its traceback, and None for None and None. -/
def ParseSteps (a : O × O × O) (s : U) (R : Res U (O × O)) : Prop :=
  match W.same a.2.1 W.sentinel, W.same a.2.2 W.sentinel with
  | true, false | false, true => Err R (.valueError "Both or neither of value and tb must be given") s
  | false, false => Ret R (a.2.1, a.2.2) s
  | true, true =>
    if W.isNone a.1 = true then Ret R (W.none, W.none) s
    else Then (W.test "isinstance(_, BaseException)" [a.1] s) R fun yes s =>
      if yes = true then Then (W.attr "__traceback__" a.1 s) R fun tb s => Ret R (a.1, tb) s
      else Then (W.attr "__name__" (W.typ a.1) s) R fun n s => Then (W.text n s) R fun n s =>
        Err R (.typeError s!"Exception expected for value, {String.ofList (n.map Char.ofNat)} found") s
/-- The TracebackException for the arguments, with `compact=True`. -/
def MakeThen (exc : O) (value tb limit : Opt O) (s : U) (R : Res U α) (k : O → U → Prop) : Prop :=
  Then (W.call "_parse_value_tb(_, _, _)" [exc, value.getD W.sentinel, tb.getD W.sentinel] s) R fun p s => Then (W.pair p s) R fun p s =>
    Then (W.call "TracebackException(_, _, _, limit=_, compact=_)" [W.typ p.1, p.1, p.2, limit.getD W.none, W.bool true] s) R k
structure ExcArgs (O : Type) where
  exc : O
  value : Opt O := none
  tb : Opt O := none
  limit : Opt O := none
  file : Opt O := none
  chain : Opt O := none
  colorize : Opt O := none
def PrintExceptionSteps (a : ExcArgs O) (s : U) (R : Res U Unit) : Prop :=
  MakeThen W a.exc a.value a.tb a.limit s R fun te s =>
    Then (W.call "_.print(file=_, chain=_, colorize=_)" [te, a.file.getD W.none, a.chain.getD (W.bool true), a.colorize.getD (W.bool false)] s) R fun _ s => Ret R () s
def FormatExceptionSteps (a : ExcArgs O) (s : U) (R : Res U O) : Prop :=
  MakeThen W a.exc a.value a.tb a.limit s R fun te s =>
    Then (W.call "_.format(chain=_, colorize=_)" [te, a.chain.getD (W.bool true), a.colorize.getD (W.bool false)] s) R fun g s => R = W.call "list(_)" [g] s
/-- `file`, or `sys.stderr`, or `sys.__stderr__` if that is None; `sys.stderr` is read twice if it is not None. -/
def BltinSteps (a : O × Opt O) (s : U) (R : Res U O) : Prop :=
  let go (file : O) (s : U) : Prop := Then (W.call "_safe_can_colorize(file=_)" [file] s) R fun c s => R = W.call "print_exception(_, limit=_, file=_, colorize=_)" [a.1, W.builtinLimit, file, c] s
  if W.isNone (a.2.getD W.none) = false then go (a.2.getD W.none) s
  else Then (W.call "sys.stderr" [] s) R fun f s => if W.isNone f = true then Then (W.call "sys.__stderr__" [] s) R go else Then (W.call "sys.stderr" [] s) R go
/-- The exception is `value`, or `exc` if `value` is not given; it has no traceback here. -/
def FormatOnlySteps (a : O × Opt O × Opt O × Opt O) (s : U) (R : Res U O) : Prop :=
  let v := if W.same (a.2.1.getD W.sentinel) W.sentinel = true then a.1 else a.2.1.getD W.sentinel
  Then (W.call "TracebackException(_, _, _, compact=_)" [W.typ v, v, W.none, W.bool true] s) R fun te s =>
    Then (W.call "_.format_exception_only(show_group=_, colorize=_)" [te, a.2.2.1.getD (W.bool false), a.2.2.2.getD (W.bool false)] s) R fun g s => R = W.call "list(_)" [g] s

/-- What `func(value)` gives. If it raises anything at all, the text that says so, with the name of `func`. -/
def SafeStringSteps (str : O) (a : O × T × Opt O) (s : U) (R : Res U O) : Prop :=
  let f := a.2.2.getD str
  Tries (W.call "_(_)" [f, a.1] s) (Ret R) fun _ s => Then (W.attr "__name__" f s) R fun n s => Then (W.text n s) R fun n s =>
    Ret R (W.str (cs "<" ++ a.2.1 ++ cs " " ++ n ++ cs "() failed>")) s
/-- The part of the theme for tracebacks: with colors if `colorize` is true, without if it is not. -/
def ThemeThen (colorize : O) (s : U) (R : Res U α) (k : O → U → Prop) : Prop :=
  Then (W.truth colorize s) R fun c s =>
    Then (W.call (if c = true then "_safe_get_theme(force_color=_)" else "_safe_get_theme(force_no_color=_)") [W.bool true] s) R fun t s => Then (W.attr "traceback" t s) R k
/-- The parts of an f-string one after the other: `inl` is a name of the theme and `inr` an object. -/
def Parts (th : O) (s : U) (R : Res U α) : List (T × (String ⊕ O)) → T → (T → U → Prop) → Prop
  | [], acc, k => k acc s
  | (t, .inl n) :: r, acc, k => Then (W.attr n th s) R fun x s => Then (W.text x s) R fun x s => Parts th s R r (acc ++ t ++ x) k
  | (t, .inr o) :: r, acc, k => Then (W.text o s) R fun x s => Parts th s R r (acc ++ t ++ x) k
/-- `Type: message`, or `Type` alone if the exception is None or its text is false. -/
def FinalLineSteps (a : O × O × Opt O × Opt O) (s : U) (R : Res U T) : Prop :=
  let (etype, value, newline, colorize) := a
  Then (W.call "_safe_string(_, _)" [value, W.str (cs "exception")] s) R fun v s => Then (W.truth (newline.getD (W.bool true)) s) R fun nl s =>
    ThemeThen W (colorize.getD (W.bool false)) s R fun th s =>
      let last (t : T) (s : U) : Prop := Ret R (t ++ if nl = true then [10] else []) s
      let bare (s : U) : Prop := Parts W th s R [([], .inl "type"), ([], .inr etype), ([], .inl "reset")] [] last
      if W.isNone value = true then bare s
      else Then (W.truth v s) R fun full s => if full = true then
          Parts W th s R [([], .inl "type"), ([], .inr etype), ([], .inl "reset"), (cs ": ", .inl "message"), ([], .inr v), ([], .inl "reset")] [] last
        else bare s

def PrintExcSteps (a : Opt O × Opt O × Opt O × O) (s : U) (R : Res U Unit) : Prop :=
  Then (W.call "sys.exception()" [] s) R fun e s =>
    Then (W.call "print_exception(_, limit=_, file=_, chain=_, **_)" [e, a.1.getD W.none, a.2.1.getD W.none, a.2.2.1.getD (W.bool true), a.2.2.2] s) R fun _ s => Ret R () s
def FormatExcSteps (a : Opt O × Opt O) (s : U) (R : Res U O) : Prop :=
  Then (W.call "sys.exception()" [] s) R fun e s =>
    Then (W.call "format_exception(_, limit=_, chain=_)" [e, a.1.getD W.none, a.2.getD (W.bool true)] s) R fun l s => R = W.call "''.join(_)" [l] s
/-- `sys.last_exc` if there is one, else the three older names if there is `sys.last_type`, else ValueError. `last_exc` is looked for twice. -/
def PrintLastSteps (a : Opt O × Opt O × Opt O) (s : U) (R : Res U Unit) : Prop :=
  let opts := [a.1.getD W.none, a.2.1.getD W.none, a.2.2.getD (W.bool true)]
  let go (s : U) : Prop := Then (W.test "hasattr(sys, 'last_exc')" [] s) R fun new s =>
    if new = true then Then (W.call "sys.last_exc" [] s) R fun e s => Then (W.call "print_exception(_, limit=_, file=_, chain=_)" (e :: opts) s) R fun _ s => Ret R () s
    else Then (W.call "sys.last_type" [] s) R fun t s => Then (W.call "sys.last_value" [] s) R fun v s => Then (W.call "sys.last_traceback" [] s) R fun b s =>
      Then (W.call "print_exception(_, _, _, limit=_, file=_, chain=_)" ([t, v, b] ++ opts) s) R fun _ s => Ret R () s
  Then (W.test "hasattr(sys, 'last_exc')" [] s) R fun new s => if new = true then go s else
    Then (W.test "hasattr(sys, 'last_type')" [] s) R fun old s => if old = true then go s else Err R (.valueError "no last exception") s

/-- The frame, or that of the caller of this function. -/
def FrameThen (f : Opt O) (s : U) (R : Res U α) (k : O → U → Prop) : Prop :=
  if W.isNone (f.getD W.none) = true then Then (W.call "sys._getframe()" [] s) R fun f s => Then (W.attr "f_back" f s) R k else k (f.getD W.none) s
def PrintStackSteps (a : Opt O × Opt O × Opt O) (s : U) (R : Res U Unit) : Prop :=
  FrameThen W a.1 s R fun f s => Then (W.call "extract_stack(_, limit=_)" [f, a.2.1.getD W.none] s) R fun x s =>
    Then (W.call "print_list(_, file=_)" [x, a.2.2.getD W.none] s) R fun _ s => Ret R () s
def FormatStackSteps (a : Opt O × Opt O) (s : U) (R : Res U O) : Prop :=
  FrameThen W a.1 s R fun f s => Then (W.call "extract_stack(_, limit=_)" [f, a.2.getD W.none] s) R fun x s => R = W.call "format_list(_)" [x] s
/-- What `StackSummary.extract` gives for the frames from `f` outwards, turned round in place. -/
def ExtractStackSteps (a : Opt O × Opt O) (s : U) (R : Res U O) : Prop :=
  FrameThen W a.1 s R fun f s => Then (W.call "walk_stack(_)" [f] s) R fun g s => Then (W.call "StackSummary.extract(_, limit=_)" [g, a.2.getD W.none] s) R fun x s =>
    Then (W.call "_.reverse()" [x] s) R fun _ s => Ret R x s
/-- `clear()` of the frame of each entry; a RuntimeError, also of reading `tb_frame`, is passed over; then the next entry. -/
def ClearSteps (n : Nat) (tb : O) (s : U) (R : Res U Unit) : Prop :=
  WhileThen (γ := Unit) R (fun tb s k => if W.isNone tb = true then k (.inr ()) s else
    let on (s : U) : Prop := Then (W.attr "tb_next" tb s) R fun t s => k (.inl t) s
    let stop (e : PyExc) (s : U) : Prop := if W.isExc "RuntimeError" e = true then on s else Err R e s
    Tries (W.attr "tb_frame" tb s) (fun f s => Tries (W.call "_.clear()" [f] s) (fun _ s => on s) stop) stop) (Ret R) n tb s
def FromExceptionSteps (a : O × O × List O × O) (s : U) (R : Res U O) : Prop :=
  Then (W.attr "__traceback__" a.2.1 s) R fun tb s => R = W.call "_(_, _, _, *_, **_)" ([a.1, W.typ a.2.1, a.2.1, tb] ++ a.2.2.1 ++ [a.2.2.2]) s
def TePrintSteps (n : Nat) (a : O × Opt O × Opt O × Opt O) (s : U) (R : Res U Unit) : Prop :=
  OrStderr W (a.2.1.getD W.none) s R fun file s =>
    Then (W.call "_.format(chain=_, colorize=_)" [a.1, a.2.2.1.getD (W.bool true), a.2.2.2.getD (W.bool false)] s) R fun g s => PrintAll W n g file s R

/-! ### The bodies do that -/

theorem orGone (m : M U O) (g : O) (s : U) (R : Res U O) :
    OrGone W (m s) g R ↔ R = tryX m (fun e => if W.isExc "ImportError" e = true then some (pure g) else none) s := by
  rw [then_run, then_try]
  refine tries_congr (fun _ _ => Iff.rfl) fun e s => ?_
  by_cases h : W.isExc "ImportError" e = true
  · simp only [h, if_pos]; rw [then_pure]; rfl
  · simp only [h, Bool.false_eq_true, if_neg, not_false_iff]; rfl
theorem getTheme_only (stand : O) : Only (GetThemeSteps W stand) fun a => safeGetTheme W stand a.1 a.2 := fun _ _ _ => orGone W _ _ _ _
theorem canColorize_only : Only (CanColorizeSteps W) (safeCanColorize W) := fun _ _ _ => orGone W _ _ _ _
theorem printAll_iff (n : Nat) (o file : O) (s : U) (R : Res U Unit) : PrintAll W n o file s R ↔ R = printAll W n o file s := by
  rw [then_run]; unfold PrintAll printAll
  rw [then_bind]
  refine then_congr fun it s => ?_
  rw [← then_run, then_run, for_iff W R (step := fun _ x s k => Then (W.call "print(_, file=_, end=_)" [x, file, W.str []] s) R fun _ s => k () s)]; · rfl
  intro b x s k; steps []
theorem printList_only (n : Nat) : Only (PrintListSteps W n) fun a => printList W n a.1 a.2 := by
  intro a s R; rw [then_run]; unfold PrintListSteps printList OrStderr
  steps [printAll_iff, ← then_run]
theorem formatList_only : Only (FormatListSteps W) (formatList W) := by
  intro a s R; rw [then_run]; unfold FormatListSteps formatList; steps [← then_run]
theorem printTb_only : Only (PrintTbSteps W) fun a => printTb W a.1 a.2.1 a.2.2 := by
  intro a s R; rw [then_run]; unfold PrintTbSteps printTb; steps []
theorem formatTb_only : Only (FormatTbSteps W) fun a => formatTb W a.1 a.2 := by
  intro a s R; rw [then_run]; unfold FormatTbSteps formatTb; steps [← then_run]
theorem extractTb_only : Only (ExtractTbSteps W) fun a => extractTb W a.1 a.2 := by
  intro a s R; rw [then_run]; unfold ExtractTbSteps extractTb; steps [← then_run]
theorem parse_only : Only (ParseSteps W) fun a => parseValueTb W a.1 a.2.1 a.2.2 := by
  intro a s R; rw [then_run]; unfold ParseSteps parseValueTb
  by_cases h1 : W.same a.2.1 W.sentinel = true <;> by_cases h2 : W.same a.2.2 W.sentinel = true
  · have h3 : W.same a.2.1 a.2.2 = true := (W.sentinel_eq h1 h2)
    simp only [h1, h2, h3, bne_self_eq_false, Bool.false_eq_true, if_false, Bool.and_self, if_true]
    cases h4 : W.isNone a.1 <;> steps [Bool.false_eq_true, if_false, if_true, reduceCtorEq]
  all_goals simp only [Bool.not_eq_true] at h1 h2
  · simp only [h1, h2]; steps [Bool.bne_false, if_true]
  · simp only [h1, h2]; steps [Bool.false_bne, if_true]
  · simp only [h1, h2]; steps [bne_self_eq_false, Bool.false_eq_true, if_false, Bool.and_false]
theorem printException_only : Only (PrintExceptionSteps W) fun a => printException W a.exc a.value a.tb a.limit a.file a.chain a.colorize := by
  intro a s R; rw [then_run]; unfold PrintExceptionSteps MakeThen printException; steps []
theorem formatException_only : Only (FormatExceptionSteps W) fun a => formatException W a.exc a.value a.tb a.limit a.chain a.colorize := by
  intro a s R; rw [then_run]; unfold FormatExceptionSteps MakeThen formatException; steps [← then_run]
theorem bltin_only : Only (BltinSteps W) fun a => printExceptionBltin W a.1 a.2 := by
  intro a s R; rw [then_run]; unfold BltinSteps printExceptionBltin
  cases h : W.isNone (a.2.getD W.none) <;> steps [Bool.false_eq_true, if_false, if_true, ← then_run, reduceCtorEq]
  refine then_congr fun f s => ?_
  cases h2 : W.isNone f <;> simp only [Bool.false_eq_true, if_false, if_true, reduceCtorEq]
theorem formatOnly_only : Only (FormatOnlySteps W) fun a => formatExceptionOnly W a.1 a.2.1 a.2.2.1 a.2.2.2 := by
  intro a s R; rw [then_run]; unfold FormatOnlySteps formatExceptionOnly; steps [← then_run]
theorem safeString_only (str : O) : Only (SafeStringSteps W str) fun a => safeString W str a.1 a.2.1 a.2.2 := by
  intro a s R; rw [then_run]; unfold SafeStringSteps safeString; dsimp only
  rw [then_try]
  exact tries_congr (fun _ _ => Iff.rfl) fun e s => by steps []
theorem theme_iff (c : O) (s : U) (R : Res U α) (k : O → U → Prop) : Then (themeFor W c s) R k ↔ ThemeThen W c s R k := by
  unfold themeFor ThemeThen; steps []
  refine then_congr fun c s => ?_
  cases c <;> simp only [Bool.false_eq_true, if_false, if_true]
theorem finalLine_only : Only (FinalLineSteps W) fun a => formatFinalExcLine W a.1 a.2.1 a.2.2.1 a.2.2.2 := by
  intro a s R; obtain ⟨etype, value, nl, col⟩ := a
  rw [then_run]; unfold FinalLineSteps formatFinalExcLine; dsimp only
  simp only [then_bind, theme_iff]
  refine then_congr fun v s => then_congr fun nl s => ?_
  unfold ThemeThen
  refine then_congr fun c s => then_congr fun t s => then_congr fun th s => ?_
  unfold color
  cases h : W.isNone value <;> steps [Bool.false_eq_true, if_false, if_true, Parts, List.nil_append, List.append_assoc, Bool.not_eq_true', List.append_nil]
  refine then_congr fun f s => ?_
  cases f <;> simp only [Bool.false_eq_true, if_false, if_true, reduceCtorEq]
theorem printExc_only : Only (PrintExcSteps W) fun a => printExc W a.1 a.2.1 a.2.2.1 a.2.2.2 := by
  intro a s R; rw [then_run]; unfold PrintExcSteps printExc; steps []
theorem formatExc_only : Only (FormatExcSteps W) fun a => formatExc W a.1 a.2 := by
  intro a s R; rw [then_run]; unfold FormatExcSteps formatExc; steps [← then_run]
theorem printLast_only : Only (PrintLastSteps W) fun a => printLast W a.1 a.2.1 a.2.2 := by
  intro a s R; rw [then_run]; unfold PrintLastSteps printLast; steps [List.cons_append, List.nil_append]
  refine then_congr fun x s => ?_
  cases x <;> simp only [Bool.false_eq_true, if_false, if_true, reduceCtorEq]
  refine then_congr fun x s => ?_
  cases x <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, if_false, if_true]
theorem printStack_only : Only (PrintStackSteps W) fun a => printStack W a.1 a.2.1 a.2.2 := by
  intro a s R; rw [then_run]; unfold PrintStackSteps printStack FrameThen frameOr; steps []
theorem formatStack_only : Only (FormatStackSteps W) fun a => formatStack W a.1 a.2 := by
  intro a s R; rw [then_run]; unfold FormatStackSteps formatStack FrameThen frameOr; steps [← then_run]
theorem extractStack_only : Only (ExtractStackSteps W) fun a => extractStack W a.1 a.2 := by
  intro a s R; rw [then_run]; unfold ExtractStackSteps extractStack FrameThen frameOr; steps []
theorem clear_only (n : Nat) : Only (ClearSteps W n) (clearFrames W n) := by
  intro a s R; rw [then_run]; unfold ClearSteps clearFrames
  rw [while_iff]; · rfl
  intro tb s k; steps [then_try, tries_bind]
  refine ite_iff Iff.rfl (tries_congr (fun f s => tries_congr (fun _ _ => by rw [tries_pure]) fun e s => ?_) fun e s => ?_)
  all_goals split <;> steps []
theorem fromException_only : Only (FromExceptionSteps W) fun a => fromException W a.1 a.2.1 a.2.2.1 a.2.2.2 := by
  intro a s R; rw [then_run]; unfold FromExceptionSteps fromException; steps [← then_run]
theorem tePrint_only (n : Nat) : Only (TePrintSteps W n) fun a => tePrint W n a.1 a.2.1 a.2.2.1 a.2.2.2 := by
  intro a s R; rw [then_run]; unfold TePrintSteps tePrint OrStderr
  steps [printAll_iff, ← then_run]
end
end PyLean.TextLibs.Tb
