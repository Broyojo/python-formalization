import PyLean.TextLibs.Wh.Repr

/-! Lib/wsgiref/validate.py:126-293, CPython 3.15.2: assert_, check_string_type, validator with its two inner functions, and the wrappers, with their laws. The first argument of a method is self. -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-! ### assert_ and check_string_type (:126-134) -/
def assertM (a : V × List V) : M V := do if (← truthM a.1) = true then return .none else raiseV (← call "AssertionError" a.2)
def AssertAt (a : V × List V) (w : World) (s : S) (y : R V) : Prop := Truth a.1 w s y fun b s => (b = true → y = (.ok .none, s)) ∧ (¬b = true → On (w.ask "AssertionError" a.2 s) y fun e s => (∀ x, asX e = some x → y = (.error x, s)) ∧ (asX e = none → y = (.error badShape, s)))
theorem raised_iff {v w s} {y : R V} : ((∀ x, asX v = some x → y = (.error x, s)) ∧ (asX v = none → y = (.error badShape, s))) ↔ y = (raiseV v : M V) w s := by unfold raiseV; rw [opt_two]; cases asX v <;> exact Iff.rfl
theorem assert_iff {a w s y} : AssertAt a w s y ↔ y = assertM a w s := by unfold AssertAt assertM; simp only [bind_run, ite_run]; exact truth_iff fun _ _ => if_iff Iff.rfl (on_iff fun _ _ => raised_iff)
/-- `format(v, '')` as `str.format` asks for it; for a tuple, a list or a dict it is its text. -/
def fmtA (v : V) : M T := if isTuple v = true ∨ kindName v = cs "list" ∨ kindName v = cs "dict" then repA v else if (rawIn v).isSome = true then strB v else fmtM v
def FmtA {β : Type} (v : V) (w : World) (s : S) (y : R β) (K : T → S → Prop) : Prop := (isTuple v = true ∨ kindName v = cs "list" ∨ kindName v = cs "dict" → RepW w y .whole v s K) ∧ (¬(isTuple v = true ∨ kindName v = cs "list" ∨ kindName v = cs "dict") → ((rawIn v).isSome = true → StrB v w s y K) ∧ (¬(rawIn v).isSome = true → Fmt v w s y K))
theorem fmtA_iff {β : Type} {v w s} {y : R β} {K} {k : T → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : FmtA v w s y K ↔ y = Then (fmtA v w s) k := by unfold FmtA fmtA; simp only [ite_run, then_ite]; exact if_iff (repW_iff h) (if_iff (strB_iff h) (fmt_iff h))
/-- a is value and title. -/
def stringType (a : V × V) : M V := textOr a.1 (fun _ => return a.1) do let r ← repA a.1; let t ← fmtA a.2; raise (assertX (t ++ (cs " must be of type str (got " ++ (r ++ cs ")"))))
def StringTypeAt (a : V × V) (w : World) (s : S) (y : R V) : Prop := TextOr a.1 (fun _ => y = (.ok a.1, s)) (RepW w y .whole a.1 s fun r s => FmtA a.2 w s y fun t s => y = (.error (builtinX "AssertionError" [] (t ++ (cs " must be of type str (got " ++ (r ++ cs ")")))), s))
theorem stringType_iff {a w s y} : StringTypeAt a w s y ↔ y = stringType a w s := textOr_iff (fun _ => Iff.rfl) (by simp only [bind_run]; exact repW_iff fun _ _ => fmtA_iff fun _ _ => Iff.rfl)

/-! ### validator (:136-189) -/
/-- The function lint_app that holds this application -/
def lintV (app : V) : V := V.list [cls "validator.<locals>.lint_app", app]
/-- start_response_wrapper, which holds the start_response of the server and the list start_response_started -/
def startV (start started : V) : V := V.list [cls "validator.<locals>.lint_app.<locals>.start_response_wrapper", start, started]
def validatorM (app : V) : M V := return lintV app
def ValidatorAt (app : V) (_ : World) (s : S) (y : R V) : Prop := y = (.ok (V.list [.meth (cs "validator.<locals>.lint_app"), app]), s)
theorem validator_iff {a w s y} : ValidatorAt a w s y ↔ y = validatorM a w s := Iff.rfl
structure LintArgs where
  app : V
  args : List V
  kw : Names := []
def lintApp (a : LintArgs) : M V := match a.args with
  | [env, start] => if a.kw = [] then do
      let _ ← call "check_environ" [env]; let l ← newM 0 (V.list [])
      let i ← call "InputWrapper" [← itemGet env (st "wsgi.input")]; let _ ← setAt env "wsgi.input" i; let e ← call "ErrorWrapper" [← itemGet env (st "wsgi.errors")]; let _ ← setAt env "wsgi.errors" e
      let r ← callV a.app [env, startV start l]
      if r = .none then raise (assertT "The application must return an iterator, if only an empty list")
      else do if (← truthM (← Ut.neM r (.bool false))) = true then do let _ ← call "check_iterator" [r]; call "IteratorWrapper" [r, l] else raise (assertT "The application must return an iterator, if only an empty list")
    else raise (assertT "No keyword arguments allowed")
  | _ => raise (assertT "Two arguments required")
def LintAt (a : LintArgs) (w : World) (s : S) (y : R V) : Prop := ((∀ e r, a.args ≠ [e, r]) → y = (.error (builtinX "AssertionError" [] (cs "Two arguments required")), s)) ∧ ∀ env start, a.args = [env, start] →
  (¬a.kw = [] → y = (.error (builtinX "AssertionError" [] (cs "No keyword arguments allowed")), s)) ∧ (a.kw = [] → On (w.ask "check_environ" [env] s) y fun _ s => ∀ l, l = newV s 0 (V.list []) →
    ItemGet env (.str (cs "wsgi.input")) w s y fun i s => On (w.ask "InputWrapper" [i] s) y fun i s => SetAt env "wsgi.input" i w s y fun s => ItemGet env (.str (cs "wsgi.errors")) w s y fun e s => On (w.ask "ErrorWrapper" [e] s) y fun e s => SetAt env "wsgi.errors" e w s y fun s =>
    Called a.app [env, V.list [.meth (cs "validator.<locals>.lint_app.<locals>.start_response_wrapper"), start, l]] [] w s y fun r s =>
    let Bad : S → Prop := fun s => y = (.error (builtinX "AssertionError" [] (cs "The application must return an iterator, if only an empty list")), s)
    (r = .none → Bad s) ∧ (¬r = .none → Ut.NotSame r (.bool false) w s y fun b s => Truth b w s y fun b s => (b = true → On (w.ask "check_iterator" [r] s) y fun _ s => On (w.ask "IteratorWrapper" [r, l] s) y fun v s => y = (.ok v, s)) ∧ (¬b = true → Bad s)))
theorem lint_iff {a w s y} : LintAt a w s y ↔ y = lintApp a w s := by
  unfold LintAt; obtain ⟨app, args, kw⟩ := a
  rcases args with _ | ⟨e, _ | ⟨r, _ | ⟨_, _⟩⟩⟩
  case cons.cons.nil =>
    refine Iff.trans ⟨fun g => g.2 e r rfl, fun g => ⟨fun q => absurd rfl (q e r), fun _ _ q => by cases q; exact g⟩⟩ ?_
    unfold lintApp; dsimp only; rw [ite_run]; refine and_comm.trans (if_iff ?_ Iff.rfl); simp only [bind_run, newM_run, then_ok, ite_run, forall_eq]
    exact on_iff fun _ _ => itemGet_iff fun _ _ => on_iff fun _ _ => setAt_iff fun _ _ => itemGet_iff fun _ _ => on_iff fun _ _ => setAt_iff fun _ _ => called_iff fun _ _ => if_iff Iff.rfl (notSame_iff fun _ _ => truth_iff fun _ _ => if_iff (on_iff fun _ _ => ask_end) Iff.rfl)
  all_goals exact ⟨fun g => g.1 (by simp), fun g => ⟨fun _ => g, fun _ _ q => by simp at q⟩⟩
structure StartedArgs where
  start : V
  started : V
  args : List V
  kw : Names := []
def startWrapper (a : StartedArgs) : M V := do
  let t ← repA (V.list a.args)
  let go (x y e : V) : M V := if a.kw = [] then do
      let _ ← call "check_status" [x]; let _ ← call "check_headers" [y]; let _ ← call "check_content_type" [x, y]; let _ ← call "check_exc_info" [e]
      let _ ← meth a.started "append" [.none]; call "WriteWrapper" [← callV a.start a.args]
    else raise (assertT "No keyword arguments allowed")
  match a.args with
  | [x, y] => go x y .none
  | [x, y, e] => go x y e
  | _ => raise (assertX (cs "Invalid number of arguments: " ++ t))
/-- e is None when the third argument is left out. -/
def StartWrapperAt (a : StartedArgs) (w : World) (s : S) (y : R V) : Prop := RepW w y .whole (V.list a.args) s fun t s =>
  ((∀ x h e, a.args ≠ [x, h] ∧ a.args ≠ [x, h, e]) → y = (.error (builtinX "AssertionError" [] (cs "Invalid number of arguments: " ++ t)), s)) ∧ ∀ x h e, (a.args = [x, h] ∧ e = .none ∨ a.args = [x, h, e]) →
    (¬a.kw = [] → y = (.error (builtinX "AssertionError" [] (cs "No keyword arguments allowed")), s)) ∧ (a.kw = [] → On (w.ask "check_status" [x] s) y fun _ s => On (w.ask "check_headers" [h] s) y fun _ s => On (w.ask "check_content_type" [x, h] s) y fun _ s =>
      On (w.ask "check_exc_info" [e] s) y fun _ s => Meth a.started "append" [.none] w s y fun _ s => Called a.start a.args [] w s y fun r s => On (w.ask "WriteWrapper" [r] s) y fun v s => y = (.ok v, s))
theorem startWrapper_iff {a w s y} : StartWrapperAt a w s y ↔ y = startWrapper a w s := by
  unfold StartWrapperAt startWrapper; rw [bind_run]; refine repW_iff fun t s => ?_
  have go : ∀ x h e : V, ((¬a.kw = [] → y = (.error (builtinX "AssertionError" [] (cs "No keyword arguments allowed")), s)) ∧ (a.kw = [] → On (w.ask "check_status" [x] s) y fun _ s => On (w.ask "check_headers" [h] s) y fun _ s => On (w.ask "check_content_type" [x, h] s) y fun _ s =>
      On (w.ask "check_exc_info" [e] s) y fun _ s => Meth a.started "append" [.none] w s y fun _ s => Called a.start a.args [] w s y fun r s => On (w.ask "WriteWrapper" [r] s) y fun v s => y = (.ok v, s))) ↔ y = (if a.kw = [] then do
      let _ ← call "check_status" [x]; let _ ← call "check_headers" [h]; let _ ← call "check_content_type" [x, h]; let _ ← call "check_exc_info" [e]
      let _ ← meth a.started "append" [.none]; call "WriteWrapper" [← callV a.start a.args]
    else raise (assertT "No keyword arguments allowed") : M V) w s := fun x h e => by
    rw [ite_run]; refine and_comm.trans (if_iff ?_ Iff.rfl); simp only [bind_run]
    exact on_iff fun _ _ => on_iff fun _ _ => on_iff fun _ _ => on_iff fun _ _ => meth_iff fun _ _ => called_iff fun _ _ => ask_end
  obtain ⟨start, started, args, kw⟩ := a
  rcases args with _ | ⟨x, _ | ⟨h, _ | ⟨e, _ | ⟨_, _⟩⟩⟩⟩
  case cons.cons.nil => exact Iff.trans ⟨fun g => g.2 x h .none (.inl ⟨rfl, rfl⟩), fun g => ⟨fun q => absurd rfl (q x h .none).1, fun _ _ _ q => by rcases q with ⟨q, rfl⟩ | q <;> cases q; exact g⟩⟩ (go x h .none)
  case cons.cons.cons.nil => exact Iff.trans ⟨fun g => g.2 x h e (.inr rfl), fun g => ⟨fun q => absurd rfl (q x h e).2, fun _ _ _ q => by rcases q with ⟨q, rfl⟩ | q <;> cases q; exact g⟩⟩ (go x h e)
  all_goals exact ⟨fun g => g.1 (by simp), fun g => ⟨fun _ => g, fun _ _ _ q => by simp at q⟩⟩

/-! ### InputWrapper (:191-221) -/
def wrap1 (n : String) (a : V × V) : M V := do let _ ← setV a.1 n a.2; return .none
def Wrap1At (n : String) (a : V × V) (w : World) (s : S) (y : R V) : Prop := Put a.1 n a.2 w s y fun s => y = (.ok .none, s)
theorem wrap1_iff {n a w s y} : Wrap1At n a w s y ↔ y = wrap1 n a w s := by unfold Wrap1At wrap1; steps2
def plainX : X := assertX []
/-- read and readline: a is self and the arguments. -/
def readW (ok : Nat → Bool) (n : String) (a : V × List V) : M V := if ok a.2.length = true then do let v ← meth (← readP a.1 "input") n a.2; if isB v = true then return v else raise plainX else raise plainX
def ReadWAt (Ok : Nat → Prop) (n : String) (a : V × List V) (w : World) (s : S) (y : R V) : Prop := (¬Ok a.2.length → y = (.error (builtinX "AssertionError" [] []), s)) ∧ (Ok a.2.length → ReadP a.1 "input" w s y fun i s => Meth i n a.2 w s y fun v s =>
  ((∃ t, v = bytesV t) → y = (.ok v, s)) ∧ (¬(∃ t, v = bytesV t) → y = (.error (builtinX "AssertionError" [] []), s)))
theorem readW_iff {Ok ok n a w s y} (h : ∀ m, Ok m ↔ ok m = true) : ReadWAt Ok n a w s y ↔ y = readW ok n a w s := by
  unfold ReadWAt readW; rw [h, ite_run]; refine and_comm.trans (if_iff ?_ Iff.rfl); simp only [bind_run, ite_run, isB_iff]; exact readP_iff fun _ _ => meth_iff fun _ _ => if_iff Iff.rfl Iff.rfl
def read1 := readW (fun n => n == 1) "read"
def Read1At := ReadWAt (· = 1) "read"
theorem read1_iff {a w s y} : Read1At a w s y ↔ y = read1 a w s := readW_iff fun _ => beq_iff_eq.symm
def line1 := readW (fun n => decide (n ≤ 1)) "readline"
def Line1At := ReadWAt (· ≤ 1) "readline"
theorem line1_iff {a w s y} : Line1At a w s y ↔ y = line1 a w s := readW_iff fun _ => decide_eq_true_iff.symm
def linesW (a : V × List V) : M V := if a.2.length ≤ 1 then do
    let v ← meth (← readP a.1 "input") "readlines" a.2
    match listIn v with | some l => if l.all isB = true then return v else raise plainX | none => raise plainX
  else raise plainX
def LinesWAt (a : V × List V) (w : World) (s : S) (y : R V) : Prop := (a.2.length ≤ 1 → ReadP a.1 "input" w s y fun i s => Meth i "readlines" a.2 w s y fun v s => (∀ l, listIn v = some l → ((∀ x ∈ l, ∃ t, x = bytesV t) → y = (.ok v, s)) ∧ (¬(∀ x ∈ l, ∃ t, x = bytesV t) → y = (.error (builtinX "AssertionError" [] []), s))) ∧
  (listIn v = none → y = (.error (builtinX "AssertionError" [] []), s))) ∧ (¬a.2.length ≤ 1 → y = (.error (builtinX "AssertionError" [] []), s))
theorem linesW_iff {a w s y} : LinesWAt a w s y ↔ y = linesW a w s := by
  unfold LinesWAt linesW; rw [ite_run]; refine if_iff ?_ Iff.rfl; simp only [bind_run]; refine readP_iff fun _ _ => meth_iff fun v _ => ?_
  rw [opt_two]; cases listIn v with
  | none => exact Iff.rfl
  | some l => dsimp only; rw [ite_run, show (∀ x ∈ l, ∃ t, x = bytesV t) ↔ l.all isB = true by simp only [List.all_eq_true, isB_iff]]; exact if_iff Iff.rfl Iff.rfl
/-- One turn of the generator __iter__: the line that is given, or none at the end -/
def lineTurn (o : V) : M (Option V) := noStopM do let r ← meth o "readline"; if (← truthM r) = true then return some r else return none
/-- What the call number n of next() gives, with 0 for the first one: a generator that is through has nothing more. -/
def lineNext : Nat → V → M V
  | 0, o => fun w s => match lineTurn o w s with | (.ok (some r), s) => (.ok r, s) | (.ok none, s) => (.error noMoreX, s) | (.error e, s) => (.error e, s)
  | n + 1, o => fun w s => match lineTurn o w s with | (.ok (some _), s) => lineNext n o w s | (_, s) => (.error noMoreX, s)
def LineNextAt (o : V) (w : World) : Nat → S → R V → Prop := fun n s y => ∀ x : R (Option V), (Meth o "readline" [] w s x fun r s => Truth r w s x fun b s => (b = true → x = (.ok (some r), s)) ∧ (¬b = true → x = (.ok none, s))) → ∀ z, NoStop x z →
  match n with
  | 0 => (∀ r s, z = (.ok (some r), s) → y = (.ok r, s)) ∧ (∀ s, z = (.ok none, s) → y = (.error (builtinX "StopIteration" [] []), s)) ∧ ∀ e s, z = (.error e, s) → y = (.error e, s)
  | n + 1 => (∀ r s, z = (.ok (some r), s) → LineNextAt o w n s y) ∧ (∀ s, z = (.ok none, s) → y = (.error (builtinX "StopIteration" [] []), s)) ∧ ∀ e s, z = (.error e, s) → y = (.error (builtinX "StopIteration" [] []), s)
theorem lineNext_iff {o w} : ∀ {n s y}, LineNextAt o w n s y ↔ y = lineNext n o w s := by
  have turn : ∀ {s} {P : R (Option V) → Prop}, (∀ x : R (Option V), (Meth o "readline" [] w s x fun r s => Truth r w s x fun b s => (b = true → x = (.ok (some r), s)) ∧ (¬b = true → x = (.ok none, s))) → ∀ z, NoStop x z → P z) ↔ P (lineTurn o w s) := fun {s P} => by
    have e : ∀ x : R (Option V), (Meth o "readline" [] w s x fun r s => Truth r w s x fun b s => (b = true → x = (.ok (some r), s)) ∧ (¬b = true → x = (.ok none, s))) ↔ x = (do let r ← meth o "readline"; if (← truthM r) = true then return some r else return none : M (Option V)) w s := fun x => by
      simp only [bind_run, ite_run]; exact meth_iff fun _ _ => truth_iff fun _ _ => if_iff Iff.rfl Iff.rfl
    constructor
    · intro g; exact g _ ((e _).2 rfl) _ (noStop_iff.2 rfl)
    · intro g x hx z hz; rw [noStop_iff.1 hz, (e x).1 hx]; exact g
  intro n; induction n with
  | zero =>
    intro s y; unfold LineNextAt lineNext
    refine turn.trans ?_
    rcases lineTurn o w s with ⟨_ | _ | r, s1⟩ <;> dsimp only
    · exact ⟨fun g => g.2.2 _ _ rfl, fun g => ⟨fun _ _ q => (by cases q), fun _ q => (by cases q), fun _ _ q => by cases q; exact g⟩⟩
    · exact ⟨fun g => g.2.1 _ rfl, fun g => ⟨fun _ _ q => (by cases q), fun _ q => (by cases q; exact g), fun _ _ q => by cases q⟩⟩
    · exact ⟨fun g => g.1 _ _ rfl, fun g => ⟨fun _ _ q => (by cases q; exact g), fun _ q => (by cases q), fun _ _ q => by cases q⟩⟩
  | succ n ih =>
    intro s y; unfold LineNextAt lineNext
    refine turn.trans ?_
    rcases lineTurn o w s with ⟨_ | _ | r, s1⟩ <;> dsimp only
    · exact ⟨fun g => g.2.2 _ _ rfl, fun g => ⟨fun _ _ q => (by cases q), fun _ q => (by cases q), fun _ _ q => by cases q; exact g⟩⟩
    · exact ⟨fun g => g.2.1 _ rfl, fun g => ⟨fun _ _ q => (by cases q), fun _ q => (by cases q; exact g), fun _ _ q => by cases q⟩⟩
    · exact ⟨fun g => ih.1 (g.1 _ _ rfl), fun g => ⟨fun _ _ q => (by cases q; exact ih.2 g), fun _ q => (by cases q), fun _ _ q => by cases q⟩⟩
def noClose (t : String) (_ : V) : M V := raise (assertT t)
def NoCloseAt (t : String) (_ : V) (_ : World) (s : S) (y : R V) : Prop := y = (.error (builtinX "AssertionError" [] (cs t)), s)
theorem noClose_iff {t a w s y} : NoCloseAt t a w s y ↔ y = noClose t a w s := Iff.rfl

/-! ### ErrorWrapper and WriteWrapper (:223-249) -/
def errWrite (a : V × V) : M V := textOr a.2 (fun _ => do let _ ← meth (← readP a.1 "errors") "write" [a.2]; return .none) (raise plainX)
def ErrWriteAt (a : V × V) (w : World) (s : S) (y : R V) : Prop := TextOr a.2 (fun _ => ReadP a.1 "errors" w s y fun e s => Meth e "write" [a.2] w s y fun _ s => y = (.ok .none, s)) (y = (.error (builtinX "AssertionError" [] []), s))
theorem errWrite_iff {a w s y} : ErrWriteAt a w s y ↔ y = errWrite a w s := textOr_iff (fun _ => by simp only [bind_run]; exact readP_iff fun _ _ => meth_iff fun _ _ => Iff.rfl) Iff.rfl
def errFlush (o : V) : M V := do let _ ← meth (← readP o "errors") "flush"; return .none
def ErrFlushAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "errors" w s y fun e s => Meth e "flush" [] w s y fun _ s => y = (.ok .none, s)
theorem errFlush_iff {a w s y} : ErrFlushAt a w s y ↔ y = errFlush a w s := by unfold ErrFlushAt errFlush; steps2
/-- Where the loop of writelines() is: before the rest of a tuple, a text or bytes, which cannot change; before member i of a list or bytearray, or key i of a dict that had `size` keys at the beginning; or in an iterator -/
inductive Walk | fixed (l : List V) | live (size : Option Nat) (i : Nat) | iter (i : V)
/-- What is in seq at this moment. Its members can change while the lines are written: then what it holds now is in the state under the name seq. -/
def nowIn (v : V) (s : S) : List V := let v := (s.attrs (cs "seq")).getD v; match rawIn v with | some t => t.map fun c : Nat => .int c | none => (itemsU v).getD []
def walkM (v : V) : M Walk := fun w s =>
  if kindName v = cs "float" then (.error (typeX (cs "'float' object is not iterable")), s)
  else if kindName v = cs "dict" then (.ok (.live (some (nowIn v s).length) 0), s)
  else if kindName v = cs "list" ∨ kindName v = cs "bytearray" then (.ok (.live none 0), s)
  else match rawIn v with
    | some t => (.ok (.fixed (t.map fun c : Nat => .int c)), s)
    | none => Then (iterLeft v w s) fun l s => match l with | .inl l => (.ok (.fixed l), s) | .inr i => (.ok (.iter i), s)
def wroteL (o v : V) (l : Walk) : M (Option Walk ⊕ V) := do let _ ← meth o "write" [v]; return .inl (some l)
def dictSizeX : X := builtinX "RuntimeError" [] (cs "dictionary changed size during iteration")
/-- One turn of writelines: none is the beginning. -/
def linesStep (a : V × V) : Option Walk → M (Option Walk ⊕ V)
  | none => do return .inl (some (← walkM a.2))
  | some (.fixed []) => return .inr .none
  | some (.fixed (v :: l)) => wroteL a.1 v (.fixed l)
  | some (.live n i) => fun w s => if n ≠ none ∧ n ≠ some (nowIn a.2 s).length then (.error dictSizeX, s) else match (nowIn a.2 s)[i]? with | none => (.ok (.inr .none), s) | some v => wroteL a.1 v (.live n (i + 1)) w s
  | some (.iter i) => do match ← tryE (call "next" [i]) ["StopIteration"] with | .inl _ => return .inr .none | .inr v => wroteL a.1 v (.iter i)
def WalkAt {β : Type} (v : V) (w : World) (s : S) (y : R β) (K : Walk → S → Prop) : Prop :=
  (kindName v = cs "float" → y = (.error (builtinX "TypeError" [] (cs "'float' object is not iterable")), s)) ∧ (¬kindName v = cs "float" →
  (kindName v = cs "dict" → K (.live (some (nowIn v s).length) 0) s) ∧ (¬kindName v = cs "dict" →
  (kindName v = cs "list" ∨ kindName v = cs "bytearray" → K (.live none 0) s) ∧ (¬(kindName v = cs "list" ∨ kindName v = cs "bytearray") →
  (∀ t, rawIn v = some t → K (.fixed (t.map fun c : Nat => .int c)) s) ∧ (rawIn v = none → IterLeft v w s y fun l s => (∀ m, l = .inl m → K (.fixed m) s) ∧ ∀ i, l = .inr i → K (.iter i) s))))
theorem walk_iff {β : Type} {v w s} {y : R β} {K} {k : Walk → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : WalkAt v w s y K ↔ y = Then (walkM v w s) k := by
  unfold WalkAt walkM; rw [then_ite, then_ite, then_ite]; refine if_iff Iff.rfl (if_iff (h _ _) (if_iff (h _ _) ?_))
  rw [opt_two]; cases rawIn v with
  | some t => exact h _ _
  | none =>
    dsimp only; rw [then_then]; refine iterLeft_iff fun l s => ?_; rcases l with m | i
    · exact ⟨fun g => (h _ _).1 (g.1 m rfl), fun g => ⟨fun _ q => (by cases q; exact (h _ _).2 g), fun _ q => by cases q⟩⟩
    · exact ⟨fun g => (h _ _).1 (g.2 i rfl), fun g => ⟨fun _ q => (by cases q), fun _ q => by cases q; exact (h _ _).2 g⟩⟩
def WroteL (o v : V) (l : Walk) (w : World) (s : S) (x : R (Option Walk ⊕ V)) : Prop := Meth o "write" [v] w s x fun _ s => x = (.ok (.inl (some l)), s)
def LinesStepAt (a : V × V) (w : World) (l : Option Walk) (s : S) (x : R (Option Walk ⊕ V)) : Prop := (l = none → WalkAt a.2 w s x fun l s => x = (.ok (.inl (some l)), s)) ∧ (l = some (.fixed []) → x = (.ok (.inr .none), s)) ∧
  (∀ v r, l = some (.fixed (v :: r)) → WroteL a.1 v (.fixed r) w s x) ∧
  (∀ n i, l = some (.live n i) → (n ≠ none ∧ n ≠ some (nowIn a.2 s).length → x = (.error (builtinX "RuntimeError" [] (cs "dictionary changed size during iteration")), s)) ∧ (¬(n ≠ none ∧ n ≠ some (nowIn a.2 s).length) →
    ((nowIn a.2 s)[i]? = none → x = (.ok (.inr .none), s)) ∧ ∀ v, (nowIn a.2 s)[i]? = some v → WroteL a.1 v (.live n (i + 1)) w s x)) ∧
  ∀ i, l = some (.iter i) → Or (w.ask "next" [i] s) ["StopIteration"] x (fun _ s => x = (.ok (.inr .none), s)) fun v s => WroteL a.1 v (.iter i) w s x
theorem wroteL_iff {o v l w s x} : WroteL o v l w s x ↔ x = wroteL o v l w s := by unfold WroteL wroteL; rw [bind_run]; exact meth_iff fun _ _ => Iff.rfl
theorem linesStep_iff {a w l s x} : LinesStepAt a w l s x ↔ x = linesStep a l w s := by
  unfold LinesStepAt; rcases l with _ | ⟨_ | ⟨v, l⟩⟩ | ⟨n, i⟩ | i
  · refine Iff.trans ⟨fun g => g.1 rfl, fun g => ⟨fun _ => g, fun e => (by cases e), fun _ _ e => (by cases e), fun _ _ e => (by cases e), fun _ e => by cases e⟩⟩ ?_
    unfold linesStep; dsimp only; rw [bind_run]; exact walk_iff fun _ _ => Iff.rfl
  · exact ⟨fun g => g.2.1 rfl, fun g => ⟨fun e => (by cases e), fun _ => g, fun _ _ e => (by cases e), fun _ _ e => (by cases e), fun _ e => by cases e⟩⟩
  · exact Iff.trans ⟨fun g => g.2.2.1 v l rfl, fun g => ⟨fun e => (by cases e), fun e => (by cases e), fun _ _ e => (by cases e; exact g), fun _ _ e => (by cases e), fun _ e => by cases e⟩⟩ wroteL_iff
  · refine Iff.trans ⟨fun g => g.2.2.2.1 n i rfl, fun g => ⟨fun e => (by cases e), fun e => (by cases e), fun _ _ e => (by cases e), fun _ _ e => (by cases e; exact g), fun _ e => by cases e⟩⟩ ?_
    unfold linesStep; dsimp only; refine if_iff Iff.rfl ?_
    cases (nowIn a.2 s)[i]? with
    | none => exact ⟨fun g => g.1 rfl, fun g => ⟨fun _ => g, fun _ e => by cases e⟩⟩
    | some v => exact Iff.trans ⟨fun g => g.2 v rfl, fun g => ⟨fun e => (by cases e), fun _ e => by cases e; exact g⟩⟩ wroteL_iff
  · refine Iff.trans ⟨fun g => g.2.2.2.2 i rfl, fun g => ⟨fun e => (by cases e), fun e => (by cases e), fun _ _ e => (by cases e), fun _ _ e => (by cases e), fun _ e => by cases e; exact g⟩⟩ ?_
    unfold linesStep; dsimp only; rw [bind_run, tryE_run]; exact or_iff (fun _ _ => Iff.rfl) fun _ _ => wroteL_iff
def writeLines (a : V × V) (n : Nat) : World → S → Option (R V) := loopM (linesStep a) n none
def writeCall (a : V × V) : M V := if isB a.2 = true then do let _ ← callV (← readP a.1 "writer") [a.2]; return .none else raise plainX
def WriteCallAt (a : V × V) (w : World) (s : S) (y : R V) : Prop := ((∃ t, a.2 = bytesV t) → ReadP a.1 "writer" w s y fun f s => Called f [a.2] [] w s y fun _ s => y = (.ok .none, s)) ∧ (¬(∃ t, a.2 = bytesV t) → y = (.error (builtinX "AssertionError" [] []), s))
theorem writeCall_iff {a w s y} : WriteCallAt a w s y ↔ y = writeCall a w s := by unfold WriteCallAt writeCall; rw [isB_iff, ite_run]; refine if_iff ?_ Iff.rfl; simp only [bind_run]; exact readP_iff fun _ _ => called_iff fun _ _ => Iff.rfl

/-! ### PartialIteratorWrapper and IteratorWrapper (:251-293) -/
def partIter (o : V) : M V := do call "IteratorWrapper" [← readP o "iterator", .none]
def PartIterAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "iterator" w s y fun i s => On (w.ask "IteratorWrapper" [i, .none] s) y fun v s => y = (.ok v, s)
theorem partIter_iff {o w s y} : PartIterAt o w s y ↔ y = partIter o w s := by unfold PartIterAt partIter; simp only [bind_run]; exact readP_iff fun _ _ => ask_end
/-- `iter(v)`: None, a bool and an int cannot be gone through; each other value is asked. -/
def iterOf (v : V) : M V := if plain v = true ∧ itemsU v = none then raise (iterX v) else call "iter" [v]
def iterInit (a : V × V × V) : M V := do
  let _ ← setV a.1 "original_iterator" a.2.1; let _ ← setV a.1 "iterator" (← iterOf a.2.1); let _ ← setV a.1 "closed" (.bool false); let _ ← setV a.1 "check_start_response" a.2.2; return .none
def IterInitAt (a : V × V × V) (w : World) (s : S) (y : R V) : Prop := Put a.1 "original_iterator" a.2.1 w s y fun s =>
  (plain a.2.1 = true ∧ itemsU a.2.1 = none → y = (.error (typeX (cs "'" ++ (typeName a.2.1 ++ cs "' object is not iterable"))), s)) ∧ (¬(plain a.2.1 = true ∧ itemsU a.2.1 = none) → On (w.ask "iter" [a.2.1] s) y fun i s =>
    Put a.1 "iterator" i w s y fun s => Put a.1 "closed" (.bool false) w s y fun s => Put a.1 "check_start_response" a.2.2 w s y fun s => y = (.ok .none, s))
theorem iterInit_iff {a w s y} : IterInitAt a w s y ↔ y = iterInit a w s := by
  unfold IterInitAt iterInit iterOf; simp only [bind_run, ite_run, then_ite]
  exact put_iff fun _ _ => if_iff Iff.rfl (on_iff fun _ _ => put_iff fun _ _ => put_iff fun _ _ => put_iff fun _ _ => Iff.rfl)
def earlyT : T := cs "The application returns and we started iterating over its body, but start_response has not yet been called"
def iterNext (o : V) : M V := do
  if (← truthM (← readP o "closed")) = true then raise (assertT "Iterator read after closed")
  else do
    let v ← call "next" [← readP o "iterator"]
    if isB v = true then do
      if (← readP o "check_start_response") = .none then return v
      else do if (← truthM (← readP o "check_start_response")) = true then do let _ ← setV o "check_start_response" .none; return v else raise (assertX earlyT)
    else do let r ← repA v; raise (assertX (cs "Iterator yielded non-bytestring (" ++ (r ++ cs ")")))
def IterNextAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "closed" w s y fun c s => Truth c w s y fun b s => (b = true → y = (.error (builtinX "AssertionError" [] (cs "Iterator read after closed")), s)) ∧
  (¬b = true → ReadP o "iterator" w s y fun i s => On (w.ask "next" [i] s) y fun v s =>
    ((∃ t, v = bytesV t) → ReadP o "check_start_response" w s y fun c s => (c = .none → y = (.ok v, s)) ∧ (¬c = .none → ReadP o "check_start_response" w s y fun c s => Truth c w s y fun b s => (b = true → Put o "check_start_response" .none w s y fun s => y = (.ok v, s)) ∧
      (¬b = true → y = (.error (builtinX "AssertionError" [] (cs "The application returns and we started iterating over its body, but start_response has not yet been called")), s)))) ∧
    (¬(∃ t, v = bytesV t) → RepW w y .whole v s fun r s => y = (.error (builtinX "AssertionError" [] (cs "Iterator yielded non-bytestring (" ++ (r ++ cs ")"))), s)))
theorem iterNext_iff {o w s y} : IterNextAt o w s y ↔ y = iterNext o w s := by
  unfold IterNextAt iterNext; simp only [bind_run, ite_run, isB_iff]
  exact readP_iff fun _ _ => truth_iff fun _ _ => if_iff Iff.rfl (readP_iff fun _ _ => on_iff fun _ _ => if_iff (readP_iff fun _ _ => if_iff Iff.rfl (readP_iff fun _ _ => truth_iff fun _ _ => if_iff (put_iff fun _ _ => Iff.rfl) Iff.rfl)) (repW_iff fun _ _ => Iff.rfl))
def iterClose (o : V) : M V := do
  let _ ← setV o "closed" (.bool true)
  if (← closes (← readP o "original_iterator")) = true then do let _ ← shutM (← readP o "original_iterator"); return .none else return .none
def IterCloseAt (o : V) (w : World) (s : S) (y : R V) : Prop := Put o "closed" (.bool true) w s y fun s => ReadP o "original_iterator" w s y fun v s => Closes v w s y fun b s => (b = true → ReadP o "original_iterator" w s y fun v s => Shut v w s y fun _ s => y = (.ok .none, s)) ∧ (¬b = true → y = (.ok .none, s))
theorem iterClose_iff {o w s y} : IterCloseAt o w s y ↔ y = iterClose o w s := by unfold IterCloseAt iterClose; simp only [bind_run, ite_run]; exact put_iff fun _ _ => readP_iff fun _ _ => closes_iff fun _ _ => if_iff (readP_iff fun _ _ => shut_iff fun _ _ => Iff.rfl) Iff.rfl
def unclosed : T := cs "Iterator garbage collected without being closed"
def iterDel (o : V) : M V := do
  let last : M V := do if (← truthM (← readP o "closed")) = true then return .none else raise (assertX unclosed)
  if (← truthM (← readP o "closed")) = true then last else do let _ ← meth (← readP (cls "sys") "stderr") "write" [.str unclosed]; last
def IterDelAt (o : V) (w : World) (s : S) (y : R V) : Prop :=
  let Last : S → Prop := fun s => ReadP o "closed" w s y fun c s => Truth c w s y fun b s => (b = true → y = (.ok .none, s)) ∧ (¬b = true → y = (.error (builtinX "AssertionError" [] (cs "Iterator garbage collected without being closed")), s))
  ReadP o "closed" w s y fun c s => Truth c w s y fun b s => (b = true → Last s) ∧ (¬b = true → ReadP (.meth (cs "sys")) "stderr" w s y fun e s => Meth e "write" [.str (cs "Iterator garbage collected without being closed")] w s y fun _ s => Last s)
theorem iterDel_iff {o w s y} : IterDelAt o w s y ↔ y = iterDel o w s := by
  unfold IterDelAt iterDel; simp only [bind_run, ite_run]; refine readP_iff fun _ _ => truth_iff fun _ _ => if_iff ?_ (readP_iff fun _ _ => meth_iff fun _ _ => ?_) <;> exact readP_iff fun _ _ => truth_iff fun _ _ => if_iff Iff.rfl Iff.rfl
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh
