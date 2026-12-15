import PyLean.CoreLibs.Warn.Depr

/-!
Properties of `deprecated.__init__`, `deprecated.__call__` (with the functions it installs) and
`_deprecated` (Lib/_py_warnings.py:782-892), for every argument and environment.
-/

namespace PyLean.CoreLibs.Warn.Depr

open PyLean PyLean.CoreLibs.Warn PyLean.CoreLibs.Warn.Fmt

/-! ## `deprecated.__init__` -/

/-- `deprecated(message, category=..., stacklevel=...)` accepts exactly the `str` instances (a
`str`, a `str` subclass, an object whose `__class__` claims `str`), storing the three arguments
unchanged and checking neither `category` nor `stacklevel`; any other message raises
`TypeError("Expected an object of type str for 'message', not '<type name>'")`, and an exception
from the `isinstance` check propagates. -/
def DeprInitSpec : Prop :=
  ∀ (M : MsgE) (message category stacklevel : O),
    deprInit M message category stacklevel =
      (isStrO M message).bind fun b =>
        if b then .ok ⟨message, category, stacklevel⟩
        else .error (.typeError ("Expected an object of type str for 'message', not " ++
          reprS (typeNameO M message)))

theorem deprInit_proven : DeprInitSpec := by
  intro M message category stacklevel
  unfold deprInit
  simp only [bind, Except.bind, pure, Except.pure]
  cases isStrO M message with
  | error e => rfl
  | ok b => cases b <;> rfl

/-! ## `deprecated.__call__` and what it installs -/

/-- `deprecated(msg, category=c, stacklevel=n)(arg)`:
* with `category=None`, only `arg.__deprecated__ = msg`, and `arg` itself is returned (no warning
  at runtime, as documented), for any `arg`;
* otherwise, for a class (`isinstance(arg, type)`, whose exception propagates): `arg.__new__` is
  read and wrapped, replaced, then `__init_subclass__` is wrapped (the class's own one, unwrapped
  from a bound method through `__func__`, when `"__init_subclass__" in arg.__dict__`; else the
  inherited one through `super`) and replaced, then `arg.__deprecated__ = msg`, and `arg` itself
  is returned; for another callable, a wrapper (`functools.wraps(arg)`) marked a coroutine
  function exactly when `inspect.iscoroutinefunction(arg)`, after `arg.__deprecated__ = msg`;
  for anything else, `TypeError` naming `repr(arg)`;
* the installed `__new__` warns only when called for `arg` itself (instantiating a subclass does
  not warn), then calls the original `__new__` with every argument, or, when that is
  `object.__new__`, raises `TypeError("<name>() takes no arguments")` for arguments the class's
  `__init__` (`object.__init__`) would not accept and otherwise calls it with `cls` alone;
* the installed `__init_subclass__` and the wrapper warn on every call, then forward it;
* every warning is `_wm.warn(msg, category=c, stacklevel=n + 1)`, `n + 1` computed at call time (an
  int `n` gives `n + 1`; `None` and a str raise `TypeError`).
Every step's exception propagates, after the earlier steps' effects. -/
def DepCallSpec : Prop :=
  (∀ (A : ArgE) (d : Dep), d.category = .none → depCall A d = A.setDep.map fun _ => .same) ∧
  (∀ (A : ArgE) (d : Dep), d.category ≠ .none →
    depCall A d = A.isType.bind fun t =>
      if t then
        A.getNew.bind fun orig => (A.wraps orig).bind fun _ => A.setNew.bind fun _ =>
          (A.ownInitSub.bind fun own =>
            if own then A.getInitSub.bind fun f => (A.isMethod f).bind fun bm =>
              (if bm then A.func f else .ok f).bind fun g => (A.wraps g).map fun _ => ISub.own g
            else .ok ISub.inherited).bind fun isub =>
          A.setInitSub.bind fun _ => A.setDep.map fun _ => DOut.cls orig isub
      else if A.callable then
        A.wrapsArg.bind fun _ => A.isCoroFn.bind fun c => A.setDep.map fun _ => DOut.wrapper c
      else A.repr.bind fun r => .error (.typeError
        ("@deprecated decorator with non-None category must be applied to a class or callable, not " ++ r))) ∧
  (∀ (W : WarnE) (d : Dep) (arg orig objNew cls : Nat) (hasArgs : Bool) (N : NewE),
    newCall W d arg orig objNew cls hasArgs N =
      (if cls = arg then warnStep W d else .ok ()).bind fun _ =>
        if orig ≠ objNew then N.callOrig true
        else N.initIsObj.bind fun io =>
          if io ∧ hasArgs then N.name.bind fun n => .error (.typeError (n ++ "() takes no arguments"))
          else N.callOrig false) ∧
  (∀ (W : WarnE) (d : Dep) (fwd : Py O), fwdCall W d fwd = (warnStep W d).bind fun _ => fwd) ∧
  (∀ (W : WarnE) (d : Dep),
    warnStep W d = ((match d.stacklevel with
      | .int n => .ok (.int (n + 1))
      | .none => .error (.typeError "unsupported operand type(s) for +: 'NoneType' and 'int'")
      | .str _ => .error (.typeError "can only concatenate str (not \"int\") to str")
      | .obj k => W.add k : Py O)).bind (W.warn d.message d.category))

theorem depCall_proven : DepCallSpec := by
  refine ⟨fun A d h => ?_, fun A d h => ?_, fun W d arg orig objNew cls hasArgs N => ?_,
    fun W d fwd => ?_, fun W d => ?_⟩
  · unfold depCall; simp only [h, ite_true, bind, Except.bind, pure, Except.pure, Except.map]
  · unfold depCall
    simp only [h, ite_false, bind, Except.bind, pure, Except.pure, Except.map, throw, throwThe,
      MonadExceptOf.throw]
    repeat' split
    all_goals (first | rfl | simp_all)
  · unfold newCall
    simp only [bind, Except.bind, pure, Except.pure]
    by_cases hc : cls = arg
    · simp only [hc, ite_true]
      cases warnStep W d with
      | error e => rfl
      | ok u =>
        simp only
        by_cases ho : orig ≠ objNew
        · simp [ho]
        · simp only [ho, ite_false]
          cases N.initIsObj with
          | error e => rfl
          | ok io => cases io <;> cases hasArgs <;> simp [throw, throwThe, MonadExceptOf.throw] <;>
              cases N.name <;> rfl
    · simp only [hc, ite_false]
      by_cases ho : orig ≠ objNew
      · simp [ho]
      · simp only [ho, ite_false]
        cases N.initIsObj with
        | error e => rfl
        | ok io => cases io <;> cases hasArgs <;> simp [throw, throwThe, MonadExceptOf.throw] <;>
            cases N.name <;> rfl
  · unfold fwdCall; rfl
  · unfold warnStep addOne
    cases d.stacklevel <;> rfl

/-! ## `_deprecated` -/

theorem tupGt_iff : ∀ (a b : List Int), tupGt a b = true ↔ b < a
  | x :: xs, y :: ys => by
    rw [List.cons_lt_cons_iff]
    by_cases h : x = y
    · subst h; simp [tupGt, tupGt_iff xs ys]
    · have : y ≠ x := fun e => h e.symm
      simp [tupGt, h, this]
  | _ :: _, [] => by simp [tupGt, List.nil_lt_cons]
  | [], b => by simp [tupGt, List.not_lt_nil]

/-- `_deprecated(name, message, remove=remove, _version=v)`: `remove[0]` and `remove[1]` are
formatted first (`IndexError` for a tuple shorter than two, the 4300-digit `ValueError` for a huge
int); then, as the docstring says, `RuntimeError("'<name>' was slated for removal after Python
<remove> alpha")` when `remove` is older than `v[:2]` (Python's tuple order, which is Lean's
lexicographic order on lists of ints) or equal to it while `v` is past the alpha; otherwise the
message (`_DEPRECATED_MSG`, or `message.format(name=..., remove=...)`) is warned as a
`DeprecationWarning` with stacklevel 3. -/
def DeprecatedFnSpec : Prop :=
  ∀ (warn : String → String → Int → Py Unit) (name : String) (message : DMsg) (remove : List Int) (v : Ver),
    deprecated_ warn name message remove v =
      match remove with
      | [] => .error (.indexError "tuple index out of range")
      | [r0] => (intStr r0).bind fun _ => .error (.indexError "tuple index out of range")
      | r0 :: r1 :: _ => (intStr r0).bind fun s0 => (intStr r1).bind fun s1 =>
        if remove < [v.major, v.minor] ∨ (remove = [v.major, v.minor] ∧ v.level ≠ "alpha") then
          .error (.named "RuntimeError" (reprS name ++ " was slated for removal after Python " ++ s0 ++ "." ++
            s1 ++ " alpha"))
        else
          ((match message with
            | .dflt => .ok (reprS name ++ " is deprecated and slated for removal in Python " ++ s0 ++ "." ++ s1)
            | .custom f => f name (s0 ++ "." ++ s1) : Py String)).bind fun msg => warn msg "DeprecationWarning" 3

theorem deprecated_proven : DeprecatedFnSpec := by
  intro warn name message remove v
  unfold deprecated_
  match remove with
  | [] => rfl
  | [r0] =>
    simp only [tupIdx, bind, Except.bind, List.getElem?_cons_zero, List.getElem?_cons_succ, List.getElem?_nil]
  | r0 :: r1 :: rest =>
    simp only [tupIdx, bind, Except.bind, List.getElem?_cons_zero, List.getElem?_cons_succ]
    cases intStr r0 with
    | error e => rfl
    | ok s0 =>
      simp only
      cases intStr r1 with
      | error e => rfl
      | ok s1 =>
        simp only
        have hg := tupGt_iff [v.major, v.minor] (r0 :: r1 :: rest)
        by_cases hc : r0 :: r1 :: rest < [v.major, v.minor] ∨
            (r0 :: r1 :: rest = [v.major, v.minor] ∧ v.level ≠ "alpha")
        · have : (tupGt [v.major, v.minor] (r0 :: r1 :: rest) ||
              ([v.major, v.minor] == r0 :: r1 :: rest && v.level != "alpha")) = true := by
            rcases hc with hc | ⟨he, hl⟩
            · simp [hg.mpr hc]
            · simp [he, hl]
          simp only [this, ite_true, hc, throw, throwThe, MonadExceptOf.throw, String.append_assoc]
        · have : (tupGt [v.major, v.minor] (r0 :: r1 :: rest) ||
              ([v.major, v.minor] == r0 :: r1 :: rest && v.level != "alpha")) = false := by
            simp only [not_or, not_and, ne_eq, Decidable.not_not] at hc
            have h1 : tupGt [v.major, v.minor] (r0 :: r1 :: rest) = false := by
              cases h : tupGt [v.major, v.minor] (r0 :: r1 :: rest)
              · rfl
              · exact absurd (hg.mp h) hc.1
            simp only [h1, Bool.false_or]
            by_cases he : [v.major, v.minor] = r0 :: r1 :: rest
            · have hl := hc.2 he.symm
              simp [he, hl]
            · have : ([v.major, v.minor] == r0 :: r1 :: rest) = false := by simpa using he
              simp [this]
          simp only [this, Bool.false_eq_true, ite_false, hc, pure, Except.pure]
          cases message <;> simp [String.append_assoc]

end PyLean.CoreLibs.Warn.Depr
