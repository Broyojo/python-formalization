import PyLean.AsyncioFut.HMod3

/-!
# `Future.__repr__` (`futures.py:95-96` → `base_futures._future_repr`, `base_futures.py:24-67`)
-/

namespace PyLean.AsyncioFut.H

/-! ## The texts, in primitive terms, for CPython's classes (`ops0`) -/

/-- `format_helpers._format_callback_source(cb, ())` for the objects of this world (`fmtCb0`). -/
def fmtCbS (w : CW) : V → String
  | .ucb k => s!"CB({k})()"
  | .checkCancel .. => "_chain_future.<locals>._call_check_cancel() at futures.py:394"
  | .callSetState .. => "_chain_future.<locals>._call_set_state() at futures.py:401"
  | .setStateFn => "_chain_future.<locals>._set_state() at futures.py:388"
  | v => brepr w v ++ "()"

/-- `_format_callbacks(cb)` (`base_futures.py:24-41`) for a non-empty list: one, two, or the
first, `<size - 2 more>` and the last. -/
def cbText (w : CW) (cb : List (V × V)) : String :=
  match cb with
  | [] => "cb=[]"
  | [a] => s!"cb=[{fmtCbS w a.1}]"
  | [a, b] => s!"cb=[{fmtCbS w a.1}, {fmtCbS w b.1}]"
  | a :: _ => s!"cb=[{fmtCbS w a.1}, <{cb.length - 2} more>, {fmtCbS w (cb.getLast?.getD (.none, .none)).1}]"

/-- The `created at` item (`base_futures.py:58-60`): the last frame of `_source_traceback`. -/
def tbText (fr : List (String × Int)) : List String :=
  match fr.getLast? with
  | none => []
  | some f => [s!"created at {f.1}:{f.2}"]

/-- `reprlib.Repr.repr_str` with `builtins.repr` of an alphanumeric string. -/
def strS (c : RCfg) (x : String) : String :=
  let l := x.toList
  let s := reprStr (String.ofList (sliceTo l c.maxstring))
  if (s.length : Int) > c.maxstring then
    let i := max 0 (Int.fdiv (c.maxstring - 3) 2)
    let j := max 0 (c.maxstring - 3 - i)
    let t := (reprStr (String.ofList (sliceTo l i ++ sliceFrom l (l.length - j)))).toList
    String.ofList (sliceTo t i) ++ c.fillvalue ++ String.ofList (sliceFrom t (t.length - j))
  else s

/-- The objects whose `repr` `ops0` renders exactly: `None`, `bool`, `int`, alphanumeric `str`,
the callables `CB(k)`, loops and exception objects. -/
def PlainV : V → Prop
  | .none | .bool _ | .int _ | .ucb _ | .loop _ | .exc _ => True
  | .str s => ∀ c ∈ s.toList, c.isAlphanum
  | _ => False

/-- `reprlib.repr(v)` for a plain object: `repr_int` (the `<int instance with roughly k digits
(limit at L) at 0x...>` text when `int.__repr__` refuses the digit count, else the `maxlong`
cut), `repr_str`, else `repr_instance` (the `maxother` cut). -/
def rlS (w : CW) : V → String
  | .int k =>
    if intReprRaises w.maxStrDigits k then
      s!"<int instance with roughly {1 + log10i k.natAbs} digits (limit at {w.maxStrDigits}) at 0x?>"
    else rcut w.aRepr.maxlong w.aRepr.fillvalue (toString k)
  | .str s => strS w.aRepr s
  | v => rcut w.aRepr.maxother w.aRepr.fillvalue (brepr w v)

/-- The world after `reprlib.repr(v)`: the refused `int.__repr__` leaves its `ValueError`. -/
def rlW (w : CW) : V → CW
  | .int k => if intReprRaises w.maxStrDigits k then
      w.withExc { cls := .valueE, args := [.str (intLimitMsg w.maxStrDigits)] } else w
  | _ => w

/-- The `info` items before the callbacks (`base_futures.py:47-55`). -/
def stateInfo (w : CW) (x : AF) : List String :=
  [x.st.lower] ++
    (if x.st = .finished then
      (if x.exc ≠ .none then ["exception=" ++ brepr w x.exc] else ["result=" ++ rlS w x.result])
    else [])

/-- The world after the `info` items before the callbacks. -/
def stateW (w : CW) (x : AF) : CW :=
  if x.st = .finished ∧ x.exc = .none then rlW w x.result else w

/-- **`Future.__repr__`** (`futures.py:95-96`), which is `base_futures._future_repr`
(`base_futures.py:64-67`) under `reprlib.recursive_repr()` (`Lib/reprlib.py:15-24`), with
`_future_repr_info` (`:44-61`), `_format_callbacks` (`:24-41`) and `reprlib.repr`
(`Lib/reprlib.py:61-82, 174-218`).

*Any `Ops`.*
1. A `repr` of a future already being repr'd in this thread is `'...'` and changes nothing.
2. Otherwise the future is marked, `_future_repr_info` runs, the mark is removed whatever the
   outcome (the `finally`), an exception propagates, and the result is
   `'<' + type(self).__name__ + ' ' + ' '.join(info) + '>'` with the class name read after
   `info`.
3. `_future_repr_info`: the state in lower case; if finished, `exception=` + `repr(exception)`
   when the exception is not `None`, else `result=` + `reprlib.repr(result)`; then
   `_callbacks` is read (missing: `AttributeError`) and, if non-empty, `_format_callbacks` of
   it; then, if `_source_traceback` is non-empty, `created at {file}:{line}` of its last frame
   (read after the callbacks were formatted).
4. `_format_callbacks` for every size: `cb=[]`; one callback; two, `cb[1]` read after the first
   was formatted; three or more as `'{}, <{} more>, {}'` of the first, `size - 2` and the
   last, read after the first was formatted (an `IndexError` if the list was emptied).

*CPython's classes (`ops0`)*, for a future not being repr'd, whose `_callbacks` is any list
`cb`, in any state, with any source traceback, whose exception (if finished with one) is an
exception object (what `set_exception` stores) and whose result (if finished without one) is a plain object (`PlainV`):
5. the repr is `<{name} {state}[ exception=E | result=R][ cb=[...]][ created at F:L]>` with
   `R = reprlib.repr(result)` under the current `reprlib.aRepr` limits (`rlS`: for an `int`
   beyond `sys.get_int_max_str_digits()` the `<int instance with roughly k digits (limit at L)
   at 0x...>` text, its `ValueError` left behind; else the `maxlong`/`maxstring`/`maxother`
   cuts), the callbacks by `cbText` (all sizes, `<n more>` from three on), and the world
   otherwise unchanged;
6. a finished future whose result is itself: `result=...` (the recursion guard, then the
   `maxother` cut of `repr_instance`);
7. `_callbacks` missing (`__init__` never ran) on a pending future: `AttributeError`, and the
   mark is removed. -/
def ReprSpec : Prop :=
  (∀ (P : Ops) (w : CW) (i : Nat), i ∈ w.reprOn → afRepr P i w = (w, .ok "...")) ∧
  (∀ (P : Ops) (w : CW) (i : Nat), i ∉ w.reprOn →
    afRepr P i w =
      match reprInfo P i { w with reprOn := i :: w.reprOn } with
      | (w2, .ok info) => ({ w2 with reprOn := w2.reprOn.erase i },
          .ok s!"<{(w2.af i).name} {" ".intercalate info}>")
      | (w2, .error e) => ({ w2 with reprOn := w2.reprOn.erase i }, .error e)) ∧
  (∀ (P : Ops) (w : CW) (i : Nat),
    reprInfo P i w =
      bindR (if (w.af i).st = .finished then
          (if (w.af i).exc ≠ .none then
            bindR (P.repr (w.af i).exc w) fun r w1 => (w1, .ok [(w.af i).st.lower, s!"exception={r}"])
          else bindR (rlRepr P (w.af i).result w) fun r w1 => (w1, .ok [(w.af i).st.lower, s!"result={r}"]))
        else (w, .ok [(w.af i).st.lower])) fun info w1 =>
      match (w1.af i).cbs with
      | none => raisedNew w1 .attribute [.str (attrMsg (w1.af i).name "_callbacks")]
      | some cbs =>
        bindR (if cbs.isEmpty then (w1, .ok info)
          else bindR (formatCallbacks P i cbs w1) fun s w2 => (w2, .ok (info ++ [s]))) fun info w3 =>
        match (w3.af i).srcTb.getLast? with
        | none => (w3, .ok info)
        | some fr => (w3, .ok (info ++ [s!"created at {fr.1}:{fr.2}"]))) ∧
  (∀ (P : Ops) (w : CW) (i : Nat) (cb : List (V × V)),
    formatCallbacks P i cb w =
      match cb with
      | [] => (w, .ok "cb=[]")
      | [a] => bindR (P.fmtCb a.1 w) fun s w1 => (w1, .ok s!"cb=[{s}]")
      | [a, _] => bindR (P.fmtCb a.1 w) fun s w1 =>
        match ((w1.af i).cbs.getD [])[1]? with
        | none => raisedNew w1 .indexE [.str "list index out of range"]
        | some b => bindR (P.fmtCb b.1 w1) fun t w2 => (w2, .ok s!"cb=[{s}, {t}]")
      | a :: _ => bindR (P.fmtCb a.1 w) fun s w1 =>
        match ((w1.af i).cbs.getD []).getLast? with
        | none => raisedNew w1 .indexE [.str "list index out of range"]
        | some b => bindR (P.fmtCb b.1 w1) fun t w2 =>
          (w2, .ok s!"cb=[{s}, <{cb.length - 2} more>, {t}]")) ∧
  (∀ (n : Nat) (w : CW) (i : Nat) (cb : List (V × V)), i ∉ w.reprOn →
    (w.af i).cbs = some cb →
    ((w.af i).st = .finished → (w.af i).exc ≠ .none → ∃ j, (w.af i).exc = .exc j) →
    ((w.af i).st = .finished → (w.af i).exc = .none → PlainV (w.af i).result) →
    afRepr (ops0 (n + 2)) i w =
      (stateW w (w.af i),
       .ok s!"<{(w.af i).name} {" ".intercalate (stateInfo w (w.af i) ++
          (if cb.isEmpty then [] else [cbText (stateW w (w.af i)) cb]) ++ tbText (w.af i).srcTb)}>")) ∧
  (∀ (n : Nat) (w : CW) (i : Nat), i ∉ w.reprOn → (w.af i).cbs = some [] → (w.af i).srcTb = [] →
    (w.af i).st = .finished → (w.af i).exc = .none → (w.af i).result = .afut i →
      afRepr (ops0 (n + 2)) i w =
        (w, .ok s!"<{(w.af i).name} {" ".intercalate ["finished",
          "result=" ++ rcut w.aRepr.maxother w.aRepr.fillvalue "..."]}>")) ∧
  (∀ (n : Nat) (w : CW) (i : Nat), i ∉ w.reprOn → (w.af i).st = .pending → (w.af i).cbs = none →
    afRepr (ops0 (n + 2)) i w =
      ((w.withExc { cls := .attribute, args := [.str (attrMsg (w.af i).name "_callbacks")] }),
       .error (.exc w.nex)))

/-! ## Proofs -/

@[simp] theorem ops0_log10 (n : Nat) : (ops0 n).log10 = log10i := by cases n <;> rfl

theorem ite_app {α β : Type} {c : Prop} [Decidable c] (f g : α → β) (x : α) :
    (if c then f else g) x = if c then f x else g x := by split <;> rfl

@[simp] theorem toString_str' (s : String) : toString s = s := rfl

theorem fmtCb0_eq (v : V) (w : CW) : fmtCb0 v w = (w, .ok (fmtCbS w v)) := by
  cases v <;> rfl

theorem rlDispatch_inst (tn md : List Char) (h1 : md ≠ "builtins".toList)
    (h2 : md ≠ "array".toList) (h3 : md ≠ "collections".toList) :
    rlDispatch tn md = .instance := by
  simp only [rlDispatch]
  split
  · rename_i m _
    cases m <;> simp_all [RMeth.lookup]
  · rfl

theorem disp_int : rlDispatch "int".toList "builtins".toList = .int := by decide
theorem disp_str : rlDispatch "str".toList "builtins".toList = .str := by decide
theorem disp_none : rlDispatch "NoneType".toList "builtins".toList = .instance := by decide
theorem disp_bool : rlDispatch "bool".toList "builtins".toList = .instance := by decide
theorem disp_main (tn : List Char) : rlDispatch tn "__main__".toList = .instance :=
  rlDispatch_inst _ _ (by decide) (by decide) (by decide)
theorem disp_ae (tn : List Char) : rlDispatch tn "asyncio.exceptions".toList = .instance :=
  rlDispatch_inst _ _ (by decide) (by decide) (by decide)
theorem disp_cf (tn : List Char) : rlDispatch tn "concurrent.futures._base".toList = .instance :=
  rlDispatch_inst _ _ (by decide) (by decide) (by decide)

theorem disp_int' : rlDispatch ['i', 'n', 't'] ['b', 'u', 'i', 'l', 't', 'i', 'n', 's'] = .int := by decide
theorem disp_str' : rlDispatch ['s', 't', 'r'] ['b', 'u', 'i', 'l', 't', 'i', 'n', 's'] = .str := by decide
theorem disp_none' : rlDispatch ['N', 'o', 'n', 'e', 'T', 'y', 'p', 'e'] ['b', 'u', 'i', 'l', 't', 'i', 'n', 's'] = .instance := by decide
theorem disp_bool' : rlDispatch ['b', 'o', 'o', 'l'] ['b', 'u', 'i', 'l', 't', 'i', 'n', 's'] = .instance := by decide
theorem disp_main' (tn : List Char) : rlDispatch tn ['_', '_', 'm', 'a', 'i', 'n', '_', '_'] = .instance := disp_main tn

theorem disp_exc (w : CW) (j : Nat) :
    rlDispatch (typeName w (.exc j)).toList (typeModule w (.exc j)).toList = .instance := by
  cases h : (w.ex j).cls <;> simp only [typeName, typeModule, h, ECls.name, disp_main, disp_ae,
    disp_cf] <;> decide

theorem infixB_append (sub a b : List Char) : infixB sub (a ++ (sub ++ b)) = true := by
  induction a with
  | nil =>
    cases sub with
    | nil => cases b <;> simp [infixB]
    | cons c cs => simp [infixB, List.isPrefixOf_iff_prefix]
  | cons c cs ih => simp [infixB, ih]

theorem infix_limitMsg (m : Nat) :
    infixB "sys.set_int_max_str_digits()".toList (intLimitMsg m).toList = true := by
  unfold intLimitMsg
  rw [String.toList_append, String.toList_append, List.append_assoc]
  exact infixB_append _ _ _

theorem intReprRaises_zero (m : Nat) : intReprRaises m 0 = false := by
  have h : (Nat.repr 0).length = 1 := by decide
  simp [intReprRaises, h]

theorem run_dite {α : Type} {c : Prop} [Decidable c] (a : c → M α) (b : ¬c → M α) (w : CW) :
    (if h : c then a h else b h) w = if h : c then a h w else b h w := by split <;> rfl

theorem rcfg_run (w : CW) : rcfg w = (w, .ok w.aRepr) := rfl

theorem rlRepr_eq (P : Ops) (x : V) (w : CW) : rlRepr P x w = rl1 P x w.aRepr.maxlevel w := rfl

theorem reprIntR_err (P : Ops) (k : Int) (w w1 : CW) (j : Nat) (hk : k ≠ 0)
    (h : P.repr (.int k) w = (w1, .error (.exc j))) (hv : (w1.ex j).cls = .valueE)
    (hm : infixB "sys.set_int_max_str_digits()".toList (excStr w1 (.exc j)).toList = true) :
    reprIntR P k w =
      (w1, .ok s!"<int instance with roughly {1 + P.log10 k.natAbs} digits (limit at {w1.maxStrDigits}) at 0x?>") := by
  simp only [reprIntR, capture, M.bind_run, h, getW_run]
  rw [run_ite, if_pos (by simp [hv]), run_ite, if_pos hm, run_ite, if_neg hk]
  rfl

theorem rlRepr_plain (n : Nat) (w : CW) (v : V) (hv : PlainV v) :
    rlRepr (ops0 (n + 1)) v w = (rlW w v, .ok (rlS w v)) := by
  cases v with
  | int k =>
    by_cases hr : intReprRaises w.maxStrDigits k = true
    · have hk : k ≠ 0 := by rintro rfl; simp [intReprRaises_zero] at hr
      have h0 : (ops0 (n + 1)).repr (.int k) w =
          (w.withExc { cls := .valueE, args := [.str (intLimitMsg w.maxStrDigits)] }, .error (.exc w.nex)) := by
        simp [repr0, hr, bind, getW, raiseNew, newExc, raise, CW.withExc]
      have h1 := reprIntR_err (ops0 (n + 1)) k w _ w.nex hk h0 (by simp [CW.withExc])
        (by simpa [CW.withExc, excStr] using infix_limitMsg w.maxStrDigits)
      rw [rlRepr_eq, rl1.eq_def]
      simp only [M.bind_run, getW_run, typeName, typeModule, disp_int, disp_int']
      rw [h1]
      simp [rlW, rlS, hr, CW.withExc, ops0_log10]
    · have hr' : intReprRaises w.maxStrDigits k = false := by simpa using hr
      rw [rlRepr_eq, rl1.eq_def]
      simp [typeName, typeModule, disp_int', reprIntR, capture, repr0, hr', rcfg, rlW, rlS, bind, pure]
  | str s =>
    rw [rlRepr_eq, rl1.eq_def]
    simp only [M.bind_run, getW_run, typeName, typeModule, disp_str, disp_str']
    simp only [reprStrR, rcfg_run, M.bind_run, getW_run, M.pure_run, ops0_repr, repr0, brepr,
      brepr1, run_ite, rlW, rlS, strS]
    split <;> (try split) <;> first | rfl | omega
  | none =>
    rw [rlRepr_eq, rl1.eq_def]
    simp [typeName, typeModule, disp_none', reprInstR, capture, repr0, rcfg, rlW, rlS, bind, pure]
  | bool b =>
    rw [rlRepr_eq, rl1.eq_def]
    simp [typeName, typeModule, disp_bool', reprInstR, capture, repr0, rcfg, rlW, rlS, bind, pure]
  | ucb k =>
    rw [rlRepr_eq, rl1.eq_def]
    simp [typeName, typeModule, disp_main, disp_main', reprInstR, capture, repr0, rcfg, rlW, rlS, bind, pure]
  | loop l =>
    rw [rlRepr_eq, rl1.eq_def]
    simp [typeName, typeModule, disp_main, disp_main', reprInstR, capture, repr0, rcfg, rlW, rlS, bind, pure]
  | exc j =>
    rw [rlRepr_eq, rl1.eq_def]
    simp [disp_exc, reprInstR, capture, repr0, rcfg, rlW, rlS, bind, pure]
  | _ => exact hv.elim

theorem fmtCbs_ops0 (n : Nat) (w : CW) (i : Nat) (cb : List (V × V)) (h : (w.af i).cbs = some cb)
    (hne : cb ≠ []) : formatCallbacks (ops0 n) i cb w = (w, .ok (cbText w cb)) := by
  match cb, h, hne with
  | [a], h, _ => simp [formatCallbacks, fmtCb0_eq, cbText, bind, pure]
  | [a, b], h, _ => simp [formatCallbacks, fmtCb0_eq, cbText, getAF, h, bind, pure, String.append_assoc]
  | a :: b :: c :: rest, h, _ =>
    simp [formatCallbacks, fmtCb0_eq, cbText, getAF, h, bind, pure, List.getLast?_eq_getElem?,
      String.append_assoc]

theorem stateInfo_ro (w : CW) (l : List Nat) (x : AF) :
    stateInfo { w with reprOn := l } x = stateInfo w x := rfl
theorem tbText_eq (fr : List (String × Int)) :
    tbText fr = match fr.getLast? with
      | none => []
      | some f => [s!"created at {f.1}:{f.2}"] := rfl
theorem cbText_ro (w : CW) (l : List Nat) (cb : List (V × V)) :
    cbText { w with reprOn := l } cb = cbText w cb := rfl

theorem rlW_ro (w : CW) (l : List Nat) (v : V) :
    rlW { w with reprOn := l } v = { rlW w v with reprOn := l } := by
  cases v <;> simp only [rlW] <;> split <;> rfl

theorem rlW_af (w : CW) (v : V) : (rlW w v).af = w.af := by
  cases v <;> simp only [rlW] <;> split <;> rfl

theorem rlW_reprOn (w : CW) (v : V) : (rlW w v).reprOn = w.reprOn := by
  cases v <;> simp only [rlW] <;> split <;> rfl

theorem reprInfo_gen (P : Ops) (w : CW) (i : Nat) :
    reprInfo P i w =
      bindR (if (w.af i).st = .finished then
          (if (w.af i).exc ≠ .none then
            bindR (P.repr (w.af i).exc w) fun r w1 => (w1, .ok [(w.af i).st.lower, s!"exception={r}"])
          else bindR (rlRepr P (w.af i).result w) fun r w1 => (w1, .ok [(w.af i).st.lower, s!"result={r}"]))
        else (w, .ok [(w.af i).st.lower])) fun info w1 =>
      match (w1.af i).cbs with
      | none => raisedNew w1 .attribute [.str (attrMsg (w1.af i).name "_callbacks")]
      | some cbs =>
        bindR (if cbs.isEmpty then (w1, .ok info)
          else bindR (formatCallbacks P i cbs w1) fun s w2 => (w2, .ok (info ++ [s]))) fun info w3 =>
        match (w3.af i).srcTb.getLast? with
        | none => (w3, .ok info)
        | some fr => (w3, .ok (info ++ [s!"created at {fr.1}:{fr.2}"])) := by
  by_cases hs : (w.af i).st = .finished
  · by_cases he : (w.af i).exc = .none
    · rcases h1 : rlRepr P (w.af i).result w with ⟨w1, e | r⟩
      · simp [reprInfo, bindR, bind, pure, getAF, getW, attrErr, typeName, raisedNew, raiseNew, newExc, raise, CW.withExc, *]
      · rcases h2 : (w1.af i).cbs with _ | cbs
        · simp [reprInfo, bindR, bind, pure, getAF, getW, attrErr, typeName, raisedNew, raiseNew, newExc, raise, CW.withExc, *]
        · rcases cbs with _ | ⟨c0, cs⟩
          · rcases h4 : (w1.af i).srcTb.getLast? with _ | fr <;> simp [reprInfo, bindR, bind, pure, getAF, getW, attrErr, typeName, raisedNew, raiseNew, newExc, raise, CW.withExc, *]
          · rcases h5 : formatCallbacks P i (c0 :: cs) w1 with ⟨w2, e | t⟩
            · simp [reprInfo, bindR, bind, pure, getAF, getW, attrErr, typeName, raisedNew, raiseNew, newExc, raise, CW.withExc, *]
            · rcases h4 : (w2.af i).srcTb.getLast? with _ | fr <;> simp [reprInfo, bindR, bind, pure, getAF, getW, attrErr, typeName, raisedNew, raiseNew, newExc, raise, CW.withExc, *]
    · rcases h1 : P.repr (w.af i).exc w with ⟨w1, e | r⟩
      · simp [reprInfo, bindR, bind, pure, getAF, getW, attrErr, typeName, raisedNew, raiseNew, newExc, raise, CW.withExc, *]
      · rcases h2 : (w1.af i).cbs with _ | cbs
        · simp [reprInfo, bindR, bind, pure, getAF, getW, attrErr, typeName, raisedNew, raiseNew, newExc, raise, CW.withExc, *]
        · rcases cbs with _ | ⟨c0, cs⟩
          · rcases h4 : (w1.af i).srcTb.getLast? with _ | fr <;> simp [reprInfo, bindR, bind, pure, getAF, getW, attrErr, typeName, raisedNew, raiseNew, newExc, raise, CW.withExc, *]
          · rcases h5 : formatCallbacks P i (c0 :: cs) w1 with ⟨w2, e | t⟩
            · simp [reprInfo, bindR, bind, pure, getAF, getW, attrErr, typeName, raisedNew, raiseNew, newExc, raise, CW.withExc, *]
            · rcases h4 : (w2.af i).srcTb.getLast? with _ | fr <;> simp [reprInfo, bindR, bind, pure, getAF, getW, attrErr, typeName, raisedNew, raiseNew, newExc, raise, CW.withExc, *]
  · rcases h2 : (w.af i).cbs with _ | cbs
    · simp [reprInfo, bindR, bind, pure, getAF, getW, attrErr, typeName, raisedNew, raiseNew, newExc, raise, CW.withExc, *]
    · rcases cbs with _ | ⟨c0, cs⟩
      · rcases h4 : (w.af i).srcTb.getLast? with _ | fr <;> simp [reprInfo, bindR, bind, pure, getAF, getW, attrErr, typeName, raisedNew, raiseNew, newExc, raise, CW.withExc, *]
      · rcases h5 : formatCallbacks P i (c0 :: cs) w with ⟨w2, e | t⟩
        · simp [reprInfo, bindR, bind, pure, getAF, getW, attrErr, typeName, raisedNew, raiseNew, newExc, raise, CW.withExc, *]
        · rcases h4 : (w2.af i).srcTb.getLast? with _ | fr <;> simp [reprInfo, bindR, bind, pure, getAF, getW, attrErr, typeName, raisedNew, raiseNew, newExc, raise, CW.withExc, *]

theorem formatCallbacks_gen (P : Ops) (w : CW) (i : Nat) (cb : List (V × V)) :
    formatCallbacks P i cb w =
      match cb with
      | [] => (w, .ok "cb=[]")
      | [a] => bindR (P.fmtCb a.1 w) fun s w1 => (w1, .ok s!"cb=[{s}]")
      | [a, _] => bindR (P.fmtCb a.1 w) fun s w1 =>
        match ((w1.af i).cbs.getD [])[1]? with
        | none => raisedNew w1 .indexE [.str "list index out of range"]
        | some b => bindR (P.fmtCb b.1 w1) fun t w2 => (w2, .ok s!"cb=[{s}, {t}]")
      | a :: _ => bindR (P.fmtCb a.1 w) fun s w1 =>
        match ((w1.af i).cbs.getD []).getLast? with
        | none => raisedNew w1 .indexE [.str "list index out of range"]
        | some b => bindR (P.fmtCb b.1 w1) fun t w2 =>
          (w2, .ok s!"cb=[{s}, <{cb.length - 2} more>, {t}]") := by
  match cb with
  | [] => simp [formatCallbacks, bind, pure]
  | [a] => simp [formatCallbacks, bind, pure, bindR]; rcases P.fmtCb a.1 w with ⟨w1, e | s⟩ <;> rfl
  | [a, b] =>
    simp only [formatCallbacks, List.length_cons, List.length_nil]
    rcases h1 : P.fmtCb a.1 w with ⟨w1, e | s⟩
    · simp [bind, h1, bindR]
    · rcases hl : ((w1.af i).cbs.getD []) with _ | ⟨x, _ | ⟨y, l⟩⟩
      · simp [bind, h1, bindR, getAF, hl, pure, raisedNew, raiseNew, newExc, raise, CW.withExc]
      · simp [bind, h1, bindR, getAF, hl, pure, raisedNew, raiseNew, newExc, raise, CW.withExc]
      · rcases h2 : P.fmtCb y.1 w1 with ⟨w2, e | t⟩ <;> simp [formatCallbacks, M.bind_run, h1, bindR, getAF, hl, run_dite, run_ite, raisedNew, raiseNew, newExc, raise, CW.withExc, String.append_assoc, h2]
  | a :: b :: c :: rest =>
    simp only [formatCallbacks, List.length_cons]
    rcases h1 : P.fmtCb a.1 w with ⟨w1, e | s⟩
    · simp [bind, h1, bindR]
    · rcases hl : ((w1.af i).cbs.getD []) with _ | ⟨x, l⟩
      · simp [bind, h1, bindR, getAF, hl, pure, raisedNew, raiseNew, newExc, raise, CW.withExc]
      · have hlast : (x :: l).getLast? = some ((x :: l)[l.length]'(by simp)) := by
          simp [List.getLast?_eq_getElem?]
        rcases h2 : P.fmtCb ((x :: l)[l.length]'(by simp)).1 w1 with ⟨w2, e | t⟩ <;>
          simp [formatCallbacks, M.bind_run, h1, bindR, getAF, hl, run_dite, run_ite, raisedNew, raiseNew, newExc, raise, CW.withExc, String.append_assoc, hlast, h2]

theorem stateW_af (w : CW) (x : AF) : (stateW w x).af = w.af := by
  unfold stateW; split
  · exact rlW_af _ _
  · rfl

theorem stateW_ro (w : CW) (l : List Nat) (x : AF) :
    stateW { w with reprOn := l } x = { stateW w x with reprOn := l } := by
  unfold stateW; split
  · exact rlW_ro _ _ _
  · rfl

theorem stateW_reprOn (w : CW) (x : AF) : (stateW w x).reprOn = w.reprOn := by
  unfold stateW; split
  · exact rlW_reprOn _ _
  · rfl

theorem reprInfo_ops0 (n : Nat) (w : CW) (i : Nat) (cb : List (V × V))
    (hc : (w.af i).cbs = some cb)
    (hx : (w.af i).st = .finished → (w.af i).exc ≠ .none → ∃ j, (w.af i).exc = .exc j)
    (hp : (w.af i).st = .finished → (w.af i).exc = .none → PlainV (w.af i).result) :
    reprInfo (ops0 (n + 2)) i w =
      (stateW w (w.af i), .ok (stateInfo w (w.af i) ++
          (if cb.isEmpty then [] else [cbText (stateW w (w.af i)) cb]) ++ tbText (w.af i).srcTb)) := by
  rw [reprInfo_gen]
  have haf := stateW_af w (w.af i)
  by_cases hs : (w.af i).st = .finished
  · by_cases he : (w.af i).exc = .none
    · have hr := rlRepr_plain (n + 1) w _ (hp hs he)
      have hj : True := trivial
      have hW : stateW w (w.af i) = rlW w (w.af i).result := by simp [stateW, hs, he]
      have haf' := rlW_af w (w.af i).result
      rcases cb with _ | ⟨c0, cs⟩
      · have hf : True := trivial
        cases h4 : (w.af i).srcTb.getLast? <;> simp [hs, he, hr, bindR, haf', hc, h4, stateW, stateInfo, tbText]
      · have hf := fmtCbs_ops0 (n + 2) (rlW w (w.af i).result) i (c0 :: cs) (by rw [haf']; exact hc) (by simp)
        cases h4 : (w.af i).srcTb.getLast? <;> simp [hs, he, hr, bindR, haf', hc, h4, hf, hW, stateInfo, tbText]
    · obtain ⟨j, hj⟩ := hx hs he
      have hr : True := trivial
      have hW : stateW w (w.af i) = w := by simp [stateW, hs, he]
      rcases cb with _ | ⟨c0, cs⟩
      · have hf : True := trivial
        cases h4 : (w.af i).srcTb.getLast? <;> simp [hs, he, hr, hj, bindR, haf, hc, h4, hf, stateW, stateInfo, tbText, ops0_repr, repr0]
      · have hf := fmtCbs_ops0 (n + 2) w i (c0 :: cs) hc (by simp)
        cases h4 : (w.af i).srcTb.getLast? <;> simp [hs, he, hr, hj, bindR, haf, hc, h4, hf, stateW, stateInfo, tbText, ops0_repr, repr0]
  · have he : True := trivial
    have hr : True := trivial
    have hj : True := trivial
    have hW : stateW w (w.af i) = w := by simp [stateW, hs]
    rcases cb with _ | ⟨c0, cs⟩
    · have hf : True := trivial
      cases h4 : (w.af i).srcTb.getLast? <;> simp [hs, he, hr, hj, bindR, haf, hc, h4, hf, stateW, stateInfo, tbText, ops0_repr, repr0]
    · have hf := fmtCbs_ops0 (n + 2) w i (c0 :: cs) hc (by simp)
      cases h4 : (w.af i).srcTb.getLast? <;> simp [hs, he, hr, hj, bindR, haf, hc, h4, hf, stateW, stateInfo, tbText, ops0_repr, repr0]

theorem rlRepr_self (n : Nat) (w : CW) (i : Nat) (h : i ∈ w.reprOn) :
    rlRepr (ops0 (n + 2)) (.afut i) w = (w, .ok (rcut w.aRepr.maxother w.aRepr.fillvalue "...")) := by
  rw [rlRepr_eq, rl1.eq_def]
  simp only [M.bind_run, getW_run, typeName, typeModule]
  rw [rlDispatch_inst _ _ (by decide) (by decide) (by decide)]
  simp [reprInstR, capture, ops0_repr, repr0, afRepr, h, rcfg_run, M.bind_run, getW_run]

theorem reprSpec_proven : ReprSpec := by
  refine ⟨fun P w i h => ?_, fun P w i h => ?_, fun P w i => reprInfo_gen P w i,
    fun P w i cb => formatCallbacks_gen P w i cb,
    fun n w i cb h hc hx hp => ?_, fun n w i h hc ht hs he hr => ?_, fun n w i h hs hc => ?_⟩
  · simp [afRepr, h, bind, pure]
  · simp only [afRepr, M.bind_run, getW_run, h, ↓reduceIte, modW_run, capture]
    rcases hr : reprInfo P i { w with reprOn := i :: w.reprOn } with ⟨w2, e | info⟩ <;>
      simp [hr, pure, raise, rethrow]
  · have h1 := reprInfo_ops0 n { w with reprOn := i :: w.reprOn } i cb hc hx hp
    simp only [stateW_ro, stateInfo_ro, cbText_ro] at h1
    simp only [afRepr, M.bind_run, getW_run, h, ↓reduceIte, modW_run, capture]
    rw [h1]
    simp only [rethrow, getAF, M.bind_run, M.pure_run, stateW_af, List.erase_cons_head]
    have ha := stateW_af w (w.af i)
    have hro := stateW_reprOn w (w.af i)
    generalize stateW w (w.af i) = W at ha hro ⊢
    cases W
    simp only at ha hro
    subst ha hro
    simp
  · have h1 := rlRepr_self n { w with reprOn := i :: w.reprOn } i (by simp)
    simp only [afRepr, M.bind_run, getW_run, h, ↓reduceIte, modW_run, capture]
    rw [reprInfo_gen]
    simp [hs, he, hr, h1, bindR, hc, ht, rethrow, getAF, FS.lower]
  · simp [afRepr, reprInfo, rethrow, capture, bind, pure, getW, modW, getAF, attrErr, typeName,
      raisedNew, CW.withExc, FS.lower, h, hs, hc]

end PyLean.AsyncioFut.H
