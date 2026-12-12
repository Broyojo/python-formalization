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

/-- `reprlib.Repr.repr_str` (`Lib/reprlib.py:174-181`) with `builtins.repr` of a `str`
(`reprStr`, CPython's `unicode_repr`). -/
def strS (c : RCfg) (x : String) : String :=
  let l := x.toList
  let s := reprStr (String.ofList (sliceTo l c.maxstring))
  if (s.length : Int) > c.maxstring then
    let i := max 0 (Int.fdiv (c.maxstring - 3) 2)
    let j := max 0 (c.maxstring - 3 - i)
    let t := (reprStr (String.ofList (sliceTo l i ++ sliceFrom l (l.length - j)))).toList
    String.ofList (sliceTo t i) ++ c.fillvalue ++ String.ofList (sliceFrom t (t.length - j))
  else s

/-- The callables of this world that `fmtCbS` renders as `_format_callback_source` does
(`format_helpers.py:10-19, 22-27, 51-67`) without changing the world: `CB(k)` with no
`__qualname__` hook (`CW.cbMut`; no `__qualname__` on the instance, so `repr`), and
`_chain_future`'s three nested functions (`__qualname__`, then ` at {co_filename}:{co_firstlineno}`,
where `futures.py` stands for `futures.__file__`). A bound method, a future or another object as a
callback is outside clause 5 (its `__qualname__`/`repr` is not what `fmtCbS` renders); a hooked
`CB(k)` is clauses 12-15. -/
def CbFn (w : CW) : V → Prop
  | .ucb k => w.cbMut.lookup k = none
  | .checkCancel .. | .callSetState .. | .setStateFn => True
  | _ => False

/-- An argument of an exception whose `repr` `brepr1` renders exactly: `None`, `bool`, any `str`
(`reprStr`, CPython's `unicode_repr`), an `int` within the digit limit, the difftest's `CB(k)` and
`HLoop`. -/
def ArgPlain (w : CW) : V → Prop
  | .none | .bool _ | .str _ | .ucb _ | .loop _ => True
  | .int k => intReprRaises w.maxStrDigits k = false
  | _ => False

/-- The results whose `reprlib.repr` clause 5 states: `None`, `bool`, any `int`, any `str`,
`CB(k)`, loops, and exception objects whose arguments are `ArgPlain`. -/
def PlainV (w : CW) : V → Prop
  | .none | .bool _ | .int _ | .str _ | .ucb _ | .loop _ => True
  | .exc j => ∀ a ∈ (w.ex j).args, ArgPlain w a
  | _ => False

/-- `reprlib.repr(v)` for a `PlainV` object, with the world after it: for an `int` whose
`int.__repr__` refuses the digit count, that `ValueError` is left behind and the text is
`reprIntBig` (`k = 1 + int(math.log10(abs(x)))` in binary64 over the world's C `log10`, which may
itself raise); else the `maxlong` cut; `repr_str`; else `repr_instance` (the `maxother` cut). -/
def rlOut (w : CW) : V → CW × Except V String
  | .int k =>
    if intReprRaises w.maxStrDigits k then
      reprIntBig k (w.withExc { cls := .valueE, args := [.str (intLimitMsg w.maxStrDigits)] })
    else (w, .ok (rcut w.aRepr.maxlong w.aRepr.fillvalue (toString k)))
  | .str s => (w, .ok (strS w.aRepr s))
  | v => (w, .ok (rcut w.aRepr.maxother w.aRepr.fillvalue (brepr w v)))

/-- The `info` items before the callbacks (`base_futures.py:47-55`) and the world after them. -/
def stateOut (w : CW) (x : AF) : CW × Except V (List String) :=
  if x.st = .finished then
    if x.exc ≠ .none then (w, .ok [x.st.lower, "exception=" ++ brepr w x.exc])
    else match rlOut w x.result with
      | (w1, .ok r) => (w1, .ok [x.st.lower, "result=" ++ r])
      | (w1, .error e) => (w1, .error e)
  else (w, .ok [x.st.lower])

/-- Clauses 12-15 of `ReprSpec` (`_format_callbacks` holds the list object, not the attribute):
a pending future `i` with no source traceback whose `_callbacks` is list object `r` holding
`(CB(k), c) :: rest` (at least two callbacks), where `CB(k)`'s `__qualname__` hook acts on
future `i`'s `_callbacks`. In the `rebind` clause `r < ncbl` is the world invariant that list
object `r` was allocated (every bound list object is), so the new list is another object. -/
def AliasSpec : Prop :=
  ∀ (n : Nat) (w : CW) (i r k : Nat) (c : V) (rest : List (V × V)), i ∉ w.reprOn →
    (w.af i).st = .pending → (w.af i).srcTb = [] → (w.af i).cbs = some r →
    w.cbl r = (.ucb k, c) :: rest → rest ≠ [] →
    (w.cbMut.lookup k = some (i, .clear) →
      afRepr (ops0 (n + 2)) i w =
        ((w.setCbl r []).withExc { cls := .indexE, args := [.str "list index out of range"] },
         .error (.exc w.nex))) ∧
    (w.cbMut.lookup k = some (i, .pop) → ∀ z, rest = [z] →
      afRepr (ops0 (n + 2)) i w =
        ((w.setCbl r [(.ucb k, c)]).withExc
            { cls := .indexE, args := [.str "list index out of range"] },
         .error (.exc w.nex))) ∧
    (w.cbMut.lookup k = some (i, .pop) → ∀ mid b z, rest = mid ++ [b, z] → CbFn w b.1 →
      afRepr (ops0 (n + 2)) i w =
        (w.setCbl r ((.ucb k, c) :: (mid ++ [b])),
         .ok s!"<{(w.af i).name} {" ".intercalate ["pending",
           s!"cb=[{fmtCbS w (.ucb k)}, <{mid.length + 1} more>, {fmtCbS w b.1}]"]}>")) ∧
    (w.cbMut.lookup k = some (i, .del) → (∀ x ∈ rest, CbFn w x.1) →
      afRepr (ops0 (n + 2)) i w =
        (w.setAF i { w.af i with cbs := none },
         .ok s!"<{(w.af i).name} {" ".intercalate ["pending", cbText w ((.ucb k, c) :: rest)]}>")) ∧
    (w.cbMut.lookup k = some (i, .rebind) → r < w.ncbl → (∀ x ∈ rest, CbFn w x.1) →
      afRepr (ops0 (n + 2)) i w =
        ({ w with cbl := upd w.cbl w.ncbl [], ncbl := w.ncbl + 1 }.setAF i
            { w.af i with cbs := some w.ncbl },
         .ok s!"<{(w.af i).name} {" ".intercalate ["pending", cbText w ((.ucb k, c) :: rest)]}>"))

/-- **`Future.__repr__`** (`futures.py:95-96`), which is `base_futures._future_repr`
(`base_futures.py:64-67`) under `reprlib.recursive_repr()` (`Lib/reprlib.py:15-24`), with
`_future_repr_info` (`:44-61`), `_format_callbacks` (`:24-41`) and `reprlib.repr`
(`Lib/reprlib.py:70-91, 174-218, 229-230`).

*Any `Ops`.*
1. A `repr` of a future already being repr'd in this thread is `'...'` and changes nothing.
2. Otherwise the future is marked, `_future_repr_info` runs, the mark is removed whatever the
   outcome (the `finally`), an exception propagates, and the result is
   `'<' + type(self).__name__ + ' ' + ' '.join(info) + '>'` with the class name read after
   `info`.
3. `_future_repr_info`: the state in lower case; if finished, `exception=` + `repr(exception)`
   when the exception is not `None`, else `result=` + `reprlib.repr(result)`; then
   `_callbacks` is read (missing: `AttributeError`) and, if the list object it is bound to is
   non-empty, `_format_callbacks` of that object; then, if `_source_traceback` is non-empty,
   `created at {file}:{line}` of its last frame (read after the callbacks were formatted).
4. `_format_callbacks(cb)` for every size of the list object `cb` (`size` taken once, on entry):
   `cb=[]`; one callback; two, `cb[1]` read from that same object after the first was formatted;
   three or more as `'{}, <{} more>, {}'` of the first, `size - 2` and `cb[-1]`, read from that
   same object after the first was formatted. The local is the object, not the future's
   attribute: only the object's elements at that moment count (an `IndexError` if the first
   `format_cb` emptied or shortened it in place), whatever the future's `_callbacks` is then
   bound to (deleted or rebound).

*CPython's classes (`ops0`)*, for any C `log10` (`CW.clog10`, part of the world), a future not
being repr'd whose `_callbacks` is a list object holding any list `cb` of the world's callables
(`CbFn`), in any
state, with any source traceback, whose exception (if finished with one) is an exception object
(what `set_exception` stores) with `ArgPlain` arguments, and whose result (if finished without
one) is `PlainV`:
5. the outcome of `stateOut` (`exception=` + `BaseException_repr`: `Name()`, `Name(repr(a))`,
   `Name(repr(a), repr(b), ...)` with `str` arguments quoted by `unicode_repr`; or `result=` +
   `reprlib.repr(result)`, where an `int` beyond `sys.get_int_max_str_digits()` gives
   `<int instance with roughly k digits (limit at L) at 0x...>` with `k` CPython's binary64
   estimate `1 + int(math.log10(abs(x)))` and its `ValueError` left behind, else the
   `maxlong`/`maxstring`/`maxother` cuts), then the callbacks by `cbText` (all sizes, `<n more>`
   from three on) and `created at`: `<{name} {info}>`; an exception of `math.log10`/`int()`
   (a C `log10` returning an infinity or a NaN) propagates;
6. the estimate is not the digit count: for every C `log10`, `10**5000 - 1` (5000 digits) and
   `10**5000` (5001 digits) get the same `reprlib.repr` (`_PyLong_Frexp` rounds both to the
   same `(x, e)`);
7. with glibc's values at the two points `loghelper_int` evaluates (`log10(x) =
   -0x1.bb4d42d25bf5ep-4`, `log10(2.0) = 0x1.34413509f79ffp-2`, both the correctly rounded
   values, 0.41 and 0.05 ulp from the exact ones), `10**5000 - 1` is `roughly 5001 digits`;
8. `str`'s quote: `repr("it's")` is double-quoted, `repr('a\'b"c')` keeps single quotes and
   escapes `'`, a text with neither is single-quoted; so `ValueError("it's")` renders as
   `ValueError("it's")`;
9. an exception whose single argument is an `int` beyond the digit limit: `repr(future)` raises
   that `ValueError` (from `BaseException_repr`), and the mark is removed;
10. a finished future whose result is itself: `result=...` (the recursion guard, then the
   `maxother` cut of `repr_instance`);
11. `_callbacks` missing (`__init__` never ran) on a pending future: `AttributeError`, and the
   mark is removed.

*Aliasing (`ops0`)*: a pending future with no source traceback whose `_callbacks` list object
holds `(CB(k), ctx)` first and at least one more callback, where `CB(k)`'s `__qualname__` lookup
(in `format_cb(cb[0][0])`) acts on this future's `_callbacks`:
12. `fut._callbacks.clear()`: `IndexError('list index out of range')` (from `cb[1]` or
   `cb[-1]`), the list left empty;
13. `fut._callbacks.pop()`: with two callbacks, `IndexError`; with `(CB(k), ctx) :: mid ++ [b, z]`
   the last one shown is `b`, not `z`, after `<len(mid) + 1 more>` (the size counted before
   the pop);
14. `del fut._callbacks`: the text of the original list (`cbText`), the attribute left deleted;
15. `fut._callbacks = []`: the text of the original list, the attribute bound to a new empty
   list. -/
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
      | some r =>
        bindR (if (w1.cbl r).isEmpty then (w1, .ok info)
          else bindR (formatCallbacks P r w1) fun s w2 => (w2, .ok (info ++ [s]))) fun info w3 =>
        match (w3.af i).srcTb.getLast? with
        | none => (w3, .ok info)
        | some fr => (w3, .ok (info ++ [s!"created at {fr.1}:{fr.2}"]))) ∧
  (∀ (P : Ops) (w : CW) (r : Nat),
    formatCallbacks P r w =
      match w.cbl r with
      | [] => (w, .ok "cb=[]")
      | [a] => bindR (P.fmtCb a.1 w) fun s w1 => (w1, .ok s!"cb=[{s}]")
      | [a, _] => bindR (P.fmtCb a.1 w) fun s w1 =>
        match (w1.cbl r)[1]? with
        | none => raisedNew w1 .indexE [.str "list index out of range"]
        | some b => bindR (P.fmtCb b.1 w1) fun t w2 => (w2, .ok s!"cb=[{s}, {t}]")
      | a :: _ => bindR (P.fmtCb a.1 w) fun s w1 =>
        match (w1.cbl r).getLast? with
        | none => raisedNew w1 .indexE [.str "list index out of range"]
        | some b => bindR (P.fmtCb b.1 w1) fun t w2 =>
          (w2, .ok s!"cb=[{s}, <{(w.cbl r).length - 2} more>, {t}]")) ∧
  (∀ (n : Nat) (w : CW) (i r : Nat) (cb : List (V × V)), i ∉ w.reprOn →
    (w.af i).cbs = some r → w.cbl r = cb → (∀ c ∈ cb, CbFn w c.1) →
    ((w.af i).st = .finished → (w.af i).exc ≠ .none →
      ∃ j, (w.af i).exc = .exc j ∧ ∀ a ∈ (w.ex j).args, ArgPlain w a) →
    ((w.af i).st = .finished → (w.af i).exc = .none → PlainV w (w.af i).result) →
    afRepr (ops0 (n + 2)) i w =
      match stateOut w (w.af i) with
      | (w1, .ok info) => (w1, .ok s!"<{(w.af i).name} {" ".intercalate (info ++
          (if cb.isEmpty then [] else [cbText w1 cb]) ++ tbText (w.af i).srcTb)}>")
      | (w1, .error e) => (w1, .error e)) ∧
  (∀ w : CW, w.maxStrDigits = 4300 →
    rlOut w (.int (10 ^ 5000 - 1)) = rlOut w (.int (10 ^ 5000))) ∧
  (∀ w : CW, w.maxStrDigits = 4300 →
    (w.clog10 (PyLean.Binary64.F64.ofBits 0x3FE8F1040081B288)).1 =
      PyLean.Binary64.F64.ofBits 0xBFBBB4D42D25BF5E →
    (w.clog10 (PyLean.Binary64.F64.ofBits 0x4000000000000000)).1 =
      PyLean.Binary64.F64.ofBits 0x3FD34413509F79FF →
    rlOut w (.int (10 ^ 5000 - 1)) =
      (w.withExc { cls := .valueE, args := [.str (intLimitMsg 4300)] },
       .ok "<int instance with roughly 5001 digits (limit at 4300) at 0x?>")) ∧
  (reprStr "it's" = "\"it's\"" ∧ reprStr "a'b\"c" = "'a\\'b\"c'" ∧ reprStr "ab" = "'ab'" ∧
    ∀ (w : CW) (j : Nat), (w.ex j).cls = .valueE → (w.ex j).args = [.str "it's"] →
      brepr w (.exc j) = "ValueError(\"it's\")") ∧
  (∀ (n : Nat) (w : CW) (i j : Nat) (k : Int), i ∉ w.reprOn → (w.af i).st = .finished →
    (w.af i).exc = .exc j → (w.ex j).args = [.int k] → intReprRaises w.maxStrDigits k = true →
    afRepr (ops0 (n + 2)) i w =
      (w.withExc { cls := .valueE, args := [.str (intLimitMsg w.maxStrDigits)] },
       .error (.exc w.nex))) ∧
  (∀ (n : Nat) (w : CW) (i r : Nat), i ∉ w.reprOn → (w.af i).cbs = some r → w.cbl r = [] →
    (w.af i).srcTb = [] →
    (w.af i).st = .finished → (w.af i).exc = .none → (w.af i).result = .afut i →
      afRepr (ops0 (n + 2)) i w =
        (w, .ok s!"<{(w.af i).name} {" ".intercalate ["finished",
          "result=" ++ rcut w.aRepr.maxother w.aRepr.fillvalue "..."]}>")) ∧
  (∀ (n : Nat) (w : CW) (i : Nat), i ∉ w.reprOn → (w.af i).st = .pending → (w.af i).cbs = none →
    afRepr (ops0 (n + 2)) i w =
      ((w.withExc { cls := .attribute, args := [.str (attrMsg (w.af i).name "_callbacks")] }),
       .error (.exc w.nex))) ∧
  AliasSpec

/-! ## Proofs -/

theorem ite_app {α β : Type} {c : Prop} [Decidable c] (f g : α → β) (x : α) :
    (if c then f else g) x = if c then f x else g x := by split <;> rfl

@[simp] theorem toString_str' (s : String) : toString s = s := rfl

theorem fmtCb0_eq (v : V) (w : CW) (h : CbFn w v) : fmtCb0 v w = (w, .ok (fmtCbS w v)) := by
  cases v with
  | ucb k =>
    simp only [CbFn] at h
    simp only [fmtCb0, M.bind_run, getW_run]
    rw [h]
    rfl
  | _ => rfl

theorem CbFn_of_cbMut (w w1 : CW) (v : V) (h : w1.cbMut = w.cbMut) (hv : CbFn w v) : CbFn w1 v := by
  cases v with
  | ucb k => simp only [CbFn] at hv ⊢; rw [h]; exact hv
  | _ => exact hv

theorem fmtCbS_ucb (w : CW) (k : Nat) : fmtCbS w (.ucb k) = s!"CB({k})()" := rfl

theorem fmtCbS_fn (w w1 : CW) (v : V) (hv : CbFn w v) : fmtCbS w1 v = fmtCbS w v := by
  cases v <;> simp_all [CbFn, fmtCbS]

theorem fmtCb0_hook_ok (k i : Nat) (m : CbMut) (w w1 : CW) (h : w.cbMut.lookup k = some (i, m))
    (ha : applyMut i m w = (w1, .ok ())) : fmtCb0 (.ucb k) w = (w1, .ok s!"CB({k})()") := by
  simp [fmtCb0, h, capture, ha]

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

theorem run_dite {α : Type} {c : Prop} [Decidable c] (a : c → M α) (b : ¬c → M α) (w : CW) :
    (if h : c then a h else b h) w = if h : c then a h w else b h w := by split <;> rfl

theorem rcfg_run (w : CW) : rcfg w = (w, .ok w.aRepr) := rfl

theorem rlRepr_eq (P : Ops) (x : V) (w : CW) : rlRepr P x w = rl1 P x w.aRepr.maxlevel w := rfl

theorem cw_ro_eta (w : CW) (l : List Nat) (h : w.reprOn = l) : { w with reprOn := l } = w := by
  cases w; cases h; rfl

/-! ### `repr` of exceptions -/

theorem repr_argPlain (P : Ops) (w : CW) (a : V) (h : ArgPlain w a) :
    repr0 P a w = (w, .ok (brepr1 a)) := by
  cases a <;> simp_all [ArgPlain, repr0, brepr, brepr1, M.bind_run, getW_run, M.pure_run]

theorem reprList_plain (m : Nat) (w : CW) (args : List V) (h : ∀ a ∈ args, ArgPlain w a) :
    reprList (ops0 (m + 1)) args w = (w, .ok (args.map brepr1)) := by
  induction args with
  | nil => rfl
  | cons a as ih =>
    simp only [reprList, M.bind_run, ops0_repr, repr_argPlain _ w a (h a (by simp)),
      ih (fun b hb => h b (by simp [hb])), M.pure_run, List.map_cons]

theorem repr_excPlain (m : Nat) (w : CW) (j : Nat) (h : ∀ a ∈ (w.ex j).args, ArgPlain w a) :
    repr0 (ops0 (m + 1)) (.exc j) w = (w, .ok (brepr w (.exc j))) := by
  simp only [repr0, M.bind_run, getW_run]
  rcases hargs : (w.ex j).args with _ | ⟨a, _ | ⟨b, rest⟩⟩
  · simp [brepr, hargs]
  · have ha := repr_argPlain (ops0 m) w a (h a (by simp [hargs]))
    simp [brepr, hargs, ha]
  · rw [hargs] at h
    have hl := reprList_plain m w (a :: b :: rest) h
    simp [brepr, hargs, hl]

/-! ### `pyR` and `reprIntBig` change only the exception table -/

theorem bind_pyR_err {α β : Type} (e : PyExc) (k : α → M β) (w : CW) :
    (pyR (.error e) >>= k) w = pyR (.error e) w := by cases e <;> rfl

theorem reprIntBig_frame (k : Int) (w : CW) (l : List Nat) :
    reprIntBig k { w with reprOn := l } =
      ({ (reprIntBig k w).1 with reprOn := l }, (reprIntBig k w).2) ∧
    (reprIntBig k w).1.af = w.af ∧ (reprIntBig k w).1.reprOn = w.reprOn ∧
    (reprIntBig k w).1.cbl = w.cbl ∧ (reprIntBig k w).1.cbMut = w.cbMut := by
  simp only [reprIntBig, M.bind_run, getW_run]
  rcases h1 : PyLean.MathInt.math_log10 w.clog10 (.int (k.natAbs : Int)) with e | lg
  · cases e <;> refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> first | rfl | trivial
  · simp only [pyR, M.pure_run]
    rcases h2 : PyLean.Binary64.PyLong_FromDouble lg with e | t
    · cases e <;> refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> first | rfl | trivial
    · simp only [M.pure_run]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> first | rfl | trivial

theorem rlOut_frame (w : CW) (v : V) (l : List Nat) :
    rlOut { w with reprOn := l } v = ({ (rlOut w v).1 with reprOn := l }, (rlOut w v).2) ∧
    (rlOut w v).1.af = w.af ∧ (rlOut w v).1.reprOn = w.reprOn ∧
    (rlOut w v).1.cbl = w.cbl ∧ (rlOut w v).1.cbMut = w.cbMut := by
  cases v with
  | int k =>
    by_cases hr : intReprRaises w.maxStrDigits k = true
    · have := reprIntBig_frame k (w.withExc { cls := .valueE, args := [.str (intLimitMsg w.maxStrDigits)] }) l
      simp only [rlOut, hr, ↓reduceIte]
      exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2.1, this.2.2.2.2⟩
    · simp only [rlOut, hr]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> first | rfl | trivial
  | _ => refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> first | rfl | trivial

theorem brepr_ro (w : CW) (l : List Nat) (v : V) : brepr { w with reprOn := l } v = brepr w v := by
  cases v <;> rfl

theorem stateOut_frame (w : CW) (x : AF) (l : List Nat) :
    stateOut { w with reprOn := l } x = ({ (stateOut w x).1 with reprOn := l }, (stateOut w x).2) ∧
    (stateOut w x).1.af = w.af ∧ (stateOut w x).1.reprOn = w.reprOn ∧
    (stateOut w x).1.cbl = w.cbl ∧ (stateOut w x).1.cbMut = w.cbMut := by
  by_cases hs : x.st = .finished
  · by_cases he : x.exc = .none
    · obtain ⟨h1, h2, h3, h4, h5⟩ := rlOut_frame w x.result l
      simp only [stateOut, hs, he, ↓reduceIte, ne_eq, not_true_eq_false, h1]
      rcases hr : rlOut w x.result with ⟨w1, e | r⟩ <;> rw [hr] at h2 h3 h4 h5 <;>
        exact ⟨rfl, h2, h3, h4, h5⟩
    · simp only [stateOut, hs, he, ↓reduceIte, ne_eq, not_false_eq_true, brepr_ro]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> first | rfl | trivial
  · simp only [stateOut, hs, ↓reduceIte]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> first | rfl | trivial

/-! ### `reprlib.repr` of a plain object -/

theorem reprIntR_err (P : Ops) (k : Int) (w w1 : CW) (j : Nat)
    (h : P.repr (.int k) w = (w1, .error (.exc j))) (hv : (w1.ex j).cls = .valueE)
    (hm : infixB "sys.set_int_max_str_digits()".toList (excStr w1 (.exc j)).toList = true) :
    reprIntR P k w = reprIntBig k w1 := by
  simp only [reprIntR, capture, M.bind_run, h, getW_run]
  rw [run_ite, if_pos (by simp [hv]), run_ite, if_pos hm]

theorem rlRepr_plain (n : Nat) (w : CW) (v : V) (hv : PlainV w v) :
    rlRepr (ops0 (n + 2)) v w = rlOut w v := by
  cases v with
  | int k =>
    by_cases hr : intReprRaises w.maxStrDigits k = true
    · have h0 : (ops0 (n + 2)).repr (.int k) w =
          (w.withExc { cls := .valueE, args := [.str (intLimitMsg w.maxStrDigits)] }, .error (.exc w.nex)) := by
        simp [repr0, hr, bind, getW, raiseNew, newExc, raise, CW.withExc]
      have h1 := reprIntR_err (ops0 (n + 2)) k w _ w.nex h0 (by simp [CW.withExc])
        (by simpa [CW.withExc, excStr] using infix_limitMsg w.maxStrDigits)
      rw [rlRepr_eq, rl1.eq_def]
      simp only [M.bind_run, getW_run, typeName, typeModule, disp_int, disp_int']
      rw [h1]
      simp [rlOut, hr]
    · have hr' : intReprRaises w.maxStrDigits k = false := by simpa using hr
      rw [rlRepr_eq, rl1.eq_def]
      simp [typeName, typeModule, disp_int', reprIntR, capture, repr0, hr', rcfg, rlOut, bind, pure]
  | str s =>
    rw [rlRepr_eq, rl1.eq_def]
    simp only [M.bind_run, getW_run, typeName, typeModule, disp_str, disp_str']
    simp only [reprStrR, rcfg_run, M.bind_run, getW_run, M.pure_run, ops0_repr, repr0, brepr,
      brepr1, run_ite, rlOut, strS]
    split <;> (try split) <;> first | rfl | omega
  | none =>
    rw [rlRepr_eq, rl1.eq_def]
    simp [typeName, typeModule, disp_none', reprInstR, capture, repr0, rcfg, rlOut, bind, pure]
  | bool b =>
    rw [rlRepr_eq, rl1.eq_def]
    simp [typeName, typeModule, disp_bool', reprInstR, capture, repr0, rcfg, rlOut, bind, pure]
  | ucb k =>
    rw [rlRepr_eq, rl1.eq_def]
    simp [typeName, typeModule, disp_main, disp_main', reprInstR, capture, repr0, rcfg, rlOut, bind, pure]
  | loop l =>
    rw [rlRepr_eq, rl1.eq_def]
    simp [typeName, typeModule, disp_main, disp_main', reprInstR, capture, repr0, rcfg, rlOut, bind, pure]
  | exc j =>
    have he := repr_excPlain n w j hv
    rw [rlRepr_eq, rl1.eq_def]
    simp only [M.bind_run, getW_run]
    rw [disp_exc]
    simp [reprInstR, capture, ops0_repr, he, rcfg, rlOut, bind, pure]
  | _ => exact hv.elim

theorem tbText_eq (fr : List (String × Int)) :
    tbText fr = match fr.getLast? with
      | none => []
      | some f => [s!"created at {f.1}:{f.2}"] := rfl
theorem cbText_ro (w : CW) (l : List Nat) (cb : List (V × V)) :
    cbText { w with reprOn := l } cb = cbText w cb := rfl

theorem reprInfo_gen (P : Ops) (w : CW) (i : Nat) :
    reprInfo P i w =
      bindR (if (w.af i).st = .finished then
          (if (w.af i).exc ≠ .none then
            bindR (P.repr (w.af i).exc w) fun r w1 => (w1, .ok [(w.af i).st.lower, s!"exception={r}"])
          else bindR (rlRepr P (w.af i).result w) fun r w1 => (w1, .ok [(w.af i).st.lower, s!"result={r}"]))
        else (w, .ok [(w.af i).st.lower])) fun info w1 =>
      match (w1.af i).cbs with
      | none => raisedNew w1 .attribute [.str (attrMsg (w1.af i).name "_callbacks")]
      | some r =>
        bindR (if (w1.cbl r).isEmpty then (w1, .ok info)
          else bindR (formatCallbacks P r w1) fun s w2 => (w2, .ok (info ++ [s]))) fun info w3 =>
        match (w3.af i).srcTb.getLast? with
        | none => (w3, .ok info)
        | some fr => (w3, .ok (info ++ [s!"created at {fr.1}:{fr.2}"])) := by
  by_cases hs : (w.af i).st = .finished
  · by_cases he : (w.af i).exc = .none
    · rcases h1 : rlRepr P (w.af i).result w with ⟨w1, e | r⟩
      · simp [reprInfo, bindR, bind, pure, getAF, getW, attrErr, typeName, raisedNew, raiseNew, newExc, raise, CW.withExc, *]
      · rcases h2 : (w1.af i).cbs with _ | rr
        · simp [reprInfo, bindR, bind, pure, getAF, getW, attrErr, typeName, raisedNew, raiseNew, newExc, raise, CW.withExc, *]
        · rcases h3 : w1.cbl rr with _ | ⟨c0, cs⟩
          · rcases h4 : (w1.af i).srcTb.getLast? with _ | fr <;> simp [reprInfo, bindR, bind, pure, getAF, getW, attrErr, typeName, raisedNew, raiseNew, newExc, raise, CW.withExc, *]
          · rcases h5 : formatCallbacks P rr w1 with ⟨w2, e | t⟩
            · simp [reprInfo, bindR, bind, pure, getAF, getW, attrErr, typeName, raisedNew, raiseNew, newExc, raise, CW.withExc, *]
            · rcases h4 : (w2.af i).srcTb.getLast? with _ | fr <;> simp [reprInfo, bindR, bind, pure, getAF, getW, attrErr, typeName, raisedNew, raiseNew, newExc, raise, CW.withExc, *]
    · rcases h1 : P.repr (w.af i).exc w with ⟨w1, e | r⟩
      · simp [reprInfo, bindR, bind, pure, getAF, getW, attrErr, typeName, raisedNew, raiseNew, newExc, raise, CW.withExc, *]
      · rcases h2 : (w1.af i).cbs with _ | rr
        · simp [reprInfo, bindR, bind, pure, getAF, getW, attrErr, typeName, raisedNew, raiseNew, newExc, raise, CW.withExc, *]
        · rcases h3 : w1.cbl rr with _ | ⟨c0, cs⟩
          · rcases h4 : (w1.af i).srcTb.getLast? with _ | fr <;> simp [reprInfo, bindR, bind, pure, getAF, getW, attrErr, typeName, raisedNew, raiseNew, newExc, raise, CW.withExc, *]
          · rcases h5 : formatCallbacks P rr w1 with ⟨w2, e | t⟩
            · simp [reprInfo, bindR, bind, pure, getAF, getW, attrErr, typeName, raisedNew, raiseNew, newExc, raise, CW.withExc, *]
            · rcases h4 : (w2.af i).srcTb.getLast? with _ | fr <;> simp [reprInfo, bindR, bind, pure, getAF, getW, attrErr, typeName, raisedNew, raiseNew, newExc, raise, CW.withExc, *]
  · rcases h2 : (w.af i).cbs with _ | rr
    · simp [reprInfo, bindR, bind, pure, getAF, getW, attrErr, typeName, raisedNew, raiseNew, newExc, raise, CW.withExc, *]
    · rcases h3 : w.cbl rr with _ | ⟨c0, cs⟩
      · rcases h4 : (w.af i).srcTb.getLast? with _ | fr <;> simp [reprInfo, bindR, bind, pure, getAF, getW, attrErr, typeName, raisedNew, raiseNew, newExc, raise, CW.withExc, *]
      · rcases h5 : formatCallbacks P rr w with ⟨w2, e | t⟩
        · simp [reprInfo, bindR, bind, pure, getAF, getW, attrErr, typeName, raisedNew, raiseNew, newExc, raise, CW.withExc, *]
        · rcases h4 : (w2.af i).srcTb.getLast? with _ | fr <;> simp [reprInfo, bindR, bind, pure, getAF, getW, attrErr, typeName, raisedNew, raiseNew, newExc, raise, CW.withExc, *]

theorem cbItem_zero (r : Nat) (w : CW) (a : V × V) (l : List (V × V)) (h : w.cbl r = a :: l) :
    cbItem r 0 w = (w, .ok a) := by
  simp [cbItem, h]

theorem cbItem_one (r : Nat) (w : CW) :
    cbItem r 1 w = match (w.cbl r)[1]? with
      | none => raisedNew w .indexE [.str "list index out of range"]
      | some b => (w, .ok b) := by
  simp only [cbItem, M.bind_run, getCbl_run]
  rcases h : (w.cbl r)[1]? with _ | b <;> simp [h]

theorem cbItem_neg1 (r : Nat) (w : CW) :
    cbItem r (-1) w = match (w.cbl r).getLast? with
      | none => raisedNew w .indexE [.str "list index out of range"]
      | some b => (w, .ok b) := by
  simp only [cbItem, M.bind_run, getCbl_run]
  rcases hl : w.cbl r with _ | ⟨x, l⟩
  · simp
  · have hj : ((((x :: l).length : Int) + -1).toNat) = l.length := by simp; omega
    have h0 : (0 : Int) ≤ ((x :: l).length : Int) + -1 := by simp only [List.length_cons]; omega
    have hg : (x :: l)[l.length]? = (x :: l).getLast? := by
      rw [List.getLast?_eq_getElem?]; simp
    simp only [show ((-1 : Int) < 0) = True from by decide, ↓reduceIte, h0, hj, hg]
    rcases h2 : (x :: l).getLast? with _ | b <;> simp

theorem formatCallbacks_gen (P : Ops) (w : CW) (r : Nat) :
    formatCallbacks P r w =
      match w.cbl r with
      | [] => (w, .ok "cb=[]")
      | [a] => bindR (P.fmtCb a.1 w) fun s w1 => (w1, .ok s!"cb=[{s}]")
      | [a, _] => bindR (P.fmtCb a.1 w) fun s w1 =>
        match (w1.cbl r)[1]? with
        | none => raisedNew w1 .indexE [.str "list index out of range"]
        | some b => bindR (P.fmtCb b.1 w1) fun t w2 => (w2, .ok s!"cb=[{s}, {t}]")
      | a :: _ => bindR (P.fmtCb a.1 w) fun s w1 =>
        match (w1.cbl r).getLast? with
        | none => raisedNew w1 .indexE [.str "list index out of range"]
        | some b => bindR (P.fmtCb b.1 w1) fun t w2 =>
          (w2, .ok s!"cb=[{s}, <{(w.cbl r).length - 2} more>, {t}]") := by
  rcases hl : w.cbl r with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
  · simp [formatCallbacks, hl, run_ite]
  · rcases h1 : P.fmtCb a.1 w with ⟨w1, e | s⟩ <;>
      simp [formatCallbacks, hl, run_ite, cbItem_zero r w a _ hl, h1, bindR]
  · rcases h1 : P.fmtCb a.1 w with ⟨w1, e | s⟩
    · simp [formatCallbacks, hl, run_ite, cbItem_zero r w a _ hl, h1, bindR]
    · rcases h2 : (w1.cbl r)[1]? with _ | b'
      · simp [formatCallbacks, hl, run_ite, cbItem_zero r w a _ hl, h1, bindR, cbItem_one, h2,
          raisedNew]
      · rcases h3 : P.fmtCb b'.1 w1 with ⟨w2, e | t⟩ <;>
          simp [formatCallbacks, hl, run_ite, cbItem_zero r w a _ hl, h1, bindR, cbItem_one, h2, h3,
            String.append_assoc]
  · rcases h1 : P.fmtCb a.1 w with ⟨w1, e | s⟩
    · simp [formatCallbacks, hl, run_ite, cbItem_zero r w a _ hl, h1, bindR]
    · rcases h2 : (w1.cbl r).getLast? with _ | z
      · simp [formatCallbacks, hl, run_ite, cbItem_zero r w a _ hl, h1, bindR, cbItem_neg1, h2,
          raisedNew]
      · rcases h3 : P.fmtCb z.1 w1 with ⟨w2, e | t⟩ <;>
          simp [formatCallbacks, hl, run_ite, cbItem_zero r w a _ hl, h1, bindR, cbItem_neg1, h2, h3,
            String.append_assoc]

/-- `formatCallbacks` on three or more callbacks. -/
theorem formatCallbacks_ge3 (P : Ops) (w : CW) (r : Nat) (a b c : V × V) (rest : List (V × V))
    (hl : w.cbl r = a :: b :: c :: rest) :
    formatCallbacks P r w =
      bindR (P.fmtCb a.1 w) fun s w1 =>
        match (w1.cbl r).getLast? with
        | none => raisedNew w1 .indexE [.str "list index out of range"]
        | some z => bindR (P.fmtCb z.1 w1) fun t w2 =>
          (w2, .ok s!"cb=[{s}, <{rest.length + 1} more>, {t}]") := by
  rw [formatCallbacks_gen, hl]
  simp

theorem fmtCbs_ops0 (n : Nat) (w : CW) (r : Nat) (cb : List (V × V)) (h : w.cbl r = cb)
    (hf : ∀ c ∈ cb, CbFn w c.1) (hne : cb ≠ []) :
    formatCallbacks (ops0 n) r w = (w, .ok (cbText w cb)) := by
  rw [formatCallbacks_gen, h]
  match cb, h, hf, hne with
  | [a], h, hf, _ => simp [fmtCb0_eq a.1 w (hf a (by simp)), bindR, cbText]
  | [a, b], h, hf, _ =>
    simp [fmtCb0_eq a.1 w (hf a (by simp)), fmtCb0_eq b.1 w (hf b (by simp)), bindR, cbText, h,
      String.append_assoc]
  | a :: b :: c :: rest, h, hf, _ =>
    obtain ⟨z, hz⟩ : ∃ z, (a :: b :: c :: rest).getLast? = some z :=
      ⟨_, List.getLast?_eq_some_getLast (by simp)⟩
    have hzf := hf z (List.mem_of_getLast? hz)
    simp [fmtCb0_eq a.1 w (hf a (by simp)), fmtCb0_eq z.1 w hzf, bindR, cbText, h, hz,
      String.append_assoc]

theorem reprInfo_ops0 (n : Nat) (w : CW) (i r : Nat) (cb : List (V × V))
    (hc : (w.af i).cbs = some r) (hr : w.cbl r = cb) (hf : ∀ c ∈ cb, CbFn w c.1)
    (hx : (w.af i).st = .finished → (w.af i).exc ≠ .none →
      ∃ j, (w.af i).exc = .exc j ∧ ∀ a ∈ (w.ex j).args, ArgPlain w a)
    (hp : (w.af i).st = .finished → (w.af i).exc = .none → PlainV w (w.af i).result) :
    reprInfo (ops0 (n + 2)) i w =
      match stateOut w (w.af i) with
      | (w1, .ok info) =>
        (w1, .ok (info ++ (if cb.isEmpty then [] else [cbText w1 cb]) ++ tbText (w.af i).srcTb))
      | (w1, .error e) => (w1, .error e) := by
  rw [reprInfo_gen]
  by_cases hs : (w.af i).st = .finished
  · by_cases he : (w.af i).exc = .none
    · have hr' := rlRepr_plain n w _ (hp hs he)
      obtain ⟨-, haf, -, hcbl, hmut⟩ := rlOut_frame w (w.af i).result []
      rcases ho : rlOut w (w.af i).result with ⟨w1, e | t⟩
      · simp [hs, he, hr', ho, bindR, stateOut]
      · rw [ho] at haf hcbl hmut
        simp only at haf hcbl hmut
        rcases cb with _ | ⟨c0, cs⟩
        · cases h4 : (w.af i).srcTb.getLast? <;>
            simp [hs, he, hr', ho, bindR, haf, hc, hcbl, hr, h4, stateOut, tbText]
        · have hf' : ∀ c ∈ c0 :: cs, CbFn w1 c.1 := fun c hc' => CbFn_of_cbMut w w1 _ hmut (hf c hc')
          have hfm := fmtCbs_ops0 (n + 2) w1 r (c0 :: cs) (by rw [hcbl]; exact hr) hf' (by simp)
          cases h4 : (w.af i).srcTb.getLast? <;>
            simp [hs, he, hr', ho, bindR, haf, hc, hcbl, hr, h4, hfm, stateOut, tbText]
    · obtain ⟨j, hj, ha⟩ := hx hs he
      have hrep := repr_excPlain n w j ha
      rcases cb with _ | ⟨c0, cs⟩
      · cases h4 : (w.af i).srcTb.getLast? <;>
          simp [hs, hj, hrep, bindR, hc, hr, h4, stateOut, tbText]
      · have hfm := fmtCbs_ops0 (n + 2) w r (c0 :: cs) hr hf (by simp)
        cases h4 : (w.af i).srcTb.getLast? <;>
          simp [hs, hj, hrep, bindR, hc, hr, h4, hfm, stateOut, tbText]
  · rcases cb with _ | ⟨c0, cs⟩
    · cases h4 : (w.af i).srcTb.getLast? <;> simp [hs, bindR, hc, hr, h4, stateOut, tbText]
    · have hfm := fmtCbs_ops0 (n + 2) w r (c0 :: cs) hr hf (by simp)
      cases h4 : (w.af i).srcTb.getLast? <;> simp [hs, bindR, hc, hr, h4, hfm, stateOut, tbText]

theorem rlRepr_self (n : Nat) (w : CW) (i : Nat) (h : i ∈ w.reprOn) :
    rlRepr (ops0 (n + 2)) (.afut i) w = (w, .ok (rcut w.aRepr.maxother w.aRepr.fillvalue "...")) := by
  rw [rlRepr_eq, rl1.eq_def]
  simp only [M.bind_run, getW_run, typeName, typeModule]
  rw [rlDispatch_inst _ _ (by decide) (by decide) (by decide)]
  simp [reprInstR, capture, ops0_repr, repr0, afRepr, h, rcfg_run, M.bind_run, getW_run]

/-! ### The digit estimate at `10**5000` -/

theorem frexp_5000 : PyLean.MathInt._PyLong_Frexp (((10 : Int) ^ 5000 - 1).natAbs : Int) =
    (PyLean.Binary64.F64.ofBits 0x3FE8F1040081B288, 16610) := by decide +kernel
theorem frexp_5000' : PyLean.MathInt._PyLong_Frexp (((10 : Int) ^ 5000).natAbs : Int) =
    (PyLean.Binary64.F64.ofBits 0x3FE8F1040081B288, 16610) := by decide +kernel
theorem ovf_5000 : PyLean.Binary64.PyLong_AsDouble (((10 : Int) ^ 5000 - 1).natAbs : Int) =
    .error (.overflowError "int too large to convert to float") := by decide +kernel
theorem ovf_5000' : PyLean.Binary64.PyLong_AsDouble (((10 : Int) ^ 5000).natAbs : Int) =
    .error (.overflowError "int too large to convert to float") := by decide +kernel
theorem pos_5000 : ¬ ((((10 : Int) ^ 5000 - 1).natAbs : Int) ≤ 0) := by decide +kernel
theorem pos_5000' : ¬ ((((10 : Int) ^ 5000).natAbs : Int) ≤ 0) := by decide +kernel
theorem raises_5000 : intReprRaises 4300 ((10 : Int) ^ 5000 - 1) = true := by decide +kernel
theorem raises_5000' : intReprRaises 4300 ((10 : Int) ^ 5000) = true := by decide +kernel

/-- `math.log10` of an `int` too large for a float: `fma(log10(2.0), e, log10(x))` of its
`_PyLong_Frexp`. -/
theorem log10_big (n : Int) (f : PyLean.MathInt.CFun1) (h0 : ¬ n ≤ 0) (m : String)
    (hov : PyLean.Binary64.PyLong_AsDouble n = .error (.overflowError m)) (x : PyLean.Binary64.F64)
    (e : Int) (hf : PyLean.MathInt._PyLong_Frexp n = (x, e)) :
    PyLean.MathInt.math_log10 f (.int n) =
      .ok (PyLean.Binary64.F64.fma (PyLean.MathInt.m_log10 f PyLean.MathInt.c2).1
        (PyLean.Binary64.F64.ofInt e) (PyLean.MathInt.m_log10 f x).1) := by
  simp only [PyLean.MathInt.math_log10, PyLean.MathInt.loghelper, PyLean.MathInt.Arg.intVal,
    PyLean.MathInt.loghelper_int, h0, ↓reduceIte, hov, hf]

theorem log10_5000_same (f : PyLean.MathInt.CFun1) :
    PyLean.MathInt.math_log10 f (.int (((10 : Int) ^ 5000 - 1).natAbs : Int)) =
      PyLean.MathInt.math_log10 f (.int (((10 : Int) ^ 5000).natAbs : Int)) := by
  rw [log10_big _ f pos_5000 _ ovf_5000 _ _ frexp_5000, log10_big _ f pos_5000' _ ovf_5000' _ _ frexp_5000']

theorem m_log10_pos (f : PyLean.MathInt.CFun1) (x : PyLean.Binary64.F64) (h1 : x.isFinite = true)
    (h2 : PyLean.Binary64.F64.lt PyLean.MathInt.c0 x = true) : PyLean.MathInt.m_log10 f x = f x := by
  simp [PyLean.MathInt.m_log10, h1, h2]

theorem estimate_same (w : CW) (hw : w.maxStrDigits = 4300) :
    rlOut w (.int (10 ^ 5000 - 1)) = rlOut w (.int (10 ^ 5000)) := by
  simp only [rlOut, hw, raises_5000, raises_5000', ↓reduceIte]
  simp only [reprIntBig, log10_5000_same]

theorem estimate_glibc (w : CW) (hw : w.maxStrDigits = 4300)
    (hm : (w.clog10 (PyLean.Binary64.F64.ofBits 0x3FE8F1040081B288)).1 =
      PyLean.Binary64.F64.ofBits 0xBFBBB4D42D25BF5E)
    (h2 : (w.clog10 (PyLean.Binary64.F64.ofBits 0x4000000000000000)).1 =
      PyLean.Binary64.F64.ofBits 0x3FD34413509F79FF) :
    rlOut w (.int (10 ^ 5000 - 1)) =
      (w.withExc { cls := .valueE, args := [.str (intLimitMsg 4300)] },
       .ok "<int instance with roughly 5001 digits (limit at 4300) at 0x?>") := by
  have hl : PyLean.MathInt.math_log10 w.clog10 (.int (((10 : Int) ^ 5000 - 1).natAbs : Int)) =
      .ok (PyLean.Binary64.F64.ofBits 0x40B3880000000000) := by
    rw [log10_big _ _ pos_5000 _ ovf_5000 _ _ frexp_5000,
      m_log10_pos _ _ (by decide +kernel) (by decide +kernel),
      m_log10_pos _ _ (by decide +kernel) (by decide +kernel)]
    rw [show PyLean.MathInt.c2 = PyLean.Binary64.F64.ofBits 0x4000000000000000 from rfl, hm, h2]
    exact congrArg Except.ok (by decide +kernel)
  have ht : PyLean.Binary64.PyLong_FromDouble (PyLean.Binary64.F64.ofBits 0x40B3880000000000) =
      .ok 5000 := by decide +kernel
  simp only [rlOut, hw, raises_5000, ↓reduceIte]
  simp only [reprIntBig, M.bind_run, getW_run, CW.withExc, hl, ht, pyR, M.pure_run, hw]
  rfl

theorem reprStr_its : reprStr "it's" = "\"it's\"" := by decide +kernel
theorem reprStr_both : reprStr "a'b\"c" = "'a\\'b\"c'" := by decide +kernel
theorem reprStr_ab : reprStr "ab" = "'ab'" := by decide +kernel

/-! ### Clause 2, and the aliasing clauses -/

theorem afRepr_gen (P : Ops) (w : CW) (i : Nat) (h : i ∉ w.reprOn) :
    afRepr P i w =
      match reprInfo P i { w with reprOn := i :: w.reprOn } with
      | (w2, .ok info) => ({ w2 with reprOn := w2.reprOn.erase i },
          .ok s!"<{(w2.af i).name} {" ".intercalate info}>")
      | (w2, .error e) => ({ w2 with reprOn := w2.reprOn.erase i }, .error e) := by
  simp only [afRepr, M.bind_run, getW_run, h, ↓reduceIte, modW_run, capture]
  rcases hr : reprInfo P i { w with reprOn := i :: w.reprOn } with ⟨w2, e | info⟩ <;>
    simp [hr, pure, raise, rethrow]

/-- `_future_repr_info` of a pending future with no source traceback and a non-empty callbacks
list: `_format_callbacks` of that list object. -/
theorem reprInfo_pending (P : Ops) (w : CW) (i r : Nat) (hs : (w.af i).st = .pending)
    (hc : (w.af i).cbs = some r) (hne : w.cbl r ≠ []) :
    reprInfo P i w =
      bindR (formatCallbacks P r w) fun s w2 => (w2, .ok (["pending", s] ++ tbText (w2.af i).srcTb)) := by
  rw [reprInfo_gen]
  rcases hl : w.cbl r with _ | ⟨x, l⟩
  · exact absurd hl hne
  · rcases h5 : formatCallbacks P r w with ⟨w2, e | t⟩
    · simp [hs, hc, hl, h5, bindR]
    · cases h4 : (w2.af i).srcTb.getLast? <;> simp [hs, hc, hl, h5, h4, bindR, tbText, FS.lower]

theorem applyMut_clear (i r : Nat) (w : CW) (hc : (w.af i).cbs = some r) :
    applyMut i .clear w = (w.setCbl r [], .ok ()) := by
  simp [applyMut, hc]

theorem applyMut_pop (i r : Nat) (w : CW) (x : V × V) (l : List (V × V)) (hc : (w.af i).cbs = some r)
    (hl : w.cbl r = x :: l) : applyMut i .pop w = (w.setCbl r (x :: l).dropLast, .ok ()) := by
  simp [applyMut, hc, hl]

theorem applyMut_del (i r : Nat) (w : CW) (hc : (w.af i).cbs = some r) :
    applyMut i .del w = (w.setAF i { w.af i with cbs := none }, .ok ()) := by
  simp [applyMut, hc]

theorem applyMut_rebind (i r : Nat) (w : CW) (hc : (w.af i).cbs = some r) :
    applyMut i .rebind w =
      ({ w with cbl := upd w.cbl w.ncbl [], ncbl := w.ncbl + 1 }.setAF i
        { w.af i with cbs := some w.ncbl }, .ok ()) := by
  simp [applyMut, hc, newCbl]

theorem cw_erase_eta (w : CW) (i : Nat) (w2 : CW) (h : w2.reprOn = i :: w.reprOn) :
    { w2 with reprOn := w2.reprOn.erase i } = { w2 with reprOn := w.reprOn } := by
  rw [h, List.erase_cons_head]

/-- A hook that leaves list `r`'s elements alone: the original list's text. -/
theorem fmtCbs_keep (n : Nat) (w w1 : CW) (r k i : Nat) (m : CbMut) (c : V) (rest : List (V × V))
    (hl : w.cbl r = (.ucb k, c) :: rest) (hne : rest ≠ [])
    (hk : w.cbMut.lookup k = some (i, m)) (ha : applyMut i m w = (w1, .ok ()))
    (h1 : w1.cbl r = w.cbl r) (hm : w1.cbMut = w.cbMut) (hf : ∀ x ∈ rest, CbFn w x.1) :
    formatCallbacks (ops0 n) r w = (w1, .ok (cbText w ((.ucb k, c) :: rest))) := by
  have hf1 : ∀ x ∈ rest, CbFn w1 x.1 := fun x hx => CbFn_of_cbMut w w1 _ hm (hf x hx)
  rcases rest with _ | ⟨z, _ | ⟨z2, rest'⟩⟩
  · exact absurd rfl hne
  · rw [formatCallbacks_gen, hl]
    have hz := hf1 z (by simp)
    simp [fmtCb0_hook_ok k i m w w1 hk ha, bindR, h1, hl, fmtCb0_eq z.1 w1 hz, cbText,
      fmtCbS_fn w w1 z.1 (hf z (by simp)), fmtCbS_ucb, String.append_assoc]
  · rw [formatCallbacks_ge3 _ w r _ z z2 rest' hl]
    obtain ⟨y, hy⟩ : ∃ y, ((V.ucb k, c) :: z :: z2 :: rest').getLast? = some y :=
      ⟨_, List.getLast?_eq_some_getLast (by simp)⟩
    have hym : y ∈ z :: z2 :: rest' := by
      have := List.mem_of_getLast? hy
      rcases List.mem_cons.mp this with h | h
      · -- the first element is the last only for a one-element list
        have hy' := hy
        rw [List.getLast?_eq_some_getLast (by simp)] at hy'
        have : y = (z :: z2 :: rest').getLast (by simp) := by
          simp only [Option.some.injEq] at hy'
          rw [← hy']; simp [List.getLast_cons]
        rw [this]; exact List.getLast_mem _
      · exact h
    have hz := hf1 y hym
    simp [fmtCb0_hook_ok k i m w w1 hk ha, bindR, h1, hl, hy, fmtCb0_eq y.1 w1 hz, cbText,
      fmtCbS_fn w w1 y.1 (hf y hym), fmtCbS_ucb, String.append_assoc]

theorem aliasSpec_proven : AliasSpec := by
  intro n w i r k c rest h hs ht hc hl hne
  have hne' : w.cbl r ≠ [] := by simp [hl]
  have hs0 : ({ w with reprOn := i :: w.reprOn }.af i).st = .pending := hs
  have hc0 : ({ w with reprOn := i :: w.reprOn }.af i).cbs = some r := hc
  have hl0 : ({ w with reprOn := i :: w.reprOn }).cbl r = (.ucb k, c) :: rest := hl
  have hne0 : ({ w with reprOn := i :: w.reprOn }).cbl r ≠ [] := hne'
  refine ⟨fun hk => ?_, fun hk z hz => ?_, fun hk mid b z hz hb => ?_, fun hk hf => ?_,
    fun hk hlt hf => ?_⟩
  · -- clear
    have ha := applyMut_clear i r { w with reprOn := i :: w.reprOn } hc0
    rw [afRepr_gen _ w i h, reprInfo_pending _ _ i r hs0 hc0 hne0]
    rcases rest with _ | ⟨z, _ | ⟨z2, rest'⟩⟩
    · exact absurd rfl hne
    · rw [formatCallbacks_gen, hl0]
      simp [fmtCb0_hook_ok k i .clear { w with reprOn := i :: w.reprOn } _ hk ha, bindR, raisedNew, CW.withExc, CW.setCbl]
      all_goals (cases w; rfl)
    · rw [formatCallbacks_ge3 _ _ r _ z z2 rest' hl0]
      simp [fmtCb0_hook_ok k i .clear { w with reprOn := i :: w.reprOn } _ hk ha, bindR, raisedNew, CW.withExc, CW.setCbl]
      all_goals (cases w; rfl)
  · -- pop, two callbacks
    subst hz
    have ha := applyMut_pop i r { w with reprOn := i :: w.reprOn } _ _ hc0 hl0
    rw [afRepr_gen _ w i h, reprInfo_pending _ _ i r hs0 hc0 hne0, formatCallbacks_gen, hl0]
    simp [fmtCb0_hook_ok k i .pop { w with reprOn := i :: w.reprOn } _ hk ha, bindR, raisedNew, CW.withExc, CW.setCbl]
    all_goals (cases w; rfl)
  · -- pop, three or more: the element before the old last
    subst hz
    obtain ⟨a2, a3, rest', heq⟩ : ∃ a2 a3 rest', mid ++ [b, z] = a2 :: a3 :: rest' := by
      rcases mid with _ | ⟨m1, _ | ⟨m2, mid'⟩⟩
      · exact ⟨b, z, [], rfl⟩
      · exact ⟨m1, b, [z], rfl⟩
      · exact ⟨m1, m2, mid' ++ [b, z], rfl⟩
    have hlen : rest'.length = mid.length := by
      have := congrArg List.length heq; simp at this; omega
    have ha := applyMut_pop i r { w with reprOn := i :: w.reprOn } _ _ hc0 hl0
    have hdrop : ((V.ucb k, c) :: (mid ++ [b, z])).dropLast = (V.ucb k, c) :: (mid ++ [b]) := by
      rw [← List.cons_append, List.dropLast_append_cons]; simp
    have hlast : ((V.ucb k, c) :: (mid ++ [b])).getLast? = some b := by
      rw [← List.cons_append, List.getLast?_concat]
    rw [afRepr_gen _ w i h, reprInfo_pending _ _ i r hs0 hc0 hne0,
      formatCallbacks_ge3 _ _ r _ a2 a3 rest' (by rw [hl0, heq])]
    rw [hdrop] at ha
    have hb' := CbFn_of_cbMut w ({ w with reprOn := i :: w.reprOn }.setCbl r
      ((V.ucb k, c) :: (mid ++ [b]))) b.1 rfl hb
    simp [fmtCb0_hook_ok k i .pop { w with reprOn := i :: w.reprOn } _ hk ha, bindR, hlast,
      fmtCb0_eq b.1 _ hb', fmtCbS_fn w _ b.1 hb, hlen, tbText, ht, fmtCbS_ucb, String.append_assoc]
    try simp only [CW.setCbl, List.erase_cons_head]
    all_goals (cases w; first | rfl | exact ⟨rfl, rfl⟩ | exact ⟨trivial, rfl⟩)
  · -- del
    have ha := applyMut_del i r { w with reprOn := i :: w.reprOn } hc0
    have hfm := fmtCbs_keep (n + 2) { w with reprOn := i :: w.reprOn } _ r k i .del c rest hl0 hne
      hk ha rfl rfl hf
    rw [afRepr_gen _ w i h, reprInfo_pending _ _ i r hs0 hc0 hne0, hfm]
    simp [bindR, tbText, ht, CW.setAF, cbText_ro]
    all_goals (cases w; rfl)
  · -- rebind
    have ha := applyMut_rebind i r { w with reprOn := i :: w.reprOn } hc0
    have hfm := fmtCbs_keep (n + 2) { w with reprOn := i :: w.reprOn } _ r k i .rebind c rest hl0
      hne hk ha (by
        show upd w.cbl w.ncbl [] r = w.cbl r
        simp [upd, Nat.ne_of_lt hlt]) rfl hf
    rw [afRepr_gen _ w i h, reprInfo_pending _ _ i r hs0 hc0 hne0, hfm]
    simp [bindR, tbText, ht, CW.setAF, cbText_ro]
    all_goals (cases w; rfl)

theorem reprSpec_proven : ReprSpec := by
  refine ⟨fun P w i h => ?_, fun P w i h => ?_, fun P w i => reprInfo_gen P w i,
    fun P w r => formatCallbacks_gen P w r,
    fun n w i r cb h hc hr hf hx hp => ?_, estimate_same, estimate_glibc,
    ⟨reprStr_its, reprStr_both, reprStr_ab, fun w j hc ha => ?_⟩,
    fun n w i j k h hs hj ha hr => ?_,
    fun n w i r h hc hr0 ht hs he hr => ?_, fun n w i h hs hc => ?_, aliasSpec_proven⟩
  · simp [afRepr, h, bind, pure]
  · simp only [afRepr, M.bind_run, getW_run, h, ↓reduceIte, modW_run, capture]
    rcases hr : reprInfo P i { w with reprOn := i :: w.reprOn } with ⟨w2, e | info⟩ <;>
      simp [hr, pure, raise, rethrow]
  · have h1 : reprInfo (ops0 (n + 2)) i { w with reprOn := i :: w.reprOn } =
        match stateOut { w with reprOn := i :: w.reprOn } (w.af i) with
        | (w1, .ok info) =>
          (w1, .ok (info ++ (if cb.isEmpty then [] else [cbText w1 cb]) ++ tbText (w.af i).srcTb))
        | (w1, .error e) => (w1, .error e) :=
      reprInfo_ops0 n { w with reprOn := i :: w.reprOn } i r cb hc hr hf hx hp
    obtain ⟨hro, haf, hrr, -, -⟩ := stateOut_frame w (w.af i) (i :: w.reprOn)
    rw [hro] at h1
    simp only [afRepr, M.bind_run, getW_run, h, ↓reduceIte, modW_run, capture]
    rw [h1]
    rcases hs : stateOut w (w.af i) with ⟨w1, e | info⟩
    · rw [hs] at hrr
      simp only at hrr
      simp only [rethrow, raise_run, List.erase_cons_head]
      exact congrArg (·, _) (cw_ro_eta w1 _ hrr)
    · rw [hs] at haf hrr
      simp only at haf hrr
      simp only [rethrow, getAF, M.bind_run, M.pure_run, List.erase_cons_head, cbText_ro]
      rw [cw_ro_eta w1 _ hrr, haf]
  · simp only [brepr, ha, hc, ECls.name, brepr1, reprStr_its]
    decide
  · have hrep : (ops0 (n + 2)).repr (.exc j) { w with reprOn := i :: w.reprOn } =
        ({ w with reprOn := i :: w.reprOn }.withExc
          { cls := .valueE, args := [.str (intLimitMsg w.maxStrDigits)] }, .error (.exc w.nex)) := by
      simp [repr0, ha, hr, M.bind_run, getW_run, raiseNew, newExc, raise, CW.withExc]
    simp only [afRepr, M.bind_run, getW_run, h, ↓reduceIte, modW_run, capture]
    rw [reprInfo_gen]
    simp [hs, hj, hrep, bindR, rethrow, CW.withExc]
  · have h1 := rlRepr_self n { w with reprOn := i :: w.reprOn } i (by simp)
    simp only [afRepr, M.bind_run, getW_run, h, ↓reduceIte, modW_run, capture]
    rw [reprInfo_gen]
    simp [hs, he, hr, h1, bindR, hc, hr0, ht, rethrow, getAF, FS.lower]
  · simp [afRepr, reprInfo, rethrow, capture, bind, pure, getW, modW, getAF, attrErr, typeName,
      raisedNew, CW.withExc, FS.lower, h, hs, hc]

end PyLean.AsyncioFut.H
