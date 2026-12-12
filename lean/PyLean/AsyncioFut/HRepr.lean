import PyLean.AsyncioFut.HMod3

/-!
# `Future.__repr__` (`futures.py:95-96` → `base_futures._future_repr`, `base_futures.py:24-67`)
-/

namespace PyLean.AsyncioFut.H

/-- **`Future.__repr__`** (`futures.py:95-96`), which is `base_futures._future_repr`
(`base_futures.py:64-67`) under `reprlib.recursive_repr()` (`Lib/reprlib.py:15-24`).

*Any `Ops`.* A `repr` of a future already being repr'd in this thread is `'...'` and changes
nothing. Otherwise the future is marked, `_future_repr_info` runs, the mark is removed whatever
the outcome (the `finally`), an exception propagates, and the result is
`'<' + type(self).__name__ + ' ' + ' '.join(info) + '>'` with the class name read after `info`.

*CPython's classes (`ops0`), for a future not being repr'd, with `_callbacks` present and no
source traceback, the world unchanged in every case:*
* pending or cancelled, no callbacks: `<Future pending>` / `<Future cancelled>`;
* finished with result an `int` `k` and no exception: `<Future finished result=R>` with `R`
  `reprlib`'s cut of `str(k)` to 40 characters, for `k` of at most 4300 digits (the default `sys.get_int_max_str_digits()`; above it `repr_int` (`Lib/reprlib.py:183-198`) gives a different text, and that limit is not modelled);
* finished with an exception object `e`: `<Future finished exception=repr(e)>` (no cut);
* finished with itself as its result: `<Future finished result=...>` (the recursion guard);
* one callback `CB(k)` while pending: `<Future pending cb=[CB(k)()]>`;
* `_callbacks` missing (`__init__` never ran): `AttributeError`, and the mark is removed. -/
def ReprSpec : Prop :=
  (∀ (P : Ops) (w : CW) (i : Nat), i ∈ w.reprOn → afRepr P i w = (w, .ok "...")) ∧
  (∀ (P : Ops) (w : CW) (i : Nat), i ∉ w.reprOn →
    afRepr P i w =
      match reprInfo P i { w with reprOn := i :: w.reprOn } with
      | (w2, .ok info) => ({ w2 with reprOn := w2.reprOn.erase i },
          .ok s!"<{(w2.af i).name} {" ".intercalate info}>")
      | (w2, .error e) => ({ w2 with reprOn := w2.reprOn.erase i }, .error e)) ∧
  (∀ (n : Nat) (w : CW) (i : Nat), i ∉ w.reprOn → (w.af i).cbs = some [] → (w.af i).srcTb = [] →
    ((w.af i).st = .pending → afRepr (ops0 (n + 2)) i w =
      (w, .ok s!"<{(w.af i).name} {" ".intercalate ["pending"]}>")) ∧
    ((w.af i).st = .cancelled →
      afRepr (ops0 (n + 2)) i w = (w, .ok s!"<{(w.af i).name} {" ".intercalate ["cancelled"]}>")) ∧
    (∀ k : Int, (toString k.natAbs).length ≤ 4300 → (w.af i).st = .finished → (w.af i).exc = .none → (w.af i).result = .int k →
      afRepr (ops0 (n + 2)) i w =
        (w, .ok s!"<{(w.af i).name} {" ".intercalate ["finished", "result=" ++ trunc 40 (toString k)]}>")) ∧
    (∀ j : Nat, (w.af i).st = .finished → (w.af i).exc = .exc j →
      afRepr (ops0 (n + 2)) i w =
        (w, .ok s!"<{(w.af i).name} {" ".intercalate ["finished", "exception=" ++ brepr w (.exc j)]}>")) ∧
    ((w.af i).st = .finished → (w.af i).exc = .none → (w.af i).result = .afut i →
      afRepr (ops0 (n + 2)) i w =
        (w, .ok s!"<{(w.af i).name} {" ".intercalate ["finished", "result=..."]}>"))) ∧
  (∀ (n : Nat) (w : CW) (i k : Nat) (ctx : V), i ∉ w.reprOn → (w.af i).st = .pending →
    (w.af i).cbs = some [(.ucb k, ctx)] → (w.af i).srcTb = [] →
    afRepr (ops0 (n + 2)) i w =
      (w, .ok s!"<{(w.af i).name} {" ".intercalate ["pending", s!"cb=[{s!"CB({k})()"}]"]}>")) ∧
  (∀ (n : Nat) (w : CW) (i : Nat), i ∉ w.reprOn → (w.af i).st = .pending → (w.af i).cbs = none →
    afRepr (ops0 (n + 2)) i w =
      ((w.withExc { cls := .attribute, args := [.str (attrMsg (w.af i).name "_callbacks")] }),
       .error (.exc w.nex)))

theorem toString_str (s : String) : toString s = s := rfl

theorem trunc30_dots : trunc 30 "..." = "..." := by decide

theorem erase_cons_self (i : Nat) (l : List Nat) : (i :: l).erase i = l := by simp

theorem reprSpec_proven : ReprSpec := by
  refine ⟨fun P w i h => ?_, fun P w i h => ?_, fun n w i h hc ht => ⟨fun hs => ?_, fun hs => ?_,
    fun k _ hs he hr => ?_, fun j hs he => ?_, fun hs he hr => ?_⟩, fun n w i k ctx h hs hc ht => ?_,
    fun n w i h hs hc => ?_⟩
  · simp [afRepr, h, bind, pure]
  · simp only [afRepr, M.bind_run, getW_run, h, ↓reduceIte, modW_run, capture]
    rcases hr : reprInfo P i { w with reprOn := i :: w.reprOn } with ⟨w2, e | info⟩ <;>
      simp [hr, pure, raise, rethrow]
  all_goals simp [afRepr, reprInfo, formatCallbacks, rethrow, capture, bind, pure, getW, modW,
    getAF, rrepr0, repr0, fmtCb0, attrErr, typeName, raisedNew, CW.withExc, FS.lower, toString_str, brepr, trunc30_dots, *]

end PyLean.AsyncioFut.H
