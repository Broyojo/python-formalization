import PyLean.AsyncioFut.TaskG4Spec1
import PyLean.AsyncioFut.TaskG5Diff

/-!
# `tasks.py` group 5: `shield` and `gather`, whole bodies

For every `Ops` (every loop, future and callback class, raising or re-entrant user code) and every
`Env5` (the C or Python module helpers): the exact sequence of calls of `shield`, of its three
closures, of `gather` and of its closure `_done_callback`, with how every outcome is used, every
cell read in the world of its use. Then, for the difftest's classes (`opsG5`), results and new
worlds in primitive terms for the cases that tell the bodies from plausible wrong ones.
-/

set_option linter.unusedSimpArgs false

namespace PyLean.AsyncioFut.H

@[simp] theorem getSCl_run (n : Nat) (w : CW) : getSCl n w = (w, .ok (w.scl n)) := rfl
@[simp] theorem getGCl_run (n : Nat) (w : CW) : getGCl n w = (w, .ok (w.gcl n)) := rfl
@[simp] theorem modGCl_run (n : Nat) (g : GCl → GCl) (w : CW) :
    modGCl n g w = ({ w with gcl := upd w.gcl n (g (w.gcl n)) }, .ok ()) := rfl
@[simp] theorem newGCl_run (c : GCl) (w : CW) :
    newGCl c w = ({ w with gcl := upd w.gcl w.ngcl c, ngcl := w.ngcl + 1 }, .ok w.ngcl) := rfl
@[simp] theorem newLst_run (xs : List V) (w : CW) :
    newLst xs w = ({ w with lists := upd w.lists w.nlists xs, nlists := w.nlists + 1 }, .ok (.lst w.nlists)) := rfl
@[simp] theorem allocGF_run (w : CW) :
    allocGF w = ({ w with af := upd w.af w.naf ({ name := "_GatheringFuture" } : AF),
                          gf := upd w.gf w.naf ({ isGF := true } : GF), naf := w.naf + 1 }, .ok w.naf) := rfl
@[simp] theorem newSCl_run (inner outer cur : V) (w : CW) :
    newSCl inner outer cur w =
      ({ w with scl := upd w.scl w.nscl { inner := inner, outer := outer, cur := cur, innerCb := .shInner w.nscl,
                                          clearCb := .shClear w.nscl },
                nscl := w.nscl + 1 }, .ok w.nscl) := rfl

macro "g5s" : tactic => `(tactic| simp only [run_bind, run_ite, bindR_ok, H.M.pure_run, H.M.bind_run,
  getSCl_run, getGCl_run, modGCl_run, newGCl_run, newLst_run, allocGF_run, newSCl_run, getW_run, upd_same,
  newExc_run, modW_run, lstAppend, bindR_assoc])

/-! ## `shield`'s closures -/

/-- **`_clear_awaited_by_callback(inner)`** (`tasks.py:987-988`), for every `Env5`, world, closure
`n` and argument: `futures.future_discard_from_awaited_by(inner, cur_task)` with the argument and
the cell `cur_task` as it is now; its exception propagates; `None` is returned. -/
def ShClearG5 : Prop :=
  ∀ (E : Env5) (w : CW) (n : Nat) (inner : V),
    shClearCb E n inner w = bindR (E.disc inner (w.scl n).cur w) fun _ w1 => (w1, .ok .none)

theorem shClearG5_proven : ShClearG5 := by
  intro E w n inner
  simp only [shClearCb, run_bind, getSCl_run, bindR_ok]
  rfl

/-- **`_inner_done_callback(inner)`** (`tasks.py:990-1001`), for every `Ops`, world, closure `n`
and argument `inner`: the truth of `outer.cancelled()` (the cell `outer`), true: `None` with nothing
else done; else the truth of `inner.cancelled()` (the argument, not the cell), true:
`outer.cancel()` (the cell read again); else `inner.exception()`, and for a result other than `None`
`outer.set_exception(exc)`, otherwise `outer.set_result(inner.result())` (the cell read before the
call `inner.result()`). Every exception propagates at once. -/
def ShInnerG5 : Prop :=
  ∀ (P : Ops) (w : CW) (n : Nat) (inner : V),
    shInnerCb P n inner w =
      bindR (P.meth (w.scl n).outer .cancelled [] w) fun x w1 =>
      bindR (P.truth x w1) fun b w2 =>
      if b then (w2, .ok .none) else
      bindR (P.meth inner .cancelled [] w2) fun y w3 =>
      bindR (P.truth y w3) fun c w4 =>
      if c then bindR (P.meth (w4.scl n).outer .cancel [] w4) fun _ w5 => (w5, .ok .none) else
      bindR (P.meth inner .exception [] w4) fun exc w5 =>
      if exc ≠ .none then
        bindR (P.meth (w5.scl n).outer .setException [exc] w5) fun _ w6 => (w6, .ok .none)
      else
        bindR (P.meth inner .result [] w5) fun r w6 =>
        bindR (P.meth (w5.scl n).outer .setResult [r] w6) fun _ w7 => (w7, .ok .none)

theorem shInnerG5_proven : ShInnerG5 := by
  intro P w n inner
  simp only [shInnerCb]
  g5s

/-- **`_outer_done_callback(outer)`** (`tasks.py:1003-1008`), for every `Ops`, `Env5`, world,
closure `n` and argument: the truth of `inner.done()` (the cell `inner`); false:
`inner.remove_done_callback(_inner_done_callback)` (both cells), then, when the cell `cur_task` is
not `None`, `inner.remove_done_callback(_clear_awaited_by_callback)` and
`futures.future_discard_from_awaited_by(inner, cur_task)`; `None` is returned. The argument is not
used. Every exception propagates at once. -/
def ShOuterG5 : Prop :=
  ∀ (P : Ops) (E : Env5) (w : CW) (n : Nat) (o : V),
    shOuterCb P E n o w =
      bindR (P.meth (w.scl n).inner .done [] w) fun d w1 =>
      bindR (P.truth d w1) fun b w2 =>
      if !b then
        bindR (P.meth (w2.scl n).inner .removeDoneCallback [(w2.scl n).innerCb] w2) fun _ w3 =>
        if (w3.scl n).cur ≠ .none then
          bindR (P.meth (w3.scl n).inner .removeDoneCallback [(w3.scl n).clearCb] w3) fun _ w4 =>
          bindR (E.disc (w4.scl n).inner (w4.scl n).cur w4) fun _ w5 => (w5, .ok .none)
        else (w3, .ok .none)
      else (w2, .ok .none)

theorem shOuterG5_proven : ShOuterG5 := by
  intro P E w n o
  simp only [shOuterCb]
  g5s

/-- **`shield(arg)`** (`tasks.py:942-1016`), whole body, for every `Ops`, `Env5`, world and
argument: `ensure_future(arg)` (the `ensure_future` of `TaskG2Model.lean`, no loop); the truth of
`inner.done()`, true: `inner` itself is returned, nothing else done; else `futures._get_loop(inner)`,
`loop.create_future()`; when `loop is not None`, `current_task(loop)`, and when that is not `None`
`futures.future_add_to_awaited_by(inner, cur_task)` (else `cur_task` is `None`); then the cells of
the three closures `V.shInner n`, `V.shClear n`, `V.shOuter n` (`n` the next cell record) holding
`inner`, `outer`, `cur_task` and the first two function objects; when `cur_task` is not `None`,
`inner.add_done_callback(_clear_awaited_by_callback)`; then
`inner.add_done_callback(_inner_done_callback)` and `outer.add_done_callback(_outer_done_callback)`,
each name read from its cell at its use, and the cell `outer` is returned. Every exception
propagates at once, leaving the rest undone. -/
def ShieldG5 : Prop :=
  ∀ (P : Ops) (E : Env5) (w : CW) (arg : V),
    shieldF P E arg w =
      bindR (ensureFuture P arg .none w) fun inner w1 =>
      bindR (P.meth inner .done [] w1) fun d w2 =>
      bindR (P.truth d w2) fun b w3 =>
      if b then (w3, .ok inner) else
      bindR (getLoopH P inner w3) fun loop w4 =>
      bindR (P.meth loop .createFuture [] w4) fun outer w5 =>
      bindR (if loop ≠ .none then
          bindR (E.curL loop w5) fun c w6 =>
          if c ≠ .none then bindR (E.add inner c w6) fun _ w7 => (w7, .ok c) else (w6, .ok .none)
        else (w5, .ok .none)) fun cur w8 =>
      let n := w8.nscl
      let c : SCl := { inner := inner, outer := outer, cur := cur, innerCb := .shInner n, clearCb := .shClear n }
      let w9 : CW := { w8 with scl := upd w8.scl n c, nscl := n + 1 }
      bindR (if cur ≠ .none then
          bindR (P.meth inner .addDoneCallback [.shClear n] w9) fun _ w10 => (w10, .ok ())
        else (w9, .ok ())) fun _ w10 =>
      bindR (P.meth (w10.scl n).inner .addDoneCallback [(w10.scl n).innerCb] w10) fun _ w11 =>
      bindR (P.meth (w11.scl n).outer .addDoneCallback [.shOuter n] w11) fun _ w12 =>
      (w12, .ok (w12.scl n).outer)

theorem shCur_run (E : Env5) (inner loop : V) (w : CW) :
    shCur E inner loop w =
      if loop ≠ .none then
        bindR (E.curL loop w) fun c w6 =>
        if c ≠ .none then bindR (E.add inner c w6) fun _ w7 => (w7, .ok c) else (w6, .ok .none)
      else (w, .ok .none) := by
  simp only [shCur]
  g5s

theorem shAddClear_run (P : Ops) (n : Nat) (w : CW) :
    shAddClear P n w =
      if (w.scl n).cur ≠ .none then
        bindR (P.meth (w.scl n).inner .addDoneCallback [(w.scl n).clearCb] w) fun _ w10 => (w10, .ok ())
      else (w, .ok ()) := by
  simp only [shAddClear]
  g5s

theorem shieldG5_proven : ShieldG5 := by
  intro P E w arg
  simp only [shieldF]
  g5s
  simp only [shCur_run, shAddClear_run, upd_same]

/-! ## `gather`'s closure `_done_callback` -/

/-- `_discard_awaited_by(children, cur_task)` (the cell `children`, the default argument
`cur_task`; `_discard_awaited_by` of `TaskG2Model.lean` over the helper `E.disc`), then
`outer.set_exception(exc)` (the cell `outer` read after it), then `None`. -/
def failR (P : Ops) (E : Env5) (n : Nat) (cur exc : V) (w : CW) : CW × Except V V :=
  bindR (discardAwaitedBy P E.disc (w.gcl n).children cur w) fun _ w1 =>
  bindR (P.meth (w1.gcl n).outer .setException [exc] w1) fun _ w2 => (w2, .ok .none)

/-- One step of the result loop (`tasks.py:873-888`) for `results` the list object `r` and the
child `child` (the loop variable `fut`, which the step returns): the truth of `child.cancelled()`;
true: `child._cancel_message`, and when it is not `None` the attribute read again, a new
`CancelledError` whose one argument is `''` or that message, appended to `results`; false:
`child.exception()`, and when it is `None` `child.result()`, appended to `results`. -/
def resR (P : Ops) (r : Nat) (child : V) (_f : V) : M V := fun w =>
  bindR (P.meth child .cancelled [] w) fun c w1 =>
  bindR (P.truth c w1) fun b w2 =>
  if b then
    bindR (P.getA child .cancelMessage w2) fun m w3 =>
    bindR (if m = .none then (w3, .ok (.str "")) else P.getA child .cancelMessage w3) fun msg w4 =>
    let w5 := w4.withExc { cls := .cancelled, args := [msg] }
    ({ w5 with lists := upd w5.lists r (w5.lists r ++ [.exc w4.nex]) }, .ok child)
  else
    bindR (P.meth child .exception [] w2) fun x w3 =>
    bindR (if x = .none then P.meth child .result [] w3 else (w3, .ok x)) fun res w4 =>
    ({ w4 with lists := upd w4.lists r (w4.lists r ++ [res]) }, .ok child)

/-- **`_done_callback(fut, cur_task=cur_task)`** (`tasks.py:838-897`) of `gather` call `n`, whole
body, for every `Ops`, `Env5`, world and argument: the cell `nfinished` is incremented; when the
default argument `cur_task` is not `None`, `futures.future_discard_from_awaited_by(fut, cur_task)`;
then `outer is None or outer.done()` (the cell `outer`, read for each operand), true:
`fut.exception()` when the truth of `fut.cancelled()` is false, then `None`; else, when the truth
of the cell `return_exceptions` is false: the truth of `fut.cancelled()`, true:
`fut._make_cancelled_error()` and `failR` with it, false: `fut.exception()` and `failR` with a
result other than `None`, either ending the call; then, when the cells `nfinished == nfuts`, a new
empty list object `results`, the loop over the cell `children` (`forEach`: the list iterator for a
`list`) with the steps `resR`, then the truth of `outer._cancel_requested`, true:
`fut._make_cancelled_error()` of the loop's last `fut` and `outer.set_exception(exc)`, false:
`outer.set_result(results)`. Every exception propagates at once, the cell `nfinished` staying
incremented; the result is `None`. -/
def GdCbG5 : Prop :=
  ∀ (P : Ops) (E : Env5) (w : CW) (n : Nat) (fut : V),
    gdCb P E n fut w =
      let w0 : CW := { w with gcl := upd w.gcl n { w.gcl n with nfinished := (w.gcl n).nfinished + 1 } }
      let cur := (w.gcl n).cur
      bindR (if cur ≠ .none then bindR (E.disc fut cur w0) fun _ w1 => (w1, .ok ()) else (w0, .ok ())) fun _ w1 =>
      bindR (if (w1.gcl n).outer = .none then (w1, .ok true) else
        bindR (P.meth (w1.gcl n).outer .done [] w1) fun d w2 => P.truth d w2) fun stop w2 =>
      if stop then
        bindR (P.meth fut .cancelled [] w2) fun c w3 =>
        bindR (P.truth c w3) fun bc w4 =>
        if !bc then bindR (P.meth fut .exception [] w4) fun _ w5 => (w5, .ok .none) else (w4, .ok .none)
      else
      bindR (bindR (P.truth (w2.gcl n).rexc w2) fun re w3 =>
        if !re then
          bindR (P.meth fut .cancelled [] w3) fun c w4 =>
          bindR (P.truth c w4) fun bc w5 =>
          if bc then
            bindR (P.meth fut .makeCancelledError [] w5) fun exc w6 =>
            bindR (failR P E n cur exc w6) fun _ w7 => (w7, .ok true)
          else
            bindR (P.meth fut .exception [] w5) fun exc w6 =>
            if exc ≠ .none then bindR (failR P E n cur exc w6) fun _ w7 => (w7, .ok true)
            else (w6, .ok false)
        else (w3, .ok false)) fun early w3 =>
      if early then (w3, .ok .none)
      else if (w3.gcl n).nfinished = (w3.gcl n).nfuts then
        let r := w3.nlists
        let w4 : CW := { w3 with lists := upd w3.lists r [], nlists := r + 1 }
        bindR (forEach P (w4.gcl n).children fut (resR P r) w4) fun f w5 =>
        bindR (P.getA (w5.gcl n).outer .cancelRequested w5) fun cr w6 =>
        bindR (P.truth cr w6) fun bcr w7 =>
        if bcr then
          bindR (P.meth f .makeCancelledError [] w7) fun exc w8 =>
          bindR (P.meth (w8.gcl n).outer .setException [exc] w8) fun _ w9 => (w9, .ok .none)
        else bindR (P.meth (w7.gcl n).outer .setResult [.lst r] w7) fun _ w8 => (w8, .ok .none)
      else (w3, .ok .none)

theorem gdMsg_run (P : Ops) (child : V) (w : CW) :
    gdMsg P child w = bindR (P.getA child .cancelMessage w) fun m w3 =>
      if m = .none then (w3, .ok (.str "")) else P.getA child .cancelMessage w3 := by
  simp only [gdMsg]
  g5s

theorem gdVal_run (P : Ops) (child : V) (w : CW) :
    gdVal P child w = bindR (P.meth child .exception [] w) fun x w3 =>
      if x = .none then P.meth child .result [] w3 else (w3, .ok x) := by
  simp only [gdVal]
  g5s

theorem gdRes_eq (P : Ops) (r : Nat) : gdRes P (.lst r) = resR P r := by
  funext child f w
  simp only [gdRes, resR]
  g5s
  simp only [gdMsg_run, gdVal_run]
  rcases P.meth child .cancelled [] w with ⟨w1, e | c⟩
  · rfl
  simp only [bindR]
  rcases P.truth c w1 with ⟨w2, e | b⟩
  · rfl
  cases b
  · simp only [bindR, Bool.false_eq_true, ↓reduceIte]
    rcases P.meth child .exception [] w2 with ⟨w3, e | x⟩
    · rfl
    by_cases hx : x = .none
    · simp only [bindR, hx, ↓reduceIte]
    · simp only [bindR, hx, ↓reduceIte]
  · simp only [bindR, ↓reduceIte]
    rcases P.getA child .cancelMessage w2 with ⟨w3, e | m⟩
    · rfl
    by_cases hm : m = .none
    · simp only [bindR, hm, ↓reduceIte]
    · simp only [bindR, hm, ↓reduceIte]

theorem gdFail_eq (P : Ops) (E : Env5) (n : Nat) (cur exc : V) (w : CW) :
    gdFail P E n cur exc w = failR P E n cur exc w := by
  simp only [gdFail, failR]
  g5s

theorem gdCbG5_proven : GdCbG5 := by
  intro P E w n fut
  simp only [gdCb, gdDisc, gdStop, gdRetrieve, gdEarly, gdAll]
  g5s
  simp only [gdFail_eq, gdRes_eq]

/-! ## `gather` -/

/-- One iteration of the argument loop (`tasks.py:905-929`) of `gather` call `n`, `cur_task` the
local `cur`, from the locals `s`: `arg in arg_to_fut` (`gContains`: hash, then identity and
`__eq__` over the entries); not found: `ensure_future(arg, loop=loop)`; when `loop` is `None`,
`loop = futures._get_loop(fut)`; when `fut is not arg`, `fut._log_destroy_pending = False`; the cell
`nfuts` incremented; `arg_to_fut[arg] = fut` (`gSet`: hash and lookup again); the truth of
`fut.done()`, true: `fut` appended to `done_futs`, false: `futures.future_add_to_awaited_by(fut,
cur_task)` when `cur_task` is not `None`, then `fut.add_done_callback(_done_callback)`; found:
`fut = arg_to_fut[arg]` (`gGet`: hash, lookup, `KeyError(arg)` when it now finds nothing); in both
cases `children.append(fut)` on the cell `children`. -/
def argR (P : Ops) (E : Env5) (n : Nat) (cur : V) (arg : V) (s : GSt) : M GSt := fun w =>
  bindR (gContains P n s.es arg w) fun has w1 =>
  if !has then
    bindR (ensureFuture P arg s.loop w1) fun fut w2 =>
    bindR (if s.loop = .none then getLoopH P fut w2 else (w2, .ok s.loop)) fun loop w3 =>
    bindR (if !pyIs w3 fut arg then P.setA fut .logDestroy (.bool false) w3 else (w3, .ok ())) fun _ w4 =>
    let w5 : CW := { w4 with gcl := upd w4.gcl n { w4.gcl n with nfuts := (w4.gcl n).nfuts + 1 } }
    bindR (gSet P n s.es arg fut w5) fun es w6 =>
    bindR (P.meth fut .done [] w6) fun d w7 =>
    bindR (P.truth d w7) fun b w8 =>
    bindR (if b then (w8, .ok (s.dones ++ [fut])) else
        bindR (if cur ≠ .none then bindR (E.add fut cur w8) fun _ w9 => (w9, .ok ()) else (w8, .ok ())) fun _ w9 =>
        bindR (P.meth fut .addDoneCallback [.gDone n] w9) fun _ w10 => (w10, .ok s.dones)) fun dones w9 =>
    bindR (lstAppend (w9.gcl n).children fut w9) fun _ w10 => (w10, .ok { loop := loop, es := es, dones := dones })
  else
    bindR (gGet P n s.es arg w1) fun fut w2 =>
    bindR (lstAppend (w2.gcl n).children fut w2) fun _ w3 => (w3, .ok s)

/-- `for fut in done_futs: _done_callback(fut)` (`tasks.py:937-938`). -/
def donesR (P : Ops) (E : Env5) (n : Nat) : List V → CW → CW × Except V Unit
  | [], w => (w, .ok ())
  | f :: fs, w => bindR (gdCb P E n f w) fun _ w1 => donesR P E n fs w1

/-- **`gather(*coros_or_futures, return_exceptions=False)`** (`tasks.py:796-939`), whole body, for
every `Ops`, `Env5`, world, arguments and `return_exceptions`.

No arguments: `events.get_event_loop()`, `loop.create_future()`, a new empty list object,
`outer.set_result(it)`, and `outer` is returned.

Otherwise: `cur_task = current_task(loop)` for the running loop when there is one (else `None`);
then the cells of the closure `_done_callback` (`V.gDone n`, `n` the next cell record): `nfinished
= 0`, `nfuts = 0`, `outer = None`, `children` a new empty list object, `return_exceptions`, and the
default argument `cur_task`; the argument loop, in argument order, from `loop` the running loop,
`arg_to_fut` empty and `done_futs` empty (`argR`); then a new `_GatheringFuture` object `i` and its
`__init__(children, loop=loop)` (`gfInit`, `children` read from its cell before the allocation);
the cell `outer` bound to it; `_done_callback(fut)` for each of `done_futs` in order (`gdCb`); and
the cell `outer` is returned. Every exception propagates at once, leaving the rest undone. -/
def GatherG5 : Prop :=
  (∀ (P : Ops) (E : Env5) (w : CW) (rexc : V),
    gatherF P E [] rexc w =
      bindR (P.getEventLoop w) fun loop w1 =>
      bindR (P.meth loop .createFuture [] w1) fun outer w2 =>
      let w3 : CW := { w2 with lists := upd w2.lists w2.nlists [], nlists := w2.nlists + 1 }
      bindR (P.meth outer .setResult [.lst w2.nlists] w3) fun _ w4 => (w4, .ok outer)) ∧
  (∀ (P : Ops) (E : Env5) (w : CW) (a : V) (as : List V) (rexc : V),
    gatherF P E (a :: as) rexc w =
      bindR (if w.running ≠ .none then E.curL w.running w else (w, .ok .none)) fun cur w1 =>
      let n := w1.ngcl
      let c := w1.nlists
      let w2 : CW := { w1 with lists := upd w1.lists c [], nlists := c + 1 }
      let g : GCl := { nfinished := 0, nfuts := 0, outer := .none, children := .lst c, rexc := rexc, cur := cur }
      let w3 : CW := { w2 with gcl := upd w2.gcl n g, ngcl := n + 1 }
      bindR (listFold (argR P E n cur) (a :: as) { loop := w.running, es := [], dones := [] } w3) fun s w4 =>
      let i := w4.naf
      let w5 : CW := { w4 with af := upd w4.af i ({ name := "_GatheringFuture" } : AF),
                               gf := upd w4.gf i ({ isGF := true } : GF), naf := i + 1 }
      bindR (gfInit P i (w4.gcl n).children s.loop w5) fun _ w6 =>
      let w7 : CW := { w6 with gcl := upd w6.gcl n { w6.gcl n with outer := .afut i } }
      bindR (donesR P E n s.dones w7) fun _ w8 => (w8, .ok (w8.gcl n).outer))

theorem gArg_eq (P : Ops) (E : Env5) (n : Nat) (cur : V) : gArg P E n cur = argR P E n cur := by
  funext arg s w
  simp only [gArg, argR, gLoop, gNoLog, gDoneOrWatch, gWatch, gAddAw]
  g5s

theorem gDones_eq (P : Ops) (E : Env5) (n : Nat) : ∀ (fs : List V) (w : CW),
    gDones P E n fs w = donesR P E n fs w
  | [], w => rfl
  | f :: fs, w => by
    simp only [gDones, donesR, run_bind]
    rcases gdCb P E n f w with ⟨w1, e | u⟩
    · rfl
    · exact gDones_eq P E n fs w1

theorem gatherG5_proven : GatherG5 := by
  refine ⟨fun P E w rexc => ?_, fun P E w a as rexc => ?_⟩
  · simp only [gatherF]
    g5s
  · simp only [gatherF, gCur, gArg_eq]
    g5s
    simp only [gDones_eq]

/-! ## Concrete runs, for the difftest's classes (`opsG5`) -/

@[simp] theorem opsG5_meth (k : Nat) : (opsG5 (k + 1)).meth = methG3 (opsG5 k) := rfl
@[simp] theorem opsG5_truth (k : Nat) : (opsG5 (k + 1)).truth = truthG4 := rfl
@[simp] theorem opsG5_getA (k : Nat) : (opsG5 (k + 1)).getA = getA5 := rfl

/-- `__schedule_callbacks` of a plain future (not a `Task`, not a `_GatheringFuture`) with no
callbacks, through `opsG5`. -/
theorem g5_sched_empty (k : Nat) (w : CW) (i r : Nat) (hg : (w.gf i).isGF = false)
    (hc : (w.af i).cbs = some r) (hr : w.cbl r = []) :
    methG3 (opsG5 k) (.afut i) .scheduleCallbacks [] w = (w, .ok .none) := by
  rw [methG3_plain _ _ _ _ _ hg (by simp)]
  simp only [methT, H.M.bind_run, getW_run]
  split <;> simp [meth0, afSchedule, hc, hr, H.M.pure_run, H.M.bind_run]

theorem g5_cancel_pending (k : Nat) (w : CW) (i r : Nat) (hg : (w.gf i).isGF = false)
    (ht : (w.tk i).isTask = false) (hs : (w.af i).st = .pending) (hc : (w.af i).cbs = some r)
    (hr : w.cbl r = []) :
    methG3 (opsG5 (k + 1)) (.afut i) .cancel [] w =
      (w.setAF i { w.af i with logTb := false, st := .cancelled, cancelMsg := .none }, .ok (.bool true)) := by
  rw [methG3_plain _ _ _ _ _ hg (by simp)]
  simp only [methT, H.M.bind_run, getW_run, ht, Bool.false_eq_true, ↓reduceIte]
  simp only [meth0, afCancel, H.M.bind_run, modAF_run, getAF_run, setAF_af_same, hs, ne_eq,
    not_true_eq_false, ↓reduceIte, setAF_setAF, opsG5_meth]
  rw [g5_sched_empty k _ i r (by simpa [CW.setAF] using hg) (by simpa [CW.setAF] using hc)
    (by simpa [CW.setAF] using hr)]
  rfl

theorem g5_setResult_pending (k : Nat) (w : CW) (i r : Nat) (v : V) (hg : (w.gf i).isGF = false)
    (ht : (w.tk i).isTask = false) (hs : (w.af i).st = .pending) (hc : (w.af i).cbs = some r)
    (hr : w.cbl r = []) :
    methG3 (opsG5 (k + 1)) (.afut i) .setResult [v] w =
      (w.setAF i { w.af i with result := v, st := .finished }, .ok .none) := by
  rw [methG3_plain _ _ _ _ _ hg (by simp)]
  simp only [methT, H.M.bind_run, getW_run, ht, Bool.false_eq_true, ↓reduceIte]
  simp only [meth0, afSetResult, H.M.bind_run, modAF_run, getAF_run, setAF_af_same, hs, ne_eq,
    not_true_eq_false, ↓reduceIte, setAF_setAF, opsG5_meth]
  rw [g5_sched_empty k _ i r (by simpa [CW.setAF] using hg) (by simpa [CW.setAF] using hc)
    (by simpa [CW.setAF] using hr)]
  rfl

theorem g5_setException_pending (k : Nat) (w : CW) (i r x : Nat) (hg : (w.gf i).isGF = false)
    (ht : (w.tk i).isTask = false) (hs : (w.af i).st = .pending) (hc : (w.af i).cbs = some r)
    (hr : w.cbl r = []) (hx : (w.ex x).cls ≠ .stopIteration) :
    methG3 (opsG5 (k + 1)) (.afut i) .setException [.exc x] w =
      (w.setAF i { w.af i with exc := .exc x, excTb := (w.ex x).tb, st := .finished, logTb := true }, .ok .none) := by
  rw [methG3_plain _ _ _ _ _ hg (by simp)]
  simp only [methT, H.M.bind_run, getW_run, ht, Bool.false_eq_true, ↓reduceIte]
  simp only [meth0, afSetException, H.M.bind_run, modAF_run, getAF_run, setAF_af_same, hs, ne_eq,
    not_true_eq_false, ↓reduceIte, setAF_setAF, opsG5_meth, getW_run, hx, H.M.pure_run]
  rw [g5_sched_empty k _ i r (by simpa [CW.setAF] using hg) (by simpa [CW.setAF] using hc)
    (by simpa [CW.setAF] using hr)]
  simp [CW.setAF, upd_upd, H.M.bind_run, modAF_run, H.M.pure_run]

theorem g5_result_fin (P : Ops) (w : CW) (i : Nat) (hg : (w.gf i).isGF = false)
    (hs : (w.af i).st = .finished) (he : (w.af i).exc = .none) :
    methG3 P (.afut i) .result [] w = (w.setAF i { w.af i with logTb := false }, .ok (w.af i).result) := by
  rw [methG3_plain _ _ _ _ _ hg (by simp)]
  by_cases ht : (w.tk i).isTask = true <;>
    simp [methT, ht, meth0, afResult, hs, he, H.M.bind_run, getW_run, getAF_run, modAF_run, H.M.pure_run,
      CW.setAF]

/-- **`shield` on the difftest's classes**, for every `Env5`: a `Future` (whose
`_asyncio_future_blocking` is a bool, never `None`: a type invariant) that is already done is
returned itself, and nothing else happens (no new future, no callback). -/
def ShieldC : Prop :=
  ∀ (m : Nat) (E : Env5) (w : CW) (i : Nat), (w.af i).st ≠ .pending → (w.af i).blocking ≠ .none →
    shieldF (opsG5 (m + 2)) E (.afut i) w = (w, .ok (.afut i))

theorem shieldC_proven : ShieldC := by
  intro m E w i hs hb
  rw [shieldG5_proven]
  simp [ensureFuture, isfuture, clsHasBlocking, getA5, getA0, getAF_run, hb, hs, run_bind, bindR,
    H.M.bind_run, H.M.pure_run, getW_run, opsG5_getA, opsG5_meth, g4_done, opsG5_truth, truthG4_bool]

/-- **`_inner_done_callback` on the difftest's classes**, for every world and closure `n` whose cell
`outer` is a plain `Future` `o` (not a `Task` or a `_GatheringFuture`, so its methods are
`Future`'s):

1. `outer` already cancelled: nothing happens, whatever `inner` is (its exception is not
   retrieved: an exception set on `inner` stays unretrieved);
2. `outer` pending with no callbacks, `inner` a cancelled plain future: `outer` is cancelled
   (`_log_traceback` cleared, no message), and nothing else changes;
3. `outer` pending with no callbacks, `inner` a plain future finished with result `v`: `inner`'s
   `_log_traceback` is cleared (by `exception()` and `result()`) and `outer` is finished with
   result `v`;
4. the same with `inner` holding exception `x` (not a `StopIteration`): `inner`'s
   `_log_traceback` cleared, `outer` finished with exception `x`, its traceback and
   `_log_traceback` set. -/
def ShInnerC : Prop :=
  (∀ (m : Nat) (w : CW) (n o : Nat) (inner : V), (w.scl n).outer = .afut o →
    (w.af o).st = .cancelled → (w.gf o).isGF = false →
    shInnerCb (opsG5 (m + 2)) n inner w = (w, .ok .none)) ∧
  (∀ (m : Nat) (w : CW) (n o j r : Nat), (w.scl n).outer = .afut o →
    (w.af o).st = .pending → (w.gf o).isGF = false → (w.tk o).isTask = false →
    (w.af o).cbs = some r → w.cbl r = [] → (w.af j).st = .cancelled → (w.gf j).isGF = false →
    shInnerCb (opsG5 (m + 2)) n (.afut j) w =
      (w.setAF o { w.af o with logTb := false, st := .cancelled, cancelMsg := .none }, .ok .none)) ∧
  (∀ (m : Nat) (w : CW) (n o j r : Nat) (v : V), (w.scl n).outer = .afut o → j ≠ o →
    (w.af o).st = .pending → (w.gf o).isGF = false → (w.tk o).isTask = false →
    (w.af o).cbs = some r → w.cbl r = [] →
    (w.af j).st = .finished → (w.af j).exc = .none → (w.af j).result = v → (w.gf j).isGF = false →
    shInnerCb (opsG5 (m + 2)) n (.afut j) w =
      ((w.setAF j { w.af j with logTb := false }).setAF o { w.af o with result := v, st := .finished },
        .ok .none)) ∧
  (∀ (m : Nat) (w : CW) (n o j r x : Nat), (w.scl n).outer = .afut o → j ≠ o →
    (w.af o).st = .pending → (w.gf o).isGF = false → (w.tk o).isTask = false →
    (w.af o).cbs = some r → w.cbl r = [] →
    (w.af j).st = .finished → (w.af j).exc = .exc x → (w.ex x).cls ≠ .stopIteration → (w.gf j).isGF = false →
    shInnerCb (opsG5 (m + 2)) n (.afut j) w =
      ((w.setAF j { w.af j with logTb := false }).setAF o
        { w.af o with exc := .exc x, excTb := (w.ex x).tb, st := .finished, logTb := true }, .ok .none))

theorem shInnerC_proven : ShInnerC := by
  refine ⟨fun m w n o inner ho hs hg => ?_, fun m w n o j r ho hs hg ht hc hr hj hgj => ?_,
    fun m w n o j r v ho hjo hs hg ht hc hr hj he hv hgj => ?_,
    fun m w n o j r x ho hjo hs hg ht hc hr hj he hx hgj => ?_⟩
  · rw [shInnerG5_proven]
    simp [ho, g4_cancelled _ _ _ hg, hs, bindR, opsG5_meth, opsG5_truth, truthG4_bool]
  · rw [shInnerG5_proven]
    simp [ho, g4_cancelled _ _ _ hg, g4_cancelled _ _ _ hgj, hs, hj, bindR, opsG5_meth, opsG5_truth,
      truthG4_bool]
    rw [g5_cancel_pending m w o r hg ht hs hc hr]
  · have hoj : o ≠ j := Ne.symm hjo
    rw [shInnerG5_proven]
    simp [ho, g4_cancelled _ _ _ hg, g4_cancelled _ _ _ hgj, hs, hj, bindR, opsG5_meth, opsG5_truth,
      truthG4_bool, g4_exception_fin _ _ _ hgj hj, he]
    rw [g5_result_fin _ _ _ (by simpa [CW.setAF] using hgj) (by simpa [CW.setAF] using hj)
      (by simpa [CW.setAF] using he)]
    simp only [bindR, CW.setAF, upd_upd, upd_same, ho]
    rw [g5_setResult_pending m _ o r _ (by simpa [CW.setAF] using hg) (by simpa [CW.setAF] using ht)
      (by simp [CW.setAF, upd, hoj, hs]) (by simp [CW.setAF, upd, hoj, hc]) (by simpa [CW.setAF] using hr)]
    simp [CW.setAF, upd, hoj, hv]
  · have hoj : o ≠ j := Ne.symm hjo
    rw [shInnerG5_proven]
    simp [ho, g4_cancelled _ _ _ hg, g4_cancelled _ _ _ hgj, hs, hj, bindR, opsG5_meth, opsG5_truth,
      truthG4_bool, g4_exception_fin _ _ _ hgj hj, he]
    simp only [show ∀ y : AF, (w.setAF j y).scl = w.scl from fun _ => rfl, ho]
    rw [g5_setException_pending m _ o r x (by simpa [CW.setAF] using hg) (by simpa [CW.setAF] using ht)
      (by simp [CW.setAF, upd, hoj, hs]) (by simp [CW.setAF, upd, hoj, hc]) (by simpa [CW.setAF] using hr)
      (by simpa [CW.setAF] using hx)]
    simp [CW.setAF, upd, hoj]

/-- **`_outer_done_callback` on the difftest's classes**, for every `Env5`, world, argument and
closure `n` whose cell `inner` is a `Future` `j` and whose cell `cur_task` is `None`:

1. `inner` pending: every `(fn, ctx)` entry with `fn` the closure's `_inner_done_callback` is
   removed from `inner`'s callback list, nothing else changes (in particular `inner` keeps
   running: it is not cancelled);
2. `inner` done: nothing happens. -/
def ShOuterC : Prop :=
  (∀ (m : Nat) (E : Env5) (w : CW) (n j r : Nat) (o : V), (w.scl n).inner = .afut j →
    (w.scl n).innerCb = .shInner n → (w.scl n).cur = .none → (w.af j).st = .pending → (w.af j).cbs = some r →
    shOuterCb (opsG5 (m + 2)) E n o w =
      ({ w with cbl := upd w.cbl r ((w.cbl r).filter fun p => p.1 ≠ .shInner n) }, .ok .none)) ∧
  (∀ (m : Nat) (E : Env5) (w : CW) (n j : Nat) (o : V), (w.scl n).inner = .afut j →
    (w.af j).st ≠ .pending → shOuterCb (opsG5 (m + 2)) E n o w = (w, .ok .none))

theorem shOuterC_proven : ShOuterC := by
  refine ⟨fun m E w n j r o hi hcb hcur hs hc => ?_, fun m E w n j o hi hs => ?_⟩
  · rw [shOuterG5_proven]
    by_cases hz : (w.cbl r).length - (List.filter (fun p => !decide (p.1 = V.shInner n)) (w.cbl r)).length = 0
    · have hl : (List.filter (fun p => !decide (p.1 = V.shInner n)) (w.cbl r)).length = (w.cbl r).length := by
        have := List.length_filter_le (fun p => !decide (p.1 = V.shInner n)) (w.cbl r)
        omega
      have hf : List.filter (fun p => !decide (p.1 = V.shInner n)) (w.cbl r) = w.cbl r :=
        List.filter_eq_self.mpr ((List.length_filter_eq_length_iff).mp hl)
      simp [hi, hcb, hcur, g4_done, hs, bindR, opsG5_meth, opsG5_truth, truthG4_bool, methG3,
        afRemoveDoneCallback, getAF_run, getCbl, hc, H.M.bind_run, H.M.pure_run, getW_run, hz, hf, upd_self]
    · simp [hi, hcb, hcur, g4_done, hs, bindR, opsG5_meth, opsG5_truth, truthG4_bool, methG3,
        afRemoveDoneCallback, getAF_run, getCbl, hc, H.M.bind_run, H.M.pure_run, getW_run, hz, modCbl]
  · rw [shOuterG5_proven]
    simp [hi, g4_done, hs, bindR, opsG5_meth, opsG5_truth, truthG4_bool]

/-- `__schedule_callbacks` of a future that is not a `Task` (any class of the difftest's futures,
`_GatheringFuture` included) with no callbacks, through `opsG5`. -/
theorem g5_sched_empty' (k : Nat) (w : CW) (i r : Nat) (ht : (w.tk i).isTask = false)
    (hc : (w.af i).cbs = some r) (hr : w.cbl r = []) :
    methG3 (opsG5 k) (.afut i) .scheduleCallbacks [] w = (w, .ok .none) := by
  have h1 : methG3 (opsG5 k) (.afut i) .scheduleCallbacks [] w =
      methT (opsG5 k) (.afut i) .scheduleCallbacks [] w := rfl
  rw [h1]
  simp [methT, ht, meth0, afSchedule, hc, hr, H.M.pure_run, H.M.bind_run, getW_run, getAF_run, getCbl]

theorem g5_gf_setResult_pending (k : Nat) (w : CW) (i r : Nat) (v : V)
    (ht : (w.tk i).isTask = false) (hs : (w.af i).st = .pending) (hc : (w.af i).cbs = some r)
    (hr : w.cbl r = []) :
    methG3 (opsG5 (k + 1)) (.afut i) .setResult [v] w =
      (w.setAF i { w.af i with result := v, st := .finished }, .ok .none) := by
  have h1 : methG3 (opsG5 (k + 1)) (.afut i) .setResult [v] w =
      methT (opsG5 (k + 1)) (.afut i) .setResult [v] w := rfl
  rw [h1]
  simp only [methT, H.M.bind_run, getW_run, ht, Bool.false_eq_true, ↓reduceIte]
  simp only [meth0, afSetResult, H.M.bind_run, modAF_run, getAF_run, setAF_af_same, hs, ne_eq,
    not_true_eq_false, ↓reduceIte, setAF_setAF, opsG5_meth]
  rw [g5_sched_empty' k _ i r (by simpa [CW.setAF] using ht) (by simpa [CW.setAF] using hc)
    (by simpa [CW.setAF] using hr)]
  rfl

@[simp] theorem g5_setAF_gcl (w : CW) (i : Nat) (y : AF) : (w.setAF i y).gcl = w.gcl := rfl
@[simp] theorem g5_setAF_lists (w : CW) (i : Nat) (y : AF) : (w.setAF i y).lists = w.lists := rfl
@[simp] theorem g5_setAF_cbl (w : CW) (i : Nat) (y : AF) : (w.setAF i y).cbl = w.cbl := rfl
@[simp] theorem g5_setAF_gf (w : CW) (i : Nat) (y : AF) : (w.setAF i y).gf = w.gf := rfl
@[simp] theorem g5_setAF_tk (w : CW) (i : Nat) (y : AF) : (w.setAF i y).tk = w.tk := rfl

theorem discPy_none (P : Ops) (x : V) (w : CW) :
    discBody (discardFromAwaitedBy P) .none x () w = (w, .ok ()) := by
  simp [discBody, discardFromAwaitedBy, isPyFut, H.M.bind_run, H.M.pure_run]

/-- **`_done_callback` on the difftest's classes**, for every world and closure `n` with
`cur_task` `None`:

1. (counting) `return_exceptions` true, the cell `outer` a pending future, `nfinished + 1 ≠ nfuts`:
   only the cell `nfinished` changes, whatever `fut` is and whatever the module helpers are;
2. (`outer` already done) `fut` a cancelled plain future: only the cell `nfinished` changes
   (`fut.exception()` is not called, which would raise);
3. (first exception) `return_exceptions` false, `children` a list of at most `listFuel` elements (the
   model's loop bound), `fut` a plain future holding exception `x` (not a `StopIteration`), `outer` a
   pending plain future with no callbacks, the pure-Python helpers: `nfinished` incremented, `fut`'s
   `_log_traceback` cleared, `outer` finished with exception `x` (whatever `nfinished` and `nfuts`
   are: the outer does not wait for the other children);
   -/
def GdCbC : Prop :=
  (∀ (m : Nat) (E : Env5) (w : CW) (n o : Nat) (k t : Int) (ch fut : V),
    w.gcl n = { nfinished := k, nfuts := t, outer := .afut o, children := ch, rexc := .bool true, cur := .none } →
    k + 1 ≠ t → (w.af o).st = .pending →
    gdCb (opsG5 (m + 2)) E n fut w = ({ w with gcl := upd w.gcl n { w.gcl n with nfinished := k + 1 } }, .ok .none)) ∧
  (∀ (m : Nat) (E : Env5) (w : CW) (n o j : Nat), (w.gcl n).outer = .afut o → (w.gcl n).cur = .none →
    (w.af o).st ≠ .pending → (w.af j).st = .cancelled → (w.gf j).isGF = false →
    gdCb (opsG5 (m + 2)) E n (.afut j) w =
      ({ w with gcl := upd w.gcl n { w.gcl n with nfinished := (w.gcl n).nfinished + 1 } }, .ok .none)) ∧
  (∀ (m : Nat) (w : CW) (n o j c r x : Nat) (k t : Int),
    w.gcl n = { nfinished := k, nfuts := t, outer := .afut o, children := .lst c, rexc := .bool false, cur := .none } →
    (w.lists c).length ≤ listFuel → j ≠ o →
    (w.af o).st = .pending → (w.gf o).isGF = false → (w.tk o).isTask = false → (w.af o).cbs = some r → w.cbl r = [] →
    (w.af j).st = .finished → (w.af j).exc = .exc x → (w.ex x).cls ≠ .stopIteration → (w.gf j).isGF = false →
    gdCb (opsG5 (m + 2)) (envPy5 (opsG5 (m + 2))) n (.afut j) w =
      ((({ w with gcl := upd w.gcl n { w.gcl n with nfinished := k + 1 } } : CW).setAF j
          { w.af j with logTb := false }).setAF o
        { w.af o with exc := .exc x, excTb := (w.ex x).tb, st := .finished, logTb := true }, .ok .none))

theorem gdCbC_proven : GdCbC := by
  refine ⟨fun m E w n o k t ch fut hw hk hs => ?_, fun m E w n o j ho hc hs hj hg => ?_,
    fun m w n o j c r x k t hw hl hjo hs hg ht hc hr hj he hx hgj => ?_⟩
  · rw [gdCbG5_proven]
    simp [hw, g4_done, hs, bindR, opsG5_meth, opsG5_truth, truthG4_bool, upd_same, hk]
  · have hC : ∀ (P : Ops) (w' : CW), w'.gf j = w.gf j → w'.af j = w.af j →
        methG3 P (.afut j) .cancelled [] w' = (w', .ok (.bool true)) := fun P w' h1 h2 => by
      rw [g4_cancelled P w' j (h1 ▸ hg), h2, hj]; simp
    rw [gdCbG5_proven]
    simp [ho, hc, g4_done, hs, hC, bindR, opsG5_meth, opsG5_truth, truthG4_bool, upd_same]
  · have hoj : o ≠ j := Ne.symm hjo
    have hC : ∀ (P : Ops) (w' : CW), w'.gf j = w.gf j → w'.af j = w.af j →
        methG3 P (.afut j) .cancelled [] w' = (w', .ok (.bool false)) := fun P w' h1 h2 => by
      rw [g4_cancelled P w' j (h1 ▸ hgj), h2, hj]; simp
    have hE : ∀ (P : Ops) (w' : CW), w'.gf j = w.gf j → w'.af j = w.af j →
        methG3 P (.afut j) .exception [] w' = (w'.setAF j { w.af j with logTb := false }, .ok (.exc x)) :=
      fun P w' h1 h2 => by rw [g4_exception_fin P w' j (h1 ▸ hgj) (h2 ▸ hj), h2, he]
    rw [gdCbG5_proven]
    simp [hw, g4_done, hs, hC, hE, bindR, opsG5_meth, opsG5_truth, truthG4_bool, upd_same, failR,
      discardAwaitedBy, forEach, envPy5, envPy]
    rw [listLoop_noop c _ (discPy_none _) listFuel 0 _ (by simpa using hl)]
    simp only [bindR, g5_setAF_gcl, upd_same]
    rw [g5_setException_pending m _ o r x (by simpa using hg) (by simpa using ht)
      (by simp [CW.setAF, upd, hoj, hs]) (by simp [CW.setAF, upd, hoj, hc]) (by simpa using hr)
      (by simpa using hx)]
    simp [CW.setAF, upd, hoj]

/-! ## Rows -/

/-- The `shield` row: the whole body and its three closures for every `Ops`/`Env5`, and the
concrete clauses on the difftest's classes. -/
def ShieldRowG5 : Prop :=
  ShieldG5 ∧ ShClearG5 ∧ ShInnerG5 ∧ ShOuterG5 ∧ ShieldC ∧ ShInnerC ∧ ShOuterC

theorem shieldRowG5_proven : ShieldRowG5 :=
  ⟨shieldG5_proven, shClearG5_proven, shInnerG5_proven, shOuterG5_proven, shieldC_proven,
    shInnerC_proven, shOuterC_proven⟩

/-- The `gather` row: the whole body and `_done_callback` for every `Ops`/`Env5`, and the
concrete `_done_callback` clauses on the difftest's classes. -/
def GatherRowG5 : Prop := GatherG5 ∧ GdCbG5 ∧ GdCbC

theorem gatherRowG5_proven : GatherRowG5 := ⟨gatherG5_proven, gdCbG5_proven, gdCbC_proven⟩

end PyLean.AsyncioFut.H
