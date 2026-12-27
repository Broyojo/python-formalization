import PyLean.CoreLibs.FutMod.Execs

/-! Lib/concurrent/futures/_base.py: `as_completed`, `wait` and `Executor`: what each function returns, raises, changes and calls, for every outside -/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PyLean.CoreLibs.FutMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.TextLibs.Lg (orV onAll)
open PyLean.TextLibs.Op (over Over)
open PyLean.CoreLibs.EmailMod
open PyLean.CoreLibs.Cli (raise tryX finallyX Tries tries_congr cs)

section
variable {U O : Type} (W : World U O)

/-- `as_completed`: A generator; this is what its body does from the first `next` on. `end_time` is `timeout + time.monotonic()` if there is a timeout. `fs` becomes `set(fs)`, so each future is there once, and its length is kept. With `_AcquireFutures(fs)`: the set of those whose `_state` is CANCELLED_AND_NOTIFIED or FINISHED, `pending` as the rest, and `_create_and_install_waiters(fs, _AS_COMPLETED)`. First the finished ones are yielded, by `_yield_finished_futures(list, waiter, ref_collect=(fs,))`. Then while `pending` is true: with a timeout, the time that is left is computed, and if it is below 0 that is TimeoutError(`P (of T) futures unfinished`); `waiter.event.wait` with that time, or None; with `waiter.lock` held `finished_futures` is taken out, a new list put there and the event cleared; the list is reversed, and yielded by `_yield_finished_futures(list, waiter, ref_collect=(fs, pending))`. In each case, also after an exception or when the generator is closed, `waiter` is removed at the end from `_waiters` of each future that is still in `fs`, with its `_condition` held. -/
def AsCompletedIs (n : Nat) (a : O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let fs := a.1
  let timeout := a.2.getD W.none
  let k := fun (end_time : O) (s : U) => (
    after fs2 := W.call "set(_)" [fs];
    after len := W.num "len(_)" [fs2];
    after AcquireFutures := W.call "_AcquireFutures(_)" [fs2];
    let k := fun (st : O × O × O × O) (s : U) => (
      after finished2 := W.call "list(_)" [st.2.1];
      let k0 := k
      let h0 := h
      let k := fun (v0 : O) (s : U) => (
        Over W h n fs2 () (fun (u : Unit) f2 s k =>
          after condition := W.attr "_condition" f2;
          WithE W h condition s k fun _ s k h =>
          after waiters := W.attr "_waiters" f2;
          then! W.call "_.remove(_)" [waiters, st.2.2.2];
          gives ()) s fun u2 s =>
        k0 v0 s : Prop)
      let h := fun (e0 : O) (s : U) => (
        Over W h n fs2 () (fun (u : Unit) f2 s k =>
          after condition := W.attr "_condition" f2;
          WithE W h condition s k fun _ s k h =>
          after waiters := W.attr "_waiters" f2;
          then! W.call "_.remove(_)" [waiters, st.2.2.2];
          gives ()) s fun u2 s =>
        h0 e0 s : Prop)
      after yield_finished_futures := W.call "_yield_finished_futures(_, _, ref_collect=_)" [finished2, st.2.2.2, (W.tup [fs2])];
      then! W.call "yield from _" [yield_finished_futures];
      While W h (fun (finished3 : O) s k =>
        after b4 := W.truth st.2.2.1;
        if b4 = true then
          let k := fun (wait_timeout : O) (s : U) => (
            after event := W.attr "event" st.2.2.2;
            then! W.call "_.wait(_)" [event, wait_timeout];
            after lock := W.attr "lock" st.2.2.2;
            let k := fun (finished4 : O) (s : U) => (
              then! W.call "_.reverse()" [finished4];
              after yield_finished_futures2 := W.call "_yield_finished_futures(_, _, ref_collect=_)" [finished4, st.2.2.2, (W.tup [fs2, st.2.2.1])];
              then! W.call "yield from _" [yield_finished_futures2];
              gives (.inl finished4) : Prop)
            WithE W h lock s k fun _ s k h =>
            after finished5 := W.attr "finished_futures" st.2.2.2;
            after x' := W.call "[]" [];
            put "finished_futures" st.2.2.2 x';
            after event2 := W.attr "event" st.2.2.2;
            then! W.call "_.clear()" [event2];
            gives finished5 : Prop)
          if W.isNone timeout = true then
            gives W.none
          else
            after monotonic2 := W.call "time.monotonic()" [];
            after wait_timeout2 := W.call "_ - _" [end_time, monotonic2];
            after b5 := W.test "_ < _" [wait_timeout2, (W.int 0)];
            if b5 = true then
              after len2 := W.num "len(_)" [st.2.2.1];
              after txt := W.text (W.int len2);
              after txt2 := W.text (W.int len);
              h (W.exc "TimeoutError" [(W.str (txt ++ cs " (of " ++ txt2 ++ cs ") futures unfinished"))]) s
            else
              gives wait_timeout2
        else
          gives (.inr finished3)) n finished2 s fun finished6 s =>
      gives W.none : Prop)
    WithE W h AcquireFutures s k fun _ s k h =>
    Over W h n fs2 [] (fun (l' : List O) f s k =>
      after state := W.attr "_state" f;
      let k := fun (b : Bool) (s : U) => (
        if b = true then
          gives (l' ++ [f])
        else
          gives l' : Prop)
      after b2 := W.test "_ == _" [state, (W.s "CANCELLED_AND_NOTIFIED")];
      if b2 = true then
        gives true
      else
        after b3 := W.test "_ == _" [state, (W.s "FINISHED")];
        gives b3) s fun items s =>
    after finished := W.call "set(_)" [(W.lst items)];
    after pending := W.call "_ - _" [fs2, finished];
    after waiter := W.call "_create_and_install_waiters(_, _)" [fs2, (W.s "_AS_COMPLETED")];
    gives (W.none, finished, pending, waiter) : Prop)
  if W.isNone timeout = false then
    after monotonic := W.call "time.monotonic()" [];
    after end_time2 := W.call "_ + _" [timeout, monotonic];
    gives end_time2
  else
    gives W.none
theorem asCompleted_only (n : Nat) : Only (fun a s R => AsCompletedIs W n a s (Ret R) (Err R)) (asCompleted W n) := by same_p asCompleted AsCompletedIs []
/-- `wait`: `fs` becomes `set(fs)`. With `_AcquireFutures(fs)`: `done` is the set of those whose `_state` is CANCELLED_AND_NOTIFIED or FINISHED and `not_done` is `fs - done`. They are given at once, as `DoneAndNotDoneFutures(done, not_done)`, if `return_when` is FIRST_COMPLETED and `done` is true, or if it is FIRST_EXCEPTION and one of `done` is not cancelled and has an exception, or if `len(done) == len(fs)`. Else `_create_and_install_waiters(fs, return_when)`; a wrong `return_when` is only seen there. After the locks are free `waiter.event.wait(timeout)`, then the waiter is removed from `_waiters` of each future with its `_condition` held; `done.update(waiter.finished_futures)`, and `DoneAndNotDoneFutures(done, fs - done)` is given, whether the time was over or not. -/
def WaitForIs (n : Nat) (a : O × Option O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let fs := a.1
  let timeout := a.2.1.getD W.none
  let return_when := a.2.2.getD (W.s "ALL_COMPLETED")
  after fs2 := W.call "set(_)" [fs];
  after AcquireFutures := W.call "_AcquireFutures(_)" [fs2];
  let k := fun (left : Bool × O × O × O × O) (s : U) => (
    if left.1 = true then
      gives left.2.1
    else
      after event := W.attr "event" left.2.2.2.2;
      then! W.call "_.wait(_)" [event, timeout];
      Over W h n fs2 () (fun (u : Unit) f3 s k =>
        after condition := W.attr "_condition" f3;
        WithE W h condition s k fun _ s k h =>
        after waiters := W.attr "_waiters" f3;
        then! W.call "_.remove(_)" [waiters, left.2.2.2.2];
        gives ()) s fun u2 s =>
      after finished_futures := W.attr "finished_futures" left.2.2.2.2;
      then! W.call "_.update(_)" [left.2.2.1, finished_futures];
      after val := W.call "_ - _" [fs2, left.2.2.1];
      after DoneAndNotDoneFutures5 := W.call "DoneAndNotDoneFutures(_, _)" [left.2.2.1, val];
      gives DoneAndNotDoneFutures5 : Prop)
  WithE W h AcquireFutures s k fun _ s k h =>
  Over W h n fs2 [] (fun (l' : List O) f s k =>
    after state := W.attr "_state" f;
    let k := fun (b : Bool) (s : U) => (
      if b = true then
        gives (l' ++ [f])
      else
        gives l' : Prop)
    after b2 := W.test "_ == _" [state, (W.s "CANCELLED_AND_NOTIFIED")];
    if b2 = true then
      gives true
    else
      after b3 := W.test "_ == _" [state, (W.s "FINISHED")];
      gives b3) s fun items s =>
  after done := W.call "set(_)" [(W.lst items)];
  after not_done := W.call "_ - _" [fs2, done];
  let k := fun (b4 : Bool) (s : U) => (
    if b4 = true then
      after DoneAndNotDoneFutures := W.call "DoneAndNotDoneFutures(_, _)" [done, not_done];
      gives (true, DoneAndNotDoneFutures, (done, W.none, W.none))
    else
      let k := fun (b7 : Bool) (s : U) => (
        if b7 = true then
          OverE W h n done () (fun _ f2 s k =>
            let k := fun (b10 : Bool) (s : U) => (
              if b10 = true then
                after b12 := W.truth f2;
                if b12 = true then
                  gives (.inr true)
                else
                  gives (.inl ())
              else
                gives (.inl ()) : Prop)
            after cancelled := W.call "_.cancelled()" [f2];
            after b11 := W.truth cancelled;
            if b11 = false then
              after exception := W.call "_.exception()" [f2];
              gives (!W.isNone exception)
            else
              gives false) (fun _ => false) s fun found s =>
          if found = true then
            after DoneAndNotDoneFutures2 := W.call "DoneAndNotDoneFutures(_, _)" [done, not_done];
            gives (true, DoneAndNotDoneFutures2, (done, W.none, W.none))
          else
            after len := W.num "len(_)" [done];
            after len2 := W.num "len(_)" [fs2];
            after b13 := W.test "_ == _" [(W.int len), (W.int len2)];
            if b13 = true then
              after DoneAndNotDoneFutures3 := W.call "DoneAndNotDoneFutures(_, _)" [done, not_done];
              gives (true, DoneAndNotDoneFutures3, (done, W.none, W.none))
            else
              after waiter := W.call "_create_and_install_waiters(_, _)" [fs2, return_when];
              gives (false, W.none, (done, W.none, waiter))
        else
          after len3 := W.num "len(_)" [done];
          after len4 := W.num "len(_)" [fs2];
          after b14 := W.test "_ == _" [(W.int len3), (W.int len4)];
          if b14 = true then
            after DoneAndNotDoneFutures4 := W.call "DoneAndNotDoneFutures(_, _)" [done, not_done];
            gives (true, DoneAndNotDoneFutures4, (done, W.none, W.none))
          else
            after waiter2 := W.call "_create_and_install_waiters(_, _)" [fs2, return_when];
            gives (false, W.none, (done, W.none, waiter2)) : Prop)
      after b8 := W.test "_ == _" [return_when, (W.s "FIRST_EXCEPTION")];
      if b8 = true then
        after b9 := W.truth done;
        gives b9
      else
        gives false : Prop)
  after b5 := W.test "_ == _" [return_when, (W.s "FIRST_COMPLETED")];
  if b5 = true then
    after b6 := W.truth done;
    gives b6
  else
    gives false
theorem waitFor_only (n : Nat) : Only (fun a s R => WaitForIs W n a s (Ret R) (Err R)) (waitFor W n) := by same_p waitFor WaitForIs []
/-- `Executor.submit`: NotImplementedError() for all arguments, which are not looked at; the body is constant. -/
def ExecutorSubmitIs (a : O × O × O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1
  let fn := a.2.1
  let args := a.2.2.1
  let kwargs := a.2.2.2
  h (W.exc "NotImplementedError" []) s
theorem executorSubmit_only : Only (fun a s R => ExecutorSubmitIs W a s (Ret R) (Err R)) (executorSubmit W) := by same_p executorSubmit ExecutorSubmitIs []
/-- `Executor.map`: If `buffersize` is not None and no int: TypeError(`buffersize must be an integer or None`); if it is less than 1: ValueError(`buffersize must be None or > 0`). `end_time` is `timeout + time.monotonic()` if there is a timeout. Then `submit(fn, *args)` is called for each item of `zip(*iterables)`, in order, or for each of `islice(zipped, buffersize)` if there is a buffersize; the futures are kept in a list, or in a deque. It gives the generator `result_iterator()`, which keeps `fn`, the timeout, the buffersize, `end_time`, the zip, a weak reference to the executor and the futures. `chunksize` is not looked at. -/
def ExecutorMapIs (n : Nat) (a : O × O × O × Option O × Option O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1
  let fn := a.2.1
  let iterables := a.2.2.1
  let timeout := a.2.2.2.1.getD W.none
  let chunksize := a.2.2.2.2.1.getD (W.int 1)
  let buffersize := a.2.2.2.2.2.getD W.none
  let k := fun (b : Bool) (s : U) => (
    if b = true then
      h (W.exc "TypeError" [(W.s "buffersize must be an integer or None")]) s
    else
      let k := fun (b3 : Bool) (s : U) => (
        if b3 = true then
          h (W.exc "ValueError" [(W.s "buffersize must be None or > 0")]) s
        else
          let k := fun (end_time : O) (s : U) => (
            after zipped_iterables := W.call "zip(*_)" [iterables];
            after b5 := W.truth buffersize;
            let k := fun (fs : O) (s : U) => (
              after executor_weakref := W.call "weakref.ref(_)" [self];
              after val := W.call "_()" [(W.clo "result_iterator" [fn, timeout, buffersize, end_time, zipped_iterables, executor_weakref, fs])];
              gives val : Prop)
            if b5 = true then
              after islice := W.call "islice(_, _)" [zipped_iterables, buffersize];
              Over W h n islice [] (fun (l' : List O) args s k =>
                after submit := W.call "_.submit(_, *_)" [self, fn, args];
                gives (l' ++ [submit])) s fun items s =>
              after fs2 := W.call "collections.deque(_)" [(W.lst items)];
              gives fs2
            else
              Over W h n zipped_iterables [] (fun (l'2 : List O) args2 s k =>
                after submit2 := W.call "_.submit(_, *_)" [self, fn, args2];
                gives (l'2 ++ [submit2])) s fun items2 s =>
              gives (W.lst items2) : Prop)
          if W.isNone timeout = false then
            after monotonic := W.call "time.monotonic()" [];
            after end_time2 := W.call "_ + _" [timeout, monotonic];
            gives end_time2
          else
            gives W.none : Prop)
      if W.isNone buffersize = false then
        after b4 := W.test "_ < _" [buffersize, (W.int 1)];
        gives b4
      else
        gives false : Prop)
  if W.isNone buffersize = false then
    after b2 := W.test "isinstance(_, int)" [buffersize];
    gives (!b2)
  else
    gives false
theorem executorMap_only (n : Nat) : Only (fun a s R => ExecutorMapIs W n a s (Ret R) (Err R)) (executorMap W n) := by same_p executorMap ExecutorMapIs []
/-- `Executor.map.result_iterator`: the generator that `map` gives, from its first `next` on. The futures are reversed; while there is one: with a true buffersize, if the executor still is there and `next(zipped_iterables, None)` gives a true tuple, `executor.submit(fn, *args)` is put at the left end; then the future at the right end, which is the oldest, is taken out and `_result_or_cancel(future)` is yielded, with a timeout `_result_or_cancel(future, end_time - time.monotonic())`. In each case, also after an exception or when the generator is closed, each future that is left is cancelled at the end. -/
def ExecutorMapResultIteratorIs (n : Nat) (a : O × O × O × O × O × O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let fn := a.1
  let timeout := a.2.1
  let buffersize := a.2.2.1
  let end_time := a.2.2.2.1
  let zipped_iterables := a.2.2.2.2.1
  let executor_weakref := a.2.2.2.2.2.1
  let fs := a.2.2.2.2.2.2
  let k0 := k
  let h0 := h
  let k := fun (v0 : O) (s : U) => (
    Over W h n fs () (fun (u4 : Unit) future s k =>
      then! W.call "_.cancel()" [future];
      gives ()) s fun u5 s =>
    k0 v0 s : Prop)
  let h := fun (e0 : O) (s : U) => (
    Over W h n fs () (fun (u4 : Unit) future s k =>
      then! W.call "_.cancel()" [future];
      gives ()) s fun u5 s =>
    h0 e0 s : Prop)
  then! W.call "_.reverse()" [fs];
  While W h (fun (u : Unit) s k =>
    after b := W.truth fs;
    if b = true then
      after b2 := W.truth buffersize;
      let k := fun (u2 : Unit) (s : U) => (
        if W.isNone timeout = true then
          after pop := W.call "_.pop()" [fs];
          after result_or_cancel := W.call "_result_or_cancel(_)" [pop];
          then! W.call "yield _" [result_or_cancel];
          gives (.inl ())
        else
          after pop2 := W.call "_.pop()" [fs];
          after monotonic := W.call "time.monotonic()" [];
          after val := W.call "_ - _" [end_time, monotonic];
          after result_or_cancel2 := W.call "_result_or_cancel(_, _)" [pop2, val];
          then! W.call "yield _" [result_or_cancel2];
          gives (.inl ()) : Prop)
      if b2 = true then
        after executor := W.call "_()" [executor_weakref];
        after b3 := W.truth executor;
        if b3 = true then
          after args := W.call "next(_, _)" [zipped_iterables, W.none];
          after b4 := W.truth args;
          if b4 = true then
            after submit := W.call "_.submit(_, *_)" [executor, fn, args];
            then! W.call "_.appendleft(_)" [fs, submit];
            gives ()
          else
            gives ()
        else
          gives ()
      else
        gives ()
    else
      gives (.inr ())) n () s fun u3 s =>
  gives W.none
theorem executorMapResultIterator_only (n : Nat) : Only (fun a s R => ExecutorMapResultIteratorIs W n a s (Ret R) (Err R)) (executorMapResultIterator W n) := by same_p executorMapResultIterator ExecutorMapResultIteratorIs []
/-- `Executor.shutdown`: None for all arguments, which are not looked at; nothing changes; the body is constant. -/
def ExecutorShutdownIs (a : O × Option O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1
  let wait := a.2.1.getD (W.bool true)
  let cancel_futures := a.2.2.getD (W.bool false)
  gives W.none
theorem executorShutdown_only : Only (fun a s R => ExecutorShutdownIs W a s (Ret R) (Err R)) (executorShutdown W) := by same_p executorShutdown ExecutorShutdownIs []
/-- `Executor.__enter__`: Gives the executor itself; the body is constant. -/
def ExecutorEnterIs (W : World U O) (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a
  gives self
theorem executorEnter_only : Only (fun a s R => ExecutorEnterIs W a s (Ret R) (Err R)) (executorEnter W) := by same_p executorEnter ExecutorEnterIs []
/-- `Executor.__exit__`: `self.shutdown(wait=True)`, whatever the arguments are; False is given, so an exception goes on. -/
def ExecutorExitIs (a : O × O × O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1
  let exc_type := a.2.1
  let exc_val := a.2.2.1
  let exc_tb := a.2.2.2
  then! W.call "_.shutdown(wait=_)" [self, (W.bool true)];
  gives (W.bool false)
theorem executorExit_only : Only (fun a s R => ExecutorExitIs W a s (Ret R) (Err R)) (executorExit W) := by same_p executorExit ExecutorExitIs []
end
end PyLean.CoreLibs.FutMod
