import PyLean.CoreLibs.FutMod.Execs

/-! Functions that one could write in place of those of Execs.lean, each with one mistake of meaning. They are refuted in ExecsWrong.lean. -/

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

/-- never clears the event, so that it does not wait any more -/
def asCompleted_w1 (n : Nat) : O × Option O → M U O O := fun (fs, timeout') => do
  let timeout := timeout'.getD W.none
  let end_time ← (do
    if W.isNone timeout = false then do
      let monotonic ← W.call "time.monotonic()" []
      W.call "_ + _" [timeout, monotonic]
    else do
      return W.none)
  let fs2 ← W.call "set(_)" [fs]
  let len ← W.num "len(_)" [fs2]
  let AcquireFutures ← W.call "_AcquireFutures(_)" [fs2]
  let st ← (do
    withE W AcquireFutures fun _ => do
      let items ← (do
        over W n fs2 [] fun (l' : List O) f => do
          let state ← W.attr "_state" f
          let b ← (do
            let b2 ← W.test "_ == _" [state, (W.s "CANCELLED_AND_NOTIFIED")]
            if b2 = true then do
              return true
            else do
              W.test "_ == _" [state, (W.s "FINISHED")])
          if b = true then do
            return (l' ++ [f])
          else do
            return l')
      let finished ← W.call "set(_)" [(W.lst items)]
      let pending ← W.call "_ - _" [fs2, finished]
      let waiter ← W.call "_create_and_install_waiters(_, _)" [fs2, (W.s "_AS_COMPLETED")]
      return (W.none, finished, pending, waiter))
  let finished2 ← W.call "list(_)" [st.2.1]
  finallyX (do
    let yield_finished_futures ← W.call "_yield_finished_futures(_, _, ref_collect=_)" [finished2, st.2.2.2, (W.tup [fs2])]
    do_ W "yield from _" [yield_finished_futures]
    let finished6 ← (do
      whileX W (fun (finished3 : O) => do
        let b4 ← W.truth st.2.2.1
        if b4 = true then do
          let wait_timeout ← (do
            if W.isNone timeout = true then do
              return W.none
            else do
              let monotonic2 ← W.call "time.monotonic()" []
              let wait_timeout2 ← W.call "_ - _" [end_time, monotonic2]
              let b5 ← W.test "_ < _" [wait_timeout2, (W.int 0)]
              if b5 = true then do
                let len2 ← W.num "len(_)" [st.2.2.1]
                let txt ← W.text (W.int len2)
                let txt2 ← W.text (W.int len)
                raise (W.exc "TimeoutError" [(W.str (txt ++ cs " (of " ++ txt2 ++ cs ") futures unfinished"))])
              else do
                return wait_timeout2)
          let event ← W.attr "event" st.2.2.2
          do_ W "_.wait(_)" [event, wait_timeout]
          let lock ← W.attr "lock" st.2.2.2
          let finished4 ← (do
            withE W lock fun _ => do
              let finished5 ← W.attr "finished_futures" st.2.2.2
              let x' ← W.call "[]" []
              W.setattr "finished_futures" st.2.2.2 x'
              return finished5)
          do_ W "_.reverse()" [finished4]
          let yield_finished_futures2 ← W.call "_yield_finished_futures(_, _, ref_collect=_)" [finished4, st.2.2.2, (W.tup [fs2, st.2.2.1])]
          do_ W "yield from _" [yield_finished_futures2]
          return (.inl finished4)
        else do
          return (.inr finished3)) n finished2)
    return W.none) (do
    let u2 ← (do
      over W n fs2 () fun (u : Unit) f2 => do
        let condition ← W.attr "_condition" f2
        withE W condition fun _ => do
          let waiters ← W.attr "_waiters" f2
          do_ W "_.remove(_)" [waiters, st.2.2.2]
          return ())
    return ())
/-- gives the futures in the other order -/
def asCompleted_w2 (n : Nat) : O × Option O → M U O O := fun (fs, timeout') => do
  let timeout := timeout'.getD W.none
  let end_time ← (do
    if W.isNone timeout = false then do
      let monotonic ← W.call "time.monotonic()" []
      W.call "_ + _" [timeout, monotonic]
    else do
      return W.none)
  let fs2 ← W.call "set(_)" [fs]
  let len ← W.num "len(_)" [fs2]
  let AcquireFutures ← W.call "_AcquireFutures(_)" [fs2]
  let st ← (do
    withE W AcquireFutures fun _ => do
      let items ← (do
        over W n fs2 [] fun (l' : List O) f => do
          let state ← W.attr "_state" f
          let b ← (do
            let b2 ← W.test "_ == _" [state, (W.s "CANCELLED_AND_NOTIFIED")]
            if b2 = true then do
              return true
            else do
              W.test "_ == _" [state, (W.s "FINISHED")])
          if b = true then do
            return (l' ++ [f])
          else do
            return l')
      let finished ← W.call "set(_)" [(W.lst items)]
      let pending ← W.call "_ - _" [fs2, finished]
      let waiter ← W.call "_create_and_install_waiters(_, _)" [fs2, (W.s "_AS_COMPLETED")]
      return (W.none, finished, pending, waiter))
  let finished2 ← W.call "list(_)" [st.2.1]
  finallyX (do
    let yield_finished_futures ← W.call "_yield_finished_futures(_, _, ref_collect=_)" [finished2, st.2.2.2, (W.tup [fs2])]
    do_ W "yield from _" [yield_finished_futures]
    let finished6 ← (do
      whileX W (fun (finished3 : O) => do
        let b4 ← W.truth st.2.2.1
        if b4 = true then do
          let wait_timeout ← (do
            if W.isNone timeout = true then do
              return W.none
            else do
              let monotonic2 ← W.call "time.monotonic()" []
              let wait_timeout2 ← W.call "_ - _" [end_time, monotonic2]
              let b5 ← W.test "_ < _" [wait_timeout2, (W.int 0)]
              if b5 = true then do
                let len2 ← W.num "len(_)" [st.2.2.1]
                let txt ← W.text (W.int len2)
                let txt2 ← W.text (W.int len)
                raise (W.exc "TimeoutError" [(W.str (txt ++ cs " (of " ++ txt2 ++ cs ") futures unfinished"))])
              else do
                return wait_timeout2)
          let event ← W.attr "event" st.2.2.2
          do_ W "_.wait(_)" [event, wait_timeout]
          let lock ← W.attr "lock" st.2.2.2
          let finished4 ← (do
            withE W lock fun _ => do
              let finished5 ← W.attr "finished_futures" st.2.2.2
              let x' ← W.call "[]" []
              W.setattr "finished_futures" st.2.2.2 x'
              let event2 ← W.attr "event" st.2.2.2
              do_ W "_.clear()" [event2]
              return finished5)
          let yield_finished_futures2 ← W.call "_yield_finished_futures(_, _, ref_collect=_)" [finished4, st.2.2.2, (W.tup [fs2, st.2.2.1])]
          do_ W "yield from _" [yield_finished_futures2]
          return (.inl finished4)
        else do
          return (.inr finished3)) n finished2)
    return W.none) (do
    let u2 ← (do
      over W n fs2 () fun (u : Unit) f2 => do
        let condition ← W.attr "_condition" f2
        withE W condition fun _ => do
          let waiters ← W.attr "_waiters" f2
          do_ W "_.remove(_)" [waiters, st.2.2.2]
          return ())
    return ())
/-- raises while there is time -/
def asCompleted_w3 (n : Nat) : O × Option O → M U O O := fun (fs, timeout') => do
  let timeout := timeout'.getD W.none
  let end_time ← (do
    if W.isNone timeout = false then do
      let monotonic ← W.call "time.monotonic()" []
      W.call "_ + _" [timeout, monotonic]
    else do
      return W.none)
  let fs2 ← W.call "set(_)" [fs]
  let len ← W.num "len(_)" [fs2]
  let AcquireFutures ← W.call "_AcquireFutures(_)" [fs2]
  let st ← (do
    withE W AcquireFutures fun _ => do
      let items ← (do
        over W n fs2 [] fun (l' : List O) f => do
          let state ← W.attr "_state" f
          let b ← (do
            let b2 ← W.test "_ == _" [state, (W.s "CANCELLED_AND_NOTIFIED")]
            if b2 = true then do
              return true
            else do
              W.test "_ == _" [state, (W.s "FINISHED")])
          if b = true then do
            return (l' ++ [f])
          else do
            return l')
      let finished ← W.call "set(_)" [(W.lst items)]
      let pending ← W.call "_ - _" [fs2, finished]
      let waiter ← W.call "_create_and_install_waiters(_, _)" [fs2, (W.s "_AS_COMPLETED")]
      return (W.none, finished, pending, waiter))
  let finished2 ← W.call "list(_)" [st.2.1]
  finallyX (do
    let yield_finished_futures ← W.call "_yield_finished_futures(_, _, ref_collect=_)" [finished2, st.2.2.2, (W.tup [fs2])]
    do_ W "yield from _" [yield_finished_futures]
    let finished6 ← (do
      whileX W (fun (finished3 : O) => do
        let b4 ← W.truth st.2.2.1
        if b4 = true then do
          let wait_timeout ← (do
            if W.isNone timeout = true then do
              return W.none
            else do
              let monotonic2 ← W.call "time.monotonic()" []
              let wait_timeout2 ← W.call "_ - _" [end_time, monotonic2]
              let b5 ← W.test "_ > _" [wait_timeout2, (W.int 0)]
              if b5 = true then do
                let len2 ← W.num "len(_)" [st.2.2.1]
                let txt ← W.text (W.int len2)
                let txt2 ← W.text (W.int len)
                raise (W.exc "TimeoutError" [(W.str (txt ++ cs " (of " ++ txt2 ++ cs ") futures unfinished"))])
              else do
                return wait_timeout2)
          let event ← W.attr "event" st.2.2.2
          do_ W "_.wait(_)" [event, wait_timeout]
          let lock ← W.attr "lock" st.2.2.2
          let finished4 ← (do
            withE W lock fun _ => do
              let finished5 ← W.attr "finished_futures" st.2.2.2
              let x' ← W.call "[]" []
              W.setattr "finished_futures" st.2.2.2 x'
              let event2 ← W.attr "event" st.2.2.2
              do_ W "_.clear()" [event2]
              return finished5)
          do_ W "_.reverse()" [finished4]
          let yield_finished_futures2 ← W.call "_yield_finished_futures(_, _, ref_collect=_)" [finished4, st.2.2.2, (W.tup [fs2, st.2.2.1])]
          do_ W "yield from _" [yield_finished_futures2]
          return (.inl finished4)
        else do
          return (.inr finished3)) n finished2)
    return W.none) (do
    let u2 ← (do
      over W n fs2 () fun (u : Unit) f2 => do
        let condition ← W.attr "_condition" f2
        withE W condition fun _ => do
          let waiters ← W.attr "_waiters" f2
          do_ W "_.remove(_)" [waiters, st.2.2.2]
          return ())
    return ())
/-- gives a future twice that was given twice -/
def asCompleted_w4 (n : Nat) : O × Option O → M U O O := fun (fs, timeout') => do
  let timeout := timeout'.getD W.none
  let end_time ← (do
    if W.isNone timeout = false then do
      let monotonic ← W.call "time.monotonic()" []
      W.call "_ + _" [timeout, monotonic]
    else do
      return W.none)
  let fs2 ← W.call "list(_)" [fs]
  let len ← W.num "len(_)" [fs2]
  let AcquireFutures ← W.call "_AcquireFutures(_)" [fs2]
  let st ← (do
    withE W AcquireFutures fun _ => do
      let items ← (do
        over W n fs2 [] fun (l' : List O) f => do
          let state ← W.attr "_state" f
          let b ← (do
            let b2 ← W.test "_ == _" [state, (W.s "CANCELLED_AND_NOTIFIED")]
            if b2 = true then do
              return true
            else do
              W.test "_ == _" [state, (W.s "FINISHED")])
          if b = true then do
            return (l' ++ [f])
          else do
            return l')
      let finished ← W.call "set(_)" [(W.lst items)]
      let pending ← W.call "_ - _" [fs2, finished]
      let waiter ← W.call "_create_and_install_waiters(_, _)" [fs2, (W.s "_AS_COMPLETED")]
      return (W.none, finished, pending, waiter))
  let finished2 ← W.call "list(_)" [st.2.1]
  finallyX (do
    let yield_finished_futures ← W.call "_yield_finished_futures(_, _, ref_collect=_)" [finished2, st.2.2.2, (W.tup [fs2])]
    do_ W "yield from _" [yield_finished_futures]
    let finished6 ← (do
      whileX W (fun (finished3 : O) => do
        let b4 ← W.truth st.2.2.1
        if b4 = true then do
          let wait_timeout ← (do
            if W.isNone timeout = true then do
              return W.none
            else do
              let monotonic2 ← W.call "time.monotonic()" []
              let wait_timeout2 ← W.call "_ - _" [end_time, monotonic2]
              let b5 ← W.test "_ < _" [wait_timeout2, (W.int 0)]
              if b5 = true then do
                let len2 ← W.num "len(_)" [st.2.2.1]
                let txt ← W.text (W.int len2)
                let txt2 ← W.text (W.int len)
                raise (W.exc "TimeoutError" [(W.str (txt ++ cs " (of " ++ txt2 ++ cs ") futures unfinished"))])
              else do
                return wait_timeout2)
          let event ← W.attr "event" st.2.2.2
          do_ W "_.wait(_)" [event, wait_timeout]
          let lock ← W.attr "lock" st.2.2.2
          let finished4 ← (do
            withE W lock fun _ => do
              let finished5 ← W.attr "finished_futures" st.2.2.2
              let x' ← W.call "[]" []
              W.setattr "finished_futures" st.2.2.2 x'
              let event2 ← W.attr "event" st.2.2.2
              do_ W "_.clear()" [event2]
              return finished5)
          do_ W "_.reverse()" [finished4]
          let yield_finished_futures2 ← W.call "_yield_finished_futures(_, _, ref_collect=_)" [finished4, st.2.2.2, (W.tup [fs2, st.2.2.1])]
          do_ W "yield from _" [yield_finished_futures2]
          return (.inl finished4)
        else do
          return (.inr finished3)) n finished2)
    return W.none) (do
    let u2 ← (do
      over W n fs2 () fun (u : Unit) f2 => do
        let condition ← W.attr "_condition" f2
        withE W condition fun _ => do
          let waiters ← W.attr "_waiters" f2
          do_ W "_.remove(_)" [waiters, st.2.2.2]
          return ())
    return ())
/-- forgets the futures that finished while it waited -/
def waitFor_w1 (n : Nat) : O × Option O × Option O → M U O O := fun (fs, timeout', return_when') => do
  let timeout := timeout'.getD W.none
  let return_when := return_when'.getD (W.s "ALL_COMPLETED")
  let fs2 ← W.call "set(_)" [fs]
  let AcquireFutures ← W.call "_AcquireFutures(_)" [fs2]
  let left ← (do
    withE W AcquireFutures fun _ => do
      let items ← (do
        over W n fs2 [] fun (l' : List O) f => do
          let state ← W.attr "_state" f
          let b ← (do
            let b2 ← W.test "_ == _" [state, (W.s "CANCELLED_AND_NOTIFIED")]
            if b2 = true then do
              return true
            else do
              W.test "_ == _" [state, (W.s "FINISHED")])
          if b = true then do
            return (l' ++ [f])
          else do
            return l')
      let done ← W.call "set(_)" [(W.lst items)]
      let not_done ← W.call "_ - _" [fs2, done]
      let b4 ← (do
        let b5 ← W.test "_ == _" [return_when, (W.s "FIRST_COMPLETED")]
        if b5 = true then do
          W.truth done
        else do
          return false)
      if b4 = true then do
        let DoneAndNotDoneFutures ← W.call "DoneAndNotDoneFutures(_, _)" [done, not_done]
        return (true, DoneAndNotDoneFutures, (done, W.none, W.none))
      else do
        let b7 ← (do
          let b8 ← W.test "_ == _" [return_when, (W.s "FIRST_EXCEPTION")]
          if b8 = true then do
            W.truth done
          else do
            return false)
        if b7 = true then do
          let found ← (do
            overE W n done () (fun _ f2 => do
              let b10 ← (do
                let cancelled ← W.call "_.cancelled()" [f2]
                let b11 ← W.truth cancelled
                if b11 = false then do
                  let exception ← W.call "_.exception()" [f2]
                  return (!W.isNone exception)
                else do
                  return false)
              if b10 = true then do
                let b12 ← W.truth f2
                if b12 = true then do
                  return (.inr true)
                else do
                  return (.inl ())
              else do
                return (.inl ())) fun _ => false)
          if found = true then do
            let DoneAndNotDoneFutures2 ← W.call "DoneAndNotDoneFutures(_, _)" [done, not_done]
            return (true, DoneAndNotDoneFutures2, (done, W.none, W.none))
          else do
            let len ← W.num "len(_)" [done]
            let len2 ← W.num "len(_)" [fs2]
            let b13 ← W.test "_ == _" [(W.int len), (W.int len2)]
            if b13 = true then do
              let DoneAndNotDoneFutures3 ← W.call "DoneAndNotDoneFutures(_, _)" [done, not_done]
              return (true, DoneAndNotDoneFutures3, (done, W.none, W.none))
            else do
              let waiter ← W.call "_create_and_install_waiters(_, _)" [fs2, return_when]
              return (false, W.none, (done, W.none, waiter))
        else do
          let len3 ← W.num "len(_)" [done]
          let len4 ← W.num "len(_)" [fs2]
          let b14 ← W.test "_ == _" [(W.int len3), (W.int len4)]
          if b14 = true then do
            let DoneAndNotDoneFutures4 ← W.call "DoneAndNotDoneFutures(_, _)" [done, not_done]
            return (true, DoneAndNotDoneFutures4, (done, W.none, W.none))
          else do
            let waiter2 ← W.call "_create_and_install_waiters(_, _)" [fs2, return_when]
            return (false, W.none, (done, W.none, waiter2)))
  if left.1 = true then do
    return left.2.1
  else do
    let event ← W.attr "event" left.2.2.2.2
    do_ W "_.wait(_)" [event, timeout]
    let u2 ← (do
      over W n fs2 () fun (u : Unit) f3 => do
        let condition ← W.attr "_condition" f3
        withE W condition fun _ => do
          let waiters ← W.attr "_waiters" f3
          do_ W "_.remove(_)" [waiters, left.2.2.2.2]
          return ())
    let val ← W.call "_ - _" [fs2, left.2.2.1]
    W.call "DoneAndNotDoneFutures(_, _)" [left.2.2.1, val]
/-- does not pass the timeout on -/
def waitFor_w2 (n : Nat) : O × Option O × Option O → M U O O := fun (fs, timeout', return_when') => do
  let timeout := timeout'.getD W.none
  let return_when := return_when'.getD (W.s "ALL_COMPLETED")
  let fs2 ← W.call "set(_)" [fs]
  let AcquireFutures ← W.call "_AcquireFutures(_)" [fs2]
  let left ← (do
    withE W AcquireFutures fun _ => do
      let items ← (do
        over W n fs2 [] fun (l' : List O) f => do
          let state ← W.attr "_state" f
          let b ← (do
            let b2 ← W.test "_ == _" [state, (W.s "CANCELLED_AND_NOTIFIED")]
            if b2 = true then do
              return true
            else do
              W.test "_ == _" [state, (W.s "FINISHED")])
          if b = true then do
            return (l' ++ [f])
          else do
            return l')
      let done ← W.call "set(_)" [(W.lst items)]
      let not_done ← W.call "_ - _" [fs2, done]
      let b4 ← (do
        let b5 ← W.test "_ == _" [return_when, (W.s "FIRST_COMPLETED")]
        if b5 = true then do
          W.truth done
        else do
          return false)
      if b4 = true then do
        let DoneAndNotDoneFutures ← W.call "DoneAndNotDoneFutures(_, _)" [done, not_done]
        return (true, DoneAndNotDoneFutures, (done, W.none, W.none))
      else do
        let b7 ← (do
          let b8 ← W.test "_ == _" [return_when, (W.s "FIRST_EXCEPTION")]
          if b8 = true then do
            W.truth done
          else do
            return false)
        if b7 = true then do
          let found ← (do
            overE W n done () (fun _ f2 => do
              let b10 ← (do
                let cancelled ← W.call "_.cancelled()" [f2]
                let b11 ← W.truth cancelled
                if b11 = false then do
                  let exception ← W.call "_.exception()" [f2]
                  return (!W.isNone exception)
                else do
                  return false)
              if b10 = true then do
                let b12 ← W.truth f2
                if b12 = true then do
                  return (.inr true)
                else do
                  return (.inl ())
              else do
                return (.inl ())) fun _ => false)
          if found = true then do
            let DoneAndNotDoneFutures2 ← W.call "DoneAndNotDoneFutures(_, _)" [done, not_done]
            return (true, DoneAndNotDoneFutures2, (done, W.none, W.none))
          else do
            let len ← W.num "len(_)" [done]
            let len2 ← W.num "len(_)" [fs2]
            let b13 ← W.test "_ == _" [(W.int len), (W.int len2)]
            if b13 = true then do
              let DoneAndNotDoneFutures3 ← W.call "DoneAndNotDoneFutures(_, _)" [done, not_done]
              return (true, DoneAndNotDoneFutures3, (done, W.none, W.none))
            else do
              let waiter ← W.call "_create_and_install_waiters(_, _)" [fs2, return_when]
              return (false, W.none, (done, W.none, waiter))
        else do
          let len3 ← W.num "len(_)" [done]
          let len4 ← W.num "len(_)" [fs2]
          let b14 ← W.test "_ == _" [(W.int len3), (W.int len4)]
          if b14 = true then do
            let DoneAndNotDoneFutures4 ← W.call "DoneAndNotDoneFutures(_, _)" [done, not_done]
            return (true, DoneAndNotDoneFutures4, (done, W.none, W.none))
          else do
            let waiter2 ← W.call "_create_and_install_waiters(_, _)" [fs2, return_when]
            return (false, W.none, (done, W.none, waiter2)))
  if left.1 = true then do
    return left.2.1
  else do
    let event ← W.attr "event" left.2.2.2.2
    do_ W "_.wait()" [event]
    let u2 ← (do
      over W n fs2 () fun (u : Unit) f3 => do
        let condition ← W.attr "_condition" f3
        withE W condition fun _ => do
          let waiters ← W.attr "_waiters" f3
          do_ W "_.remove(_)" [waiters, left.2.2.2.2]
          return ())
    let finished_futures ← W.attr "finished_futures" left.2.2.2.2
    do_ W "_.update(_)" [left.2.2.1, finished_futures]
    let val ← W.call "_ - _" [fs2, left.2.2.1]
    W.call "DoneAndNotDoneFutures(_, _)" [left.2.2.1, val]
/-- gives the futures that were not done at the beginning -/
def waitFor_w3 (n : Nat) : O × Option O × Option O → M U O O := fun (fs, timeout', return_when') => do
  let timeout := timeout'.getD W.none
  let return_when := return_when'.getD (W.s "ALL_COMPLETED")
  let fs2 ← W.call "set(_)" [fs]
  let AcquireFutures ← W.call "_AcquireFutures(_)" [fs2]
  let left ← (do
    withE W AcquireFutures fun _ => do
      let items ← (do
        over W n fs2 [] fun (l' : List O) f => do
          let state ← W.attr "_state" f
          let b ← (do
            let b2 ← W.test "_ == _" [state, (W.s "CANCELLED_AND_NOTIFIED")]
            if b2 = true then do
              return true
            else do
              W.test "_ == _" [state, (W.s "FINISHED")])
          if b = true then do
            return (l' ++ [f])
          else do
            return l')
      let done ← W.call "set(_)" [(W.lst items)]
      let not_done ← W.call "_ - _" [fs2, done]
      let b4 ← (do
        let b5 ← W.test "_ == _" [return_when, (W.s "FIRST_COMPLETED")]
        if b5 = true then do
          W.truth done
        else do
          return false)
      if b4 = true then do
        let DoneAndNotDoneFutures ← W.call "DoneAndNotDoneFutures(_, _)" [done, not_done]
        return (true, DoneAndNotDoneFutures, (done, W.none, not_done, W.none))
      else do
        let b7 ← (do
          let b8 ← W.test "_ == _" [return_when, (W.s "FIRST_EXCEPTION")]
          if b8 = true then do
            W.truth done
          else do
            return false)
        if b7 = true then do
          let found ← (do
            overE W n done () (fun _ f2 => do
              let b10 ← (do
                let cancelled ← W.call "_.cancelled()" [f2]
                let b11 ← W.truth cancelled
                if b11 = false then do
                  let exception ← W.call "_.exception()" [f2]
                  return (!W.isNone exception)
                else do
                  return false)
              if b10 = true then do
                let b12 ← W.truth f2
                if b12 = true then do
                  return (.inr true)
                else do
                  return (.inl ())
              else do
                return (.inl ())) fun _ => false)
          if found = true then do
            let DoneAndNotDoneFutures2 ← W.call "DoneAndNotDoneFutures(_, _)" [done, not_done]
            return (true, DoneAndNotDoneFutures2, (done, W.none, not_done, W.none))
          else do
            let len ← W.num "len(_)" [done]
            let len2 ← W.num "len(_)" [fs2]
            let b13 ← W.test "_ == _" [(W.int len), (W.int len2)]
            if b13 = true then do
              let DoneAndNotDoneFutures3 ← W.call "DoneAndNotDoneFutures(_, _)" [done, not_done]
              return (true, DoneAndNotDoneFutures3, (done, W.none, not_done, W.none))
            else do
              let waiter ← W.call "_create_and_install_waiters(_, _)" [fs2, return_when]
              return (false, W.none, (done, W.none, not_done, waiter))
        else do
          let len3 ← W.num "len(_)" [done]
          let len4 ← W.num "len(_)" [fs2]
          let b14 ← W.test "_ == _" [(W.int len3), (W.int len4)]
          if b14 = true then do
            let DoneAndNotDoneFutures4 ← W.call "DoneAndNotDoneFutures(_, _)" [done, not_done]
            return (true, DoneAndNotDoneFutures4, (done, W.none, not_done, W.none))
          else do
            let waiter2 ← W.call "_create_and_install_waiters(_, _)" [fs2, return_when]
            return (false, W.none, (done, W.none, not_done, waiter2)))
  if left.1 = true then do
    return left.2.1
  else do
    let event ← W.attr "event" left.2.2.2.2.2
    do_ W "_.wait(_)" [event, timeout]
    let u2 ← (do
      over W n fs2 () fun (u : Unit) f3 => do
        let condition ← W.attr "_condition" f3
        withE W condition fun _ => do
          let waiters ← W.attr "_waiters" f3
          do_ W "_.remove(_)" [waiters, left.2.2.2.2.2]
          return ())
    let finished_futures ← W.attr "finished_futures" left.2.2.2.2.2
    do_ W "_.update(_)" [left.2.2.1, finished_futures]
    W.call "DoneAndNotDoneFutures(_, _)" [left.2.2.1, left.2.2.2.2.1]
/-- comes back when one is done -/
def waitFor_w4 (n : Nat) : O × Option O × Option O → M U O O := fun (fs, timeout', return_when') => do
  let timeout := timeout'.getD W.none
  let return_when := return_when'.getD (W.s "ALL_COMPLETED")
  let fs2 ← W.call "set(_)" [fs]
  let AcquireFutures ← W.call "_AcquireFutures(_)" [fs2]
  let left ← (do
    withE W AcquireFutures fun _ => do
      let items ← (do
        over W n fs2 [] fun (l' : List O) f => do
          let state ← W.attr "_state" f
          let b ← (do
            let b2 ← W.test "_ == _" [state, (W.s "CANCELLED_AND_NOTIFIED")]
            if b2 = true then do
              return true
            else do
              W.test "_ == _" [state, (W.s "FINISHED")])
          if b = true then do
            return (l' ++ [f])
          else do
            return l')
      let done ← W.call "set(_)" [(W.lst items)]
      let not_done ← W.call "_ - _" [fs2, done]
      let b4 ← (do
        let b5 ← W.test "_ == _" [return_when, (W.s "FIRST_COMPLETED")]
        if b5 = true then do
          W.truth done
        else do
          return false)
      if b4 = true then do
        let DoneAndNotDoneFutures ← W.call "DoneAndNotDoneFutures(_, _)" [done, not_done]
        return (true, DoneAndNotDoneFutures, (done, W.none, W.none))
      else do
        let b7 ← (do
          let b8 ← W.test "_ == _" [return_when, (W.s "FIRST_EXCEPTION")]
          if b8 = true then do
            W.truth done
          else do
            return false)
        if b7 = true then do
          let found ← (do
            overE W n done () (fun _ f2 => do
              let b10 ← (do
                let cancelled ← W.call "_.cancelled()" [f2]
                let b11 ← W.truth cancelled
                if b11 = false then do
                  let exception ← W.call "_.exception()" [f2]
                  return (!W.isNone exception)
                else do
                  return false)
              if b10 = true then do
                let b12 ← W.truth f2
                if b12 = true then do
                  return (.inr true)
                else do
                  return (.inl ())
              else do
                return (.inl ())) fun _ => false)
          if found = true then do
            let DoneAndNotDoneFutures2 ← W.call "DoneAndNotDoneFutures(_, _)" [done, not_done]
            return (true, DoneAndNotDoneFutures2, (done, W.none, W.none))
          else do
            let b13 ← W.truth done
            if b13 = true then do
              let DoneAndNotDoneFutures3 ← W.call "DoneAndNotDoneFutures(_, _)" [done, not_done]
              return (true, DoneAndNotDoneFutures3, (done, W.none, W.none))
            else do
              let waiter ← W.call "_create_and_install_waiters(_, _)" [fs2, return_when]
              return (false, W.none, (done, W.none, waiter))
        else do
          let b14 ← W.truth done
          if b14 = true then do
            let DoneAndNotDoneFutures4 ← W.call "DoneAndNotDoneFutures(_, _)" [done, not_done]
            return (true, DoneAndNotDoneFutures4, (done, W.none, W.none))
          else do
            let waiter2 ← W.call "_create_and_install_waiters(_, _)" [fs2, return_when]
            return (false, W.none, (done, W.none, waiter2)))
  if left.1 = true then do
    return left.2.1
  else do
    let event ← W.attr "event" left.2.2.2.2
    do_ W "_.wait(_)" [event, timeout]
    let u2 ← (do
      over W n fs2 () fun (u : Unit) f3 => do
        let condition ← W.attr "_condition" f3
        withE W condition fun _ => do
          let waiters ← W.attr "_waiters" f3
          do_ W "_.remove(_)" [waiters, left.2.2.2.2]
          return ())
    let finished_futures ← W.attr "finished_futures" left.2.2.2.2
    do_ W "_.update(_)" [left.2.2.1, finished_futures]
    let val ← W.call "_ - _" [fs2, left.2.2.1]
    W.call "DoneAndNotDoneFutures(_, _)" [left.2.2.1, val]
/-- gives None -/
def executorSubmit_w1 : O × O × O × O → M U O O := fun (self, fn, args, kwargs) => do
  return W.none
/-- takes a buffersize of 0 -/
def executorMap_w1 (n : Nat) : O × O × O × Option O × Option O × Option O → M U O O := fun (self, fn, iterables, timeout', chunksize', buffersize') => do
  let timeout := timeout'.getD W.none
  let chunksize := chunksize'.getD (W.int 1)
  let buffersize := buffersize'.getD W.none
  let b ← (do
    if W.isNone buffersize = false then do
      let b2 ← W.test "isinstance(_, int)" [buffersize]
      return (!b2)
    else do
      return false)
  if b = true then do
    raise (W.exc "TypeError" [(W.s "buffersize must be an integer or None")])
  else do
    let b3 ← (do
      if W.isNone buffersize = false then do
        W.test "_ < _" [buffersize, (W.int 0)]
      else do
        return false)
    if b3 = true then do
      raise (W.exc "ValueError" [(W.s "buffersize must be None or > 0")])
    else do
      let end_time ← (do
        if W.isNone timeout = false then do
          let monotonic ← W.call "time.monotonic()" []
          W.call "_ + _" [timeout, monotonic]
        else do
          return W.none)
      let zipped_iterables ← W.call "zip(*_)" [iterables]
      let b5 ← W.truth buffersize
      let fs ← (do
        if b5 = true then do
          let islice ← W.call "islice(_, _)" [zipped_iterables, buffersize]
          let items ← (do
            over W n islice [] fun (l' : List O) args => do
              let submit ← W.call "_.submit(_, *_)" [self, fn, args]
              return (l' ++ [submit]))
          W.call "collections.deque(_)" [(W.lst items)]
        else do
          let items2 ← (do
            over W n zipped_iterables [] fun (l'2 : List O) args2 => do
              let submit2 ← W.call "_.submit(_, *_)" [self, fn, args2]
              return (l'2 ++ [submit2]))
          return (W.lst items2))
      let executor_weakref ← W.call "weakref.ref(_)" [self]
      W.call "_()" [(W.clo "result_iterator" [fn, timeout, buffersize, end_time, zipped_iterables, executor_weakref, fs])]
/-- submits all at once in spite of the buffersize -/
def executorMap_w2 (n : Nat) : O × O × O × Option O × Option O × Option O → M U O O := fun (self, fn, iterables, timeout', chunksize', buffersize') => do
  let timeout := timeout'.getD W.none
  let chunksize := chunksize'.getD (W.int 1)
  let buffersize := buffersize'.getD W.none
  let b ← (do
    if W.isNone buffersize = false then do
      let b2 ← W.test "isinstance(_, int)" [buffersize]
      return (!b2)
    else do
      return false)
  if b = true then do
    raise (W.exc "TypeError" [(W.s "buffersize must be an integer or None")])
  else do
    let b3 ← (do
      if W.isNone buffersize = false then do
        W.test "_ < _" [buffersize, (W.int 1)]
      else do
        return false)
    if b3 = true then do
      raise (W.exc "ValueError" [(W.s "buffersize must be None or > 0")])
    else do
      let end_time ← (do
        if W.isNone timeout = false then do
          let monotonic ← W.call "time.monotonic()" []
          W.call "_ + _" [timeout, monotonic]
        else do
          return W.none)
      let zipped_iterables ← W.call "zip(*_)" [iterables]
      let b5 ← W.truth buffersize
      let fs ← (do
        if b5 = true then do
          let items ← (do
            over W n zipped_iterables [] fun (l' : List O) args => do
              let submit ← W.call "_.submit(_, *_)" [self, fn, args]
              return (l' ++ [submit]))
          W.call "collections.deque(_)" [(W.lst items)]
        else do
          let items2 ← (do
            over W n zipped_iterables [] fun (l'2 : List O) args2 => do
              let submit2 ← W.call "_.submit(_, *_)" [self, fn, args2]
              return (l'2 ++ [submit2]))
          return (W.lst items2))
      let executor_weakref ← W.call "weakref.ref(_)" [self]
      W.call "_()" [(W.clo "result_iterator" [fn, timeout, buffersize, end_time, zipped_iterables, executor_weakref, fs])]
/-- keeps the executor alive -/
def executorMap_w3 (n : Nat) : O × O × O × Option O × Option O × Option O → M U O O := fun (self, fn, iterables, timeout', chunksize', buffersize') => do
  let timeout := timeout'.getD W.none
  let chunksize := chunksize'.getD (W.int 1)
  let buffersize := buffersize'.getD W.none
  let b ← (do
    if W.isNone buffersize = false then do
      let b2 ← W.test "isinstance(_, int)" [buffersize]
      return (!b2)
    else do
      return false)
  if b = true then do
    raise (W.exc "TypeError" [(W.s "buffersize must be an integer or None")])
  else do
    let b3 ← (do
      if W.isNone buffersize = false then do
        W.test "_ < _" [buffersize, (W.int 1)]
      else do
        return false)
    if b3 = true then do
      raise (W.exc "ValueError" [(W.s "buffersize must be None or > 0")])
    else do
      let end_time ← (do
        if W.isNone timeout = false then do
          let monotonic ← W.call "time.monotonic()" []
          W.call "_ + _" [timeout, monotonic]
        else do
          return W.none)
      let zipped_iterables ← W.call "zip(*_)" [iterables]
      let b5 ← W.truth buffersize
      let fs ← (do
        if b5 = true then do
          let islice ← W.call "islice(_, _)" [zipped_iterables, buffersize]
          let items ← (do
            over W n islice [] fun (l' : List O) args => do
              let submit ← W.call "_.submit(_, *_)" [self, fn, args]
              return (l' ++ [submit]))
          W.call "collections.deque(_)" [(W.lst items)]
        else do
          let items2 ← (do
            over W n zipped_iterables [] fun (l'2 : List O) args2 => do
              let submit2 ← W.call "_.submit(_, *_)" [self, fn, args2]
              return (l'2 ++ [submit2]))
          return (W.lst items2))
      W.call "_()" [(W.clo "result_iterator" [fn, timeout, buffersize, end_time, zipped_iterables, self, fs])]
/-- takes the newest future first -/
def executorMapResultIterator_w1 (n : Nat) : O × O × O × O × O × O × O → M U O O := fun (fn, timeout, buffersize, end_time, zipped_iterables, executor_weakref, fs) => do
  finallyX (do
    do_ W "_.reverse()" [fs]
    let u3 ← (do
      whileX W (fun (u : Unit) => do
        let b ← W.truth fs
        if b = true then do
          let b2 ← W.truth buffersize
          let u2 ← (do
            if b2 = true then do
              let executor ← W.call "_()" [executor_weakref]
              let b3 ← W.truth executor
              if b3 = true then do
                let args ← W.call "next(_, _)" [zipped_iterables, W.none]
                let b4 ← W.truth args
                if b4 = true then do
                  let submit ← W.call "_.submit(_, *_)" [executor, fn, args]
                  do_ W "_.appendleft(_)" [fs, submit]
                  return ()
                else do
                  return ()
              else do
                return ()
            else do
              return ())
          if W.isNone timeout = true then do
            let popleft ← W.call "_.popleft()" [fs]
            let result_or_cancel ← W.call "_result_or_cancel(_)" [popleft]
            do_ W "yield _" [result_or_cancel]
            return (.inl ())
          else do
            let pop ← W.call "_.pop()" [fs]
            let monotonic ← W.call "time.monotonic()" []
            let val ← W.call "_ - _" [end_time, monotonic]
            let result_or_cancel2 ← W.call "_result_or_cancel(_, _)" [pop, val]
            do_ W "yield _" [result_or_cancel2]
            return (.inl ())
        else do
          return (.inr ())) n ())
    return W.none) (do
    let u5 ← (do
      over W n fs () fun (u4 : Unit) future => do
        do_ W "_.cancel()" [future]
        return ())
    return ())
/-- does not reverse the futures -/
def executorMapResultIterator_w2 (n : Nat) : O × O × O × O × O × O × O → M U O O := fun (fn, timeout, buffersize, end_time, zipped_iterables, executor_weakref, fs) => do
  finallyX (do
    let u3 ← (do
      whileX W (fun (u : Unit) => do
        let b ← W.truth fs
        if b = true then do
          let b2 ← W.truth buffersize
          let u2 ← (do
            if b2 = true then do
              let executor ← W.call "_()" [executor_weakref]
              let b3 ← W.truth executor
              if b3 = true then do
                let args ← W.call "next(_, _)" [zipped_iterables, W.none]
                let b4 ← W.truth args
                if b4 = true then do
                  let submit ← W.call "_.submit(_, *_)" [executor, fn, args]
                  do_ W "_.appendleft(_)" [fs, submit]
                  return ()
                else do
                  return ()
              else do
                return ()
            else do
              return ())
          if W.isNone timeout = true then do
            let pop ← W.call "_.pop()" [fs]
            let result_or_cancel ← W.call "_result_or_cancel(_)" [pop]
            do_ W "yield _" [result_or_cancel]
            return (.inl ())
          else do
            let pop2 ← W.call "_.pop()" [fs]
            let monotonic ← W.call "time.monotonic()" []
            let val ← W.call "_ - _" [end_time, monotonic]
            let result_or_cancel2 ← W.call "_result_or_cancel(_, _)" [pop2, val]
            do_ W "yield _" [result_or_cancel2]
            return (.inl ())
        else do
          return (.inr ())) n ())
    return W.none) (do
    let u5 ← (do
      over W n fs () fun (u4 : Unit) future => do
        do_ W "_.cancel()" [future]
        return ())
    return ())
/-- leaves the futures running when it is closed -/
def executorMapResultIterator_w3 (n : Nat) : O × O × O × O × O × O × O → M U O O := fun (fn, timeout, buffersize, end_time, zipped_iterables, executor_weakref, fs) => do
  finallyX (do
    do_ W "_.reverse()" [fs]
    let u3 ← (do
      whileX W (fun (u : Unit) => do
        let b ← W.truth fs
        if b = true then do
          let b2 ← W.truth buffersize
          let u2 ← (do
            if b2 = true then do
              let executor ← W.call "_()" [executor_weakref]
              let b3 ← W.truth executor
              if b3 = true then do
                let args ← W.call "next(_, _)" [zipped_iterables, W.none]
                let b4 ← W.truth args
                if b4 = true then do
                  let submit ← W.call "_.submit(_, *_)" [executor, fn, args]
                  do_ W "_.appendleft(_)" [fs, submit]
                  return ()
                else do
                  return ()
              else do
                return ()
            else do
              return ())
          if W.isNone timeout = true then do
            let pop ← W.call "_.pop()" [fs]
            let result_or_cancel ← W.call "_result_or_cancel(_)" [pop]
            do_ W "yield _" [result_or_cancel]
            return (.inl ())
          else do
            let pop2 ← W.call "_.pop()" [fs]
            let monotonic ← W.call "time.monotonic()" []
            let val ← W.call "_ - _" [end_time, monotonic]
            let result_or_cancel2 ← W.call "_result_or_cancel(_, _)" [pop2, val]
            do_ W "yield _" [result_or_cancel2]
            return (.inl ())
        else do
          return (.inr ())) n ())
    return W.none) (do
    let u5 ← (do
      over W n fs () fun (u4 : Unit) future => do
        return ())
    return ())
/-- gives the result of the newest item before those that are older -/
def executorMapResultIterator_w4 (n : Nat) : O × O × O × O × O × O × O → M U O O := fun (fn, timeout, buffersize, end_time, zipped_iterables, executor_weakref, fs) => do
  finallyX (do
    do_ W "_.reverse()" [fs]
    let u3 ← (do
      whileX W (fun (u : Unit) => do
        let b ← W.truth fs
        if b = true then do
          let b2 ← W.truth buffersize
          let u2 ← (do
            if b2 = true then do
              let executor ← W.call "_()" [executor_weakref]
              let b3 ← W.truth executor
              if b3 = true then do
                let args ← W.call "next(_, _)" [zipped_iterables, W.none]
                let b4 ← W.truth args
                if b4 = true then do
                  let submit ← W.call "_.submit(_, *_)" [executor, fn, args]
                  do_ W "_.append(_)" [fs, submit]
                  return ()
                else do
                  return ()
              else do
                return ()
            else do
              return ())
          if W.isNone timeout = true then do
            let pop ← W.call "_.pop()" [fs]
            let result_or_cancel ← W.call "_result_or_cancel(_)" [pop]
            do_ W "yield _" [result_or_cancel]
            return (.inl ())
          else do
            let pop2 ← W.call "_.pop()" [fs]
            let monotonic ← W.call "time.monotonic()" []
            let val ← W.call "_ - _" [end_time, monotonic]
            let result_or_cancel2 ← W.call "_result_or_cancel(_, _)" [pop2, val]
            do_ W "yield _" [result_or_cancel2]
            return (.inl ())
        else do
          return (.inr ())) n ())
    return W.none) (do
    let u5 ← (do
      over W n fs () fun (u4 : Unit) future => do
        do_ W "_.cancel()" [future]
        return ())
    return ())
/-- gives the executor -/
def executorShutdown_w1 : O × Option O × Option O → M U O O := fun (self, wait', cancel_futures') => do
  let wait := wait'.getD (W.bool true)
  let cancel_futures := cancel_futures'.getD (W.bool false)
  return self
/-- gives None -/
def executorEnter_w1 : O → M U O O := fun self => do
  return W.none
/-- does not wait -/
def executorExit_w1 : O × O × O × O → M U O O := fun (self, exc_type, exc_val, exc_tb) => do
  do_ W "_.shutdown(wait=_)" [self, (W.bool false)]
  return (W.bool false)
/-- drops the exception -/
def executorExit_w2 : O × O × O × O → M U O O := fun (self, exc_type, exc_val, exc_tb) => do
  do_ W "_.shutdown(wait=_)" [self, (W.bool true)]
  return (W.bool true)
end
end PyLean.CoreLibs.FutMod
