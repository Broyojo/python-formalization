import PyLean.TextLibs.Sh.Mutant
import PyLean.CoreLibs.SelectMod.Tape0
import PyLean.CoreLibs.SelectMod.PollsSpec
import PyLean.CoreLibs.SelectMod.PollsWrongDefs

/-! Wrong functions: none of them fulfils the statement of the function that it is named after. -/

set_option maxRecDepth 20000

namespace PyLean.CoreLibs.SelectMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.EmailMod
open PyLean.CoreLibs.Cli (cs)

/-- A `_PollLikeSelector.__init__` that does not call the base class -/
theorem pollInit_wrong1 : Refuted (pollInit_only sW) (pollInit_w1 sW) :=
  bad (pollInit_only sW), (ob 4), { tape := [ok (ob 5), ok (ob 5), ok (ob 4)] }
/-- A `_PollLikeSelector.__init__` that stores the class -/
theorem pollInit_wrong2 : Refuted (pollInit_only sW) (pollInit_w2 sW) :=
  bad (pollInit_only sW), (ob 4), { tape := [ok (ob 5), ok (ob 5), ok (ob 4)] }
/-- A `_PollLikeSelector.__init__` that does not have the step `super().__init__()`, as if it gave None, no or 0 -/
theorem pollInit_wrong3 : Refuted (pollInit_only sW) (pollInit (skip "super().__init__()" sW)) :=
  bad (pollInit_only sW), (ob 4), { tape := [ok (ob 5), ok (ob 5), ok (ob 4)] }
/-- A `_PollLikeSelector.register` that leaves the key there after an error -/
theorem pollRegister_wrong1 : Refuted (pollRegister_only sW) (pollRegister_w1 sW) :=
  bad (pollRegister_only sW), ((ob 2), (ob 2), (.int 1), (some (.at 0 []))), { tape := [ok (ob 1), ok (.int 3), err "OSError" 2, ok (ob 0)] }
/-- A `_PollLikeSelector.register` that takes it out only after an OSError -/
theorem pollRegister_wrong2 : Refuted (pollRegister_only sW) (pollRegister_w2 sW) :=
  bad (pollRegister_only sW), ((ob 0), (ob 1), (.int 2), (some (ob 2))), { tape := [ok (ob 0), ok (.int 4), err "ValueError" 1, ok (ob 5)] }
/-- A `_PollLikeSelector.register` that watches for the two events exchanged -/
theorem pollRegister_wrong3 : Refuted (pollRegister_only sW) (pollRegister_w3 sW) :=
  bad (pollRegister_only sW), ((ob 0), (ob 4), (.int 2), (some (ob 5))), { tape := [ok (ob 0), err "OSError" 2] }
/-- A `_PollLikeSelector.register` that does not have the step `super().register(_, _, _)`, as if it gave None, no or 0 -/
theorem pollRegister_wrong4 : Refuted (pollRegister_only sW) (pollRegister (skip "super().register(_, _, _)" sW)) :=
  bad (pollRegister_only sW), ((ob 5), (ob 2), (.int 4), (some (.at 0 []))), { tape := [err "OSError" 1] }
/-- A `_PollLikeSelector.unregister` that does not tell the lower selector -/
theorem pollUnregister_wrong1 : Refuted (pollUnregister_only sW) (pollUnregister_w1 sW) :=
  bad (pollUnregister_only sW), ((ob 4), (ob 0)), { tape := [ok (ob 2), ok (ob 3), ok (.int 4), ok (ob 3)] }
/-- A `_PollLikeSelector.unregister` that lets an OSError go on, so that a closed file cannot be taken out -/
theorem pollUnregister_wrong2 : Refuted (pollUnregister_only sW) (pollUnregister_w2 sW) :=
  bad (pollUnregister_only sW), ((ob 5), (ob 5)), { tape := [ok (ob 1), err "OSError" 1] }
/-- A `_PollLikeSelector.unregister` that gives the file object to the lower selector -/
theorem pollUnregister_wrong3 : Refuted (pollUnregister_only sW) (pollUnregister_w3 sW) :=
  bad (pollUnregister_only sW), ((ob 4), (ob 0)), { tape := [ok (ob 2), ok (ob 3), ok (.int 4), ok (ob 3)] }
/-- A `_PollLikeSelector.unregister` that does not have the step `super().unregister(_)`, as if it gave None, no or 0 -/
theorem pollUnregister_wrong4 : Refuted (pollUnregister_only sW) (pollUnregister (skip "super().unregister(_)" sW)) :=
  bad (pollUnregister_only sW), ((ob 4), (ob 4)), { tape := [err "OSError" 1] }
/-- A `_PollLikeSelector.modify` that does not take it out after an error -/
theorem pollModify_wrong1 : Refuted (pollModify_only sW) (pollModify_w1 sW) :=
  bad (pollModify_only sW), ((ob 5), (ob 2), (.int 0), none), { tape := [ok (ob 3), ok (.int (-1)), ok (ob 1), ok (.int 1), err "KeyError" 2, ok (ob 4)] }
/-- A `_PollLikeSelector.modify` that does not tell the lower selector the new events -/
theorem pollModify_wrong2 : Refuted (pollModify_only sW) (pollModify_w2 sW) :=
  bad (pollModify_only sW), ((ob 5), (ob 4), (.int 0), (some (ob 0))), { tape := [ok (ob 1), ok (.int 3), ok (ob 5), ok (.int 3), ok (ob 5), ok (.int 3), err "KeyError" 0, ok (ob 5)] }
/-- A `_PollLikeSelector.modify` that stores new data only together with new events -/
theorem pollModify_wrong3 : Refuted (pollModify_only sW) (pollModify_w3 sW) :=
  bad (pollModify_only sW), ((ob 5), (ob 1), (.int 2), (some (.at 0 []))), { tape := [ok (ob 4), ok (.int 3), ok (ob 2), ok (.int 2), ok (.at 0 []), yes, ok (ob 4), ok (ob 4), ok (.int 4), ok (ob 5)] }
/-- A `_PollLikeSelector.modify` that gives the old key after a change -/
theorem pollModify_wrong4 : Refuted (pollModify_only sW) (pollModify_w4 sW) :=
  bad (pollModify_only sW), ((ob 5), (ob 1), (.int 2), (some (.at 0 []))), { tape := [ok (ob 4), ok (.int 3), ok (ob 2), ok (.int 2), ok (.at 0 []), yes, ok (ob 4), ok (ob 4), ok (.int 4), ok (ob 5)] }
/-- A `_PollLikeSelector.modify` that does not have the step `_ != _`, as if it gave None, no or 0 -/
theorem pollModify_wrong5 : Refuted (pollModify_only sW) (pollModify (skip "_ != _" sW)) :=
  bad (pollModify_only sW), ((ob 3), (ob 5), (.int 3), (some (ob 5))), { tape := [ok (ob 2), ok (.int 4), ok (ob 1), ok (.int 3), ok (.at 0 []), no] }
/-- A `_PollLikeSelector.select` that rounds the time down, and returns too early -/
theorem pollSelect_wrong1 : Refuted (pollSelect_only sW 9) (pollSelect_w1 sW 9) :=
  bad (pollSelect_only sW 9), ((ob 0), (some (.int 5))), { tape := [ok (ob 0), err "ValueError" 1] }
/-- A `_PollLikeSelector.select` that gives the seconds as milliseconds -/
theorem pollSelect_wrong2 : Refuted (pollSelect_only sW 9) (pollSelect_w2 sW 9) :=
  bad (pollSelect_only sW 9), ((ob 5), (some (.int 5))), { tape := [err "OSError" 2] }
/-- A `_PollLikeSelector.select` that gives a hang-up only as a write event -/
theorem pollSelect_wrong3 : Refuted (pollSelect_only sW 9) (pollSelect_w3 sW 9) :=
  bad (pollSelect_only sW 9), ((ob 2), (some (.at 0 []))), { tape := [ok (ob 1), ok (ob 2), ok (ob 4), ok (ob 3), ok (ob 4), item (tupV [(.int 3), (.int 1)]), ok (ob 3), yes, ok (.int 1), ok (.int 2), ok (.int 3), {}] }
/-- A `_PollLikeSelector.select` that takes a number that is not registered for an error -/
theorem pollSelect_wrong4 : Refuted (pollSelect_only sW 9) (pollSelect_w4 sW 9) :=
  bad (pollSelect_only sW 9), ((ob 1), (some (.int 0))), { tape := [ok (ob 1), ok (ob 0), ok (ob 2), ok (ob 4), ok (ob 1), item (tupV [(.int 3), (.int 1)]), ok (.at 0 []), {}] }
/-- A `_PollLikeSelector.select` that does not have the step `_.poll(_)`, as if it gave None, no or 0 -/
theorem pollSelect_wrong5 : Refuted (pollSelect_only sW 9) (pollSelect (skip "_.poll(_)" sW) 9) :=
  bad (pollSelect_only sW 9), ((ob 3), (some (.int 0))), { tape := [ok (ob 5), err "OSError" 2] }
/-- A `EpollSelector.fileno` that gives the selector itself -/
theorem epollFileno_wrong1 : Refuted (epollFileno_only sW) (epollFileno_w1 sW) :=
  bad (epollFileno_only sW), (ob 1), { tape := [ok (ob 3), ok (ob 0)] }
/-- A `EpollSelector.fileno` that asks itself -/
theorem epollFileno_wrong2 : Refuted (epollFileno_only sW) (epollFileno_w2 sW) :=
  bad (epollFileno_only sW), (ob 1), { tape := [ok (ob 3), ok (ob 0)] }
/-- A `EpollSelector.fileno` that does not have the step `_.fileno()`, as if it gave None, no or 0 -/
theorem epollFileno_wrong3 : Refuted (epollFileno_only sW) (epollFileno (skip "_.fileno()" sW)) :=
  bad (epollFileno_only sW), (ob 1), { tape := [ok (ob 3), ok (ob 0)] }
/-- A `EpollSelector.select` that asks for 0 events when nothing is registered, which is an error -/
theorem epollSelect_wrong1 : Refuted (epollSelect_only sW 9) (epollSelect_w1 sW 9) :=
  bad (epollSelect_only sW 9), ((ob 2), (some (.int 0))), { tape := [ok (ob 2), is 0, ok (ob 3), ok (ob 2), ok (ob 2), ok (ob 0), {}] }
/-- A `EpollSelector.select` that waits a second, not for ever, without a timeout -/
theorem epollSelect_wrong2 : Refuted (epollSelect_only sW 9) (epollSelect_w2 sW 9) :=
  bad (epollSelect_only sW 9), ((ob 0), (some (.at 0 []))), { tape := [ok (ob 3), is 3, ok (ob 3), err "OSError" 0] }
/-- A `EpollSelector.select` that gives the milliseconds, as `poll` has them -/
theorem epollSelect_wrong3 : Refuted (epollSelect_only sW 9) (epollSelect_w3 sW 9) :=
  bad (epollSelect_only sW 9), ((ob 5), (some (ob 1))), { tape := [no, ok (ob 5), ok (ob 5), err "OSError" 1] }
/-- A `EpollSelector.select` that exchanges reading and writing -/
theorem epollSelect_wrong4 : Refuted (epollSelect_only sW 9) (epollSelect_w4 sW 9) :=
  bad (epollSelect_only sW 9), ((ob 1), none), { tape := [ok (ob 1), is 0, ok (ob 2), ok (ob 1), ok (ob 0), ok (ob 1), item (tupV [(.int 4), (.int 3)]), ok (ob 5), yes, ok (.int 5), ok (.int 0), ok (ob 3), ok (.int 1), {}] }
/-- A `EpollSelector.select` that does not have the step `len(_)`, as if it gave None, no or 0 -/
theorem epollSelect_wrong5 : Refuted (epollSelect_only sW 9) (epollSelect (skip "len(_)" sW) 9) :=
  bad (epollSelect_only sW 9), ((ob 2), (some (.int 0))), { tape := [ok (ob 3), err "OSError" 2] }
/-- A `EpollSelector.close` that leaves the descriptor of the lower selector open -/
theorem epollClose_wrong1 : Refuted (epollClose_only sW) (epollClose_w1 sW) :=
  bad (epollClose_only sW), (ob 3), { tape := [ok (ob 2), ok (ob 3), ok (ob 0)] }
/-- A `EpollSelector.close` that keeps the keys -/
theorem epollClose_wrong2 : Refuted (epollClose_only sW) (epollClose_w2 sW) :=
  bad (epollClose_only sW), (ob 3), { tape := [ok (ob 2), ok (ob 3), ok (ob 0)] }
/-- A `EpollSelector.close` that does not have the step `_.close()`, as if it gave None, no or 0 -/
theorem epollClose_wrong3 : Refuted (epollClose_only sW) (epollClose (skip "_.close()" sW)) :=
  bad (epollClose_only sW), (ob 3), { tape := [ok (ob 2), ok (ob 3), ok (ob 0)] }
/-- A `DevpollSelector.fileno` that gives the selector itself -/
theorem devpollFileno_wrong1 : Refuted (devpollFileno_only sW) (devpollFileno_w1 sW) :=
  bad (devpollFileno_only sW), (ob 1), { tape := [ok (ob 5), ok (ob 3)] }
/-- A `DevpollSelector.fileno` that asks itself -/
theorem devpollFileno_wrong2 : Refuted (devpollFileno_only sW) (devpollFileno_w2 sW) :=
  bad (devpollFileno_only sW), (ob 1), { tape := [ok (ob 5), ok (ob 3)] }
/-- A `DevpollSelector.fileno` that does not have the step `_.fileno()`, as if it gave None, no or 0 -/
theorem devpollFileno_wrong3 : Refuted (devpollFileno_only sW) (devpollFileno (skip "_.fileno()" sW)) :=
  bad (devpollFileno_only sW), (ob 1), { tape := [ok (ob 5), ok (ob 3)] }
/-- A `DevpollSelector.close` that leaves the descriptor of the lower selector open -/
theorem devpollClose_wrong1 : Refuted (devpollClose_only sW) (devpollClose_w1 sW) :=
  bad (devpollClose_only sW), (ob 2), { tape := [ok (ob 4), ok (ob 3), ok (ob 0)] }
/-- A `DevpollSelector.close` that keeps the keys -/
theorem devpollClose_wrong2 : Refuted (devpollClose_only sW) (devpollClose_w2 sW) :=
  bad (devpollClose_only sW), (ob 2), { tape := [ok (ob 4), ok (ob 3), ok (ob 0)] }
/-- A `DevpollSelector.close` that does not have the step `_.close()`, as if it gave None, no or 0 -/
theorem devpollClose_wrong3 : Refuted (devpollClose_only sW) (devpollClose (skip "_.close()" sW)) :=
  bad (devpollClose_only sW), (ob 2), { tape := [ok (ob 4), ok (ob 3), ok (ob 0)] }
/-- A `KqueueSelector.__init__` that begins with one event -/
theorem queueInit_wrong1 : Refuted (queueInit_only sW) (queueInit_w1 sW) :=
  bad (queueInit_only sW), (ob 5), { tape := [ok (ob 0), ok (ob 5), ok (ob 3), ok (ob 3)] }
/-- A `KqueueSelector.__init__` that does not call the base class -/
theorem queueInit_wrong2 : Refuted (queueInit_only sW) (queueInit_w2 sW) :=
  bad (queueInit_only sW), (ob 2), { tape := [err "OSError" 0] }
/-- A `KqueueSelector.__init__` that does not have the step `super().__init__()`, as if it gave None, no or 0 -/
theorem queueInit_wrong3 : Refuted (queueInit_only sW) (queueInit (skip "super().__init__()" sW)) :=
  bad (queueInit_only sW), (ob 2), { tape := [err "OSError" 0] }
/-- A `KqueueSelector.fileno` that gives the selector itself -/
theorem queueFileno_wrong1 : Refuted (queueFileno_only sW) (queueFileno_w1 sW) :=
  bad (queueFileno_only sW), (ob 3), { tape := [ok (ob 0), ok (ob 5)] }
/-- A `KqueueSelector.fileno` that asks itself -/
theorem queueFileno_wrong2 : Refuted (queueFileno_only sW) (queueFileno_w2 sW) :=
  bad (queueFileno_only sW), (ob 3), { tape := [ok (ob 0), ok (ob 5)] }
/-- A `KqueueSelector.fileno` that does not have the step `_.fileno()`, as if it gave None, no or 0 -/
theorem queueFileno_wrong3 : Refuted (queueFileno_only sW) (queueFileno (skip "_.fileno()" sW)) :=
  bad (queueFileno_only sW), (ob 3), { tape := [ok (ob 0), ok (ob 5)] }
/-- A `KqueueSelector.register` that leaves the key there after an error -/
theorem queueRegister_wrong1 : Refuted (queueRegister_only sW) (queueRegister_w1 sW) :=
  bad (queueRegister_only sW), ((ob 0), (ob 0), (.int 3), (some (ob 2))), { tape := [ok (ob 2), err "OSError" 0, ok (ob 1)] }
/-- A `KqueueSelector.register` that does not count the events -/
theorem queueRegister_wrong2 : Refuted (queueRegister_only sW) (queueRegister_w2 sW) :=
  bad (queueRegister_only sW), ((ob 3), (ob 1), (.int 2), (some (.at 0 []))), { tape := [ok (ob 2), ok (.int 3), ok (ob 4), ok (ob 4), ok (ob 5), ok (.int 2), ok (ob 5)] }
/-- A `KqueueSelector.register` that adds the read filter for both -/
theorem queueRegister_wrong3 : Refuted (queueRegister_only sW) (queueRegister_w3 sW) :=
  bad (queueRegister_only sW), ((ob 3), (ob 1), (.int 2), (some (.at 0 []))), { tape := [ok (ob 2), ok (.int 3), ok (ob 4), ok (ob 4), ok (ob 5), ok (.int 2), ok (ob 5)] }
/-- A `KqueueSelector.register` that does not have the step `super().register(_, _, _)`, as if it gave None, no or 0 -/
theorem queueRegister_wrong4 : Refuted (queueRegister_only sW) (queueRegister (skip "super().register(_, _, _)" sW)) :=
  bad (queueRegister_only sW), ((ob 5), (ob 0), (.int 0), (some (.at 0 []))), { tape := [ok (ob 3)] }
/-- A `KqueueSelector.unregister` that leaves the write filter there -/
theorem queueUnregister_wrong1 : Refuted (queueUnregister_only sW) (queueUnregister_w1 sW) :=
  bad (queueUnregister_only sW), ((ob 1), (ob 1)), { tape := [ok (ob 5), ok (.int 4), ok (.int 5)] }
/-- A `KqueueSelector.unregister` that lets an OSError go on, so that a closed file cannot be taken out -/
theorem queueUnregister_wrong2 : Refuted (queueUnregister_only sW) (queueUnregister_w2 sW) :=
  bad (queueUnregister_only sW), ((ob 1), (ob 2)), { tape := [ok (ob 3), ok (.int 1), ok (.int 3), ok (ob 2), ok (.int 0), ok (ob 1), err "OSError" 2, ok (.int 1)] }
/-- A `KqueueSelector.unregister` that does not count down -/
theorem queueUnregister_wrong3 : Refuted (queueUnregister_only sW) (queueUnregister_w3 sW) :=
  bad (queueUnregister_only sW), ((ob 2), (ob 4)), { tape := [ok (ob 0), ok (.int 1), ok (.int 0), ok (ob 5), ok (.int 2), err "OSError" 2] }
/-- A `KqueueSelector.unregister` that does not have the step `super().unregister(_)`, as if it gave None, no or 0 -/
theorem queueUnregister_wrong4 : Refuted (queueUnregister_only sW) (queueUnregister (skip "super().unregister(_)" sW)) :=
  bad (queueUnregister_only sW), ((ob 1), (ob 1)), { tape := [ok (ob 5), ok (.int 4), ok (.int 5)] }
/-- A `KqueueSelector.select` that asks for 0 events when nothing is registered, so that the timeout is ignored -/
theorem queueSelect_wrong1 : Refuted (queueSelect_only sW 9) (queueSelect_w1 sW 9) :=
  bad (queueSelect_only sW 9), ((ob 5), none), { tape := [ok (.int 0), ok (ob 1), err "OSError" 1] }
/-- A `KqueueSelector.select` that exchanges reading and writing -/
theorem queueSelect_wrong2 : Refuted (queueSelect_only sW 9) (queueSelect_w2 sW 9) :=
  bad (queueSelect_only sW 9), ((ob 4), none), { tape := [ok (.int 1), ok (ob 4), ok (ob 3), ok (ob 4), ok (ob 2), ok (ob 3), item (ob 5), ok (.int (-1)), ok (.int (-1)), ok (ob 0), yes, ok (.at 1 [1]), ok (.at 1 [0]), ok (.int 5), ok (.int 2), {}] }
/-- A `KqueueSelector.select` that passes a negative timeout on -/
theorem queueSelect_wrong3 : Refuted (queueSelect_only sW 9) (queueSelect_w3 sW 9) :=
  bad (queueSelect_only sW 9), ((ob 1), (some (.int (-1)))), { tape := [err "OSError" 1] }
/-- A `KqueueSelector.select` that does not have the step `_.control(_, _, _)`, as if it gave None, no or 0 -/
theorem queueSelect_wrong4 : Refuted (queueSelect_only sW 9) (queueSelect (skip "_.control(_, _, _)" sW) 9) :=
  bad (queueSelect_only sW 9), ((ob 5), none), { tape := [ok (.int 0), ok (ob 1), err "OSError" 1] }
/-- A `KqueueSelector.close` that leaves the descriptor of the queue open -/
theorem queueClose_wrong1 : Refuted (queueClose_only sW) (queueClose_w1 sW) :=
  bad (queueClose_only sW), (ob 4), { tape := [ok (ob 2), ok (ob 1), ok (ob 2)] }
/-- A `KqueueSelector.close` that keeps the keys -/
theorem queueClose_wrong2 : Refuted (queueClose_only sW) (queueClose_w2 sW) :=
  bad (queueClose_only sW), (ob 4), { tape := [ok (ob 2), ok (ob 1), ok (ob 2)] }
/-- A `KqueueSelector.close` that does not have the step `_.close()`, as if it gave None, no or 0 -/
theorem queueClose_wrong3 : Refuted (queueClose_only sW) (queueClose (skip "_.close()" sW)) :=
  bad (queueClose_only sW), (ob 4), { tape := [ok (ob 2), ok (ob 1), ok (ob 2)] }
/-- A `_can_use` that only looks whether the name is there -/
theorem canUse_wrong1 : Refuted (canUse_only sW) (canUse_w1 sW) :=
  bad (canUse_only sW), (ob 5), { tape := [ok (ob 3), ok (ob 3), yes, ok (ob 1)] }
/-- A `_can_use` that closes a poll object, which has no `close` -/
theorem canUse_wrong2 : Refuted (canUse_only sW) (canUse_w2 sW) :=
  bad (canUse_only sW), (ob 5), { tape := [ok (ob 3), ok (ob 3), yes, ok (ob 1)] }
/-- A `_can_use` that leaves the new descriptor open -/
theorem canUse_wrong3 : Refuted (canUse_only sW) (canUse_w3 sW) :=
  bad (canUse_only sW), (ob 0), { tape := [ok (ob 4), ok (ob 2), no, ok (ob 1)] }
/-- A `_can_use` that lets an OSError go on -/
theorem canUse_wrong4 : Refuted (canUse_only sW) (canUse_w4 sW) :=
  bad (canUse_only sW), (ob 1), { tape := [ok (ob 2), err "OSError" 0] }
/-- A `_can_use` that does not have the step `getattr(_, _, _)`, as if it gave None, no or 0 -/
theorem canUse_wrong5 : Refuted (canUse_only sW) (canUse (skip "getattr(_, _, _)" sW)) :=
  bad (canUse_only sW), (ob 1), { tape := [ok (.at 0 [])] }
/-- A `DefaultSelector` that takes `poll` before `epoll` -/
theorem chooseDefault_wrong1 : Refuted (chooseDefault_only sW) (chooseDefault_w1 sW) :=
  bad (chooseDefault_only sW), (), { tape := [ok (.at 1 [0]), ok (.at 1 [1])] }
/-- A `DefaultSelector` that takes the last one that can be used for nothing, and `select` always -/
theorem chooseDefault_wrong2 : Refuted (chooseDefault_only sW) (chooseDefault_w2 sW) :=
  bad (chooseDefault_only sW), (), { tape := [ok (.at 1 [0]), ok (.at 1 [0]), ok (.at 1 [0]), ok (.at 1 [1])] }
/-- A `DefaultSelector` that does not ask for `kqueue` -/
theorem chooseDefault_wrong3 : Refuted (chooseDefault_only sW) (chooseDefault_w3 sW) :=
  bad (chooseDefault_only sW), (), { tape := [ok (.at 1 [1])] }
/-- A `DefaultSelector` that does not have the step `_can_use(_)`, as if it gave None, no or 0 -/
theorem chooseDefault_wrong4 : Refuted (chooseDefault_only sW) (chooseDefault (skip "_can_use(_)" sW)) :=
  bad (chooseDefault_only sW), (), { tape := [ok (.at 1 [1])] }
end PyLean.CoreLibs.SelectMod
