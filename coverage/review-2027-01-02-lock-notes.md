# Python/lock.c, 34 rows: 32 FAITHFUL, 2 HOLLOW. Judged by reading; nothing was run.

## HOLLOW
1. `_PyRawMutex_LockSlow` (lock-raw-mutex). lock.c:228 stores waiter.next BEFORE the exchange of line 230 makes the waiter visible. Model and law show `next` only in `.semaWait next`, after the exchange; the field `nexts` of the state is never written, though rawUnlock reads it. Wrong function that passes law, difftest and English: exchange first, then `waiter.next = v & ~1`. Input: word 1 (or 1 + 2*h), another thread unlocks between the two. here_wait() of the shim also looks at e->next only at the wait.
   Mend: write `nexts[me] := v.head` in the state before the exchange (or give the exchange the next), let the shim tell it at the exchange, and say "before" in the sentence. Also give semaWait its time -1: the notes claim "without an end", but only an abort() in the shim looks at it.
2. `_PyOnceFlag_CallOnceSlow` (lock-event-once). `fn(arg)` is the call `.once` without an argument; the sentence says "calls fn". fn(NULL) passes. The shim aborts for another arg, but the law does not say it.
   Mend: `.once arg`, with arg a parameter of the function and of the law.

## The thread law
- Steps read against lock.c and parking_lot.c: the same atomic steps. Compare and enqueue are one step: right, since a byte 3 changes only under the lock of the bucket. Leaving by time or signal, FIFO order, has_more_waiters that may be too large, and the callback under the lock of the bucket are right.
- Tie: lock_places and unlock_places are part of the registered proposition: each result of the mirror is where the places lead, in any world. One direction, and only for calls that end; enough, for the places are deterministic (goes_one, not registered).
- Wrong steps tried by hand: an unlock that ignores the bit 2 breaks noneLost and asleep; a park that does not compare breaks asleep and noneLost; an unpark that loses has_more_waiters breaks asleep; a hand over that stores 0 breaks word. Time outs, interrupts and the hand over are inside.
- GAP (not HOLLOW, as it needs a wrong parking lot and not a wrong lock.c): noneLost speaks only of threads in the queue. A `wake` step that frees the lot but leaves the LAST thread `called` for ever, without a hand over, satisfies all five laws. Add: th w = called -> there is u with lot = (u, w), at uclock, ustore or uwake.
- The release of the bucket lock, the post of the semaphore and the waking are one step. That loses no behaviour, as the thread can be slow afterwards, but the entry should say so.
- Left out and named: release by another thread and a second lock by the owner. Both are ordinary for threading.Lock (Condition.wait() does both). lock-mutex covers each call in any environment, so the rows stand; a step that passes the ownership from one thread to another would mend it.

## Smaller notes
- PyMutex_IsLocked: the frame says each atomic operation is a step; here the law has no load.
- Py_FatalError() puts the function's name before the text (PyMutex_Unlock:, _PyRawMutex_UnlockSlow:, unlock_once:); the entries do not say it.
- The addresses given to Park, Unpark and UnparkAll are in no law, and here_park(), here_unpark() and unparkall do not look at them. Each object has one such word, so this is only a missing sentence.
- _PyMutex_IsLocked() is not at pylock.h:82-86, as the entry and the model say; see the end of this file.
- The limit to the GIL build (MAX_SPIN_COUNT 0) is said in frame and notes. Memory order is named in plain words in both frames.
- Possible CPython bugs: none found. main of today has the same lock.c but for the _PySeqLock functions, which are no longer in it, and `#ifdef Py_GIL_DISABLED`.

## Not checked
Build, audit, difftest and corelibs_lkc_check.py were not run; the proofs in Owner.lean and Proofs.lean were not read line by line, only their statements. Windows and the free-threaded build are out of scope.
pylock.h: _PyMutex_IsLocked is at 73-77.
