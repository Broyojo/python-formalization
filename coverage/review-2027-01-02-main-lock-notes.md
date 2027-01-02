# main.c (18 rows) and lock.c (5 rows): 23 FAITHFUL, 0 HOLLOW

Judged by reading; small runs of python3 3.15.2 on the pod for main.c. No build, audit or difftest was run.

## The two rows of lock.c that were HOLLOW are mended
- `_PyRawMutex_LockSlow`: nexts[me] is written in the state that the world sees at the exchange, again at each retry. A store after the exchange fails (rawLock_wrong5). The shim tells next at the exchange. semaWait has its time -1.
- `_PyOnceFlag_CallOnceSlow`: `.once arg`, with arg free in the law; fn(NULL) fails (once_wrong5). The sentence says fn(arg).

## The law for the threads
- New conjunct `called`: a `wake` that frees the lot and leaves the last thread `called` breaks it at once, as there is no lot then. Strong enough for that gap.
- It is a law about states, so a parking lot with no wake step at all still satisfies it: the unparking thread stays at uwake. "is going to wake it" means a place, not that it happens. One sentence would do.
- "Has the lock" is now a right that `pass` moves between two threads that are in no call. The holder before counts as idle and can lock again, and waits. `one` and `word` keep their meaning: one right, and the byte is locked just when somebody has it.
- Missing limit: an unlock by a third thread while the lock was handed over to a thread that still sleeps. `pass` needs the holder at done 1, so this is not in the system, and "two unlocks at once" does not name it. lock.c:129-131 speaks of this case: the sleeper then gets PY_LOCK_ACQUIRED for a free byte, and `word` would be false. Rare, as the release comes without any agreement with the sleeper; lock-mutex still covers each call.
- Tie: lock_places and unlock_places are still part of the registered proposition.

## main.c
- pymain_run_python() is free in the laws (any exit code from 0, may set the flag), and the entry says so. No law leans on what it does. Not said: it may also not return (os._exit(), a fatal error).
- Mrs/Model.lean:56 (comment of Env.exits) is wrong: a KeyboardInterrupt never has an exit code here. _Py_HandleSystemExitAndKeyboardInterrupt() only sets unhandled_keyboard_interrupt and gives 0, so it is printed and the exit code is 1 until exit_sigint(). The entry does not repeat the error, but one sentence on it would help; so would one that SystemExit gives 0 too while inspect (-i) is set.
- That &preconfig and &config are the same ones in all calls is looked at by the shim only.
- Seen on python3: 120 for a flush that raises; signal 2 for KeyboardInterrupt and a subclass; 2 for a wrong option and for -c without a command; header with -i, none with -q, -v -q or -c ""; a path hook that raises: the line on stderr, then 1/0 runs the file (0), SystemExit(9) ends with 9 but with -i runs on, KeyboardInterrupt runs the file and ends by signal 2; no sys.path: RuntimeError, 1; a tuple: SystemError, 1.

## A possible CPython oddity (not a defect of the model)
- `python -i -c "raise KeyboardInterrupt"` and then exit(0) ends by SIGINT, not with 0; so does -i with `raise KeyboardInterrupt` typed and then exit(0). The flag is cleared only at the start of Py_RunMain(). Same lines in main of today (read, not run). May be known or intended; only a few searches on GitHub were made.
- main of today changed pymain_get_importer, pymain_sys_path_add_path0, pymain_set_inspect and pymain_main; nothing to do for 3.15.2.

## Not checked
Build, audit, difftests and check files not run; proofs in Owner.lean and Places.lean read by statement only; the other rows of lock.c only as far as these five need them; Windows and the free-threaded build. readline and a real terminal were read, not run. perror() needs a failing PyOS_setsig() and is read only.
