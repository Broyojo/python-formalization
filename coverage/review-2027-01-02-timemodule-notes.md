# Review of Modules/timemodule.c (Tmc, Tmk): 46 rows, 44 FAITHFUL, 2 HOLLOW

## HOLLOW (one sentence of time-clock-ids; the Lean law is right)
- time_clock_settime, time_clock_settime_ns: "what PyArg_ParseTuple() says of wrong arguments names clock_settime() for both".
  Seen on 3.15.2: clock_settime_ns("x", 5) and clock_settime("x", 5) are TypeError "'str' object cannot be interpreted as an
  integer"; (2**31, 5) is OverflowError "signed integer is greater than maximum"; (None, 1) and (1.0, 5) likewise name no function.
  Only a wrong NUMBER of arguments names it: "clock_settime() takes exactly 2 arguments (1 given)".
  Mend: "what PyArg_ParseTuple() says of a wrong number of arguments names clock_settime() for both".
  corelibs_tmc_check.py tests (1,) with its text and the time "x" without a text, and no wrong clk_id, so it does not show this.

## Sentences that could be closer (notes, not counted)
- time-struct-time: "A year below -2147481748 is the OverflowError 'year out of range'" holds for an int of C; below -2**31
  PyArg_ParseTuple() comes first: OverflowError "signed integer is less than minimum" (-10**10).
- time-struct-time: the TypeError for 8 or 10 items ("asctime(): illegal time tuple argument") is only in the formats of the laws.
- time-sleep: "A number below 0 is the ValueError" holds after the conversion; sleep(-1e30), sleep(-inf) and sleep(-9223372037)
  are OverflowError "timestamp out of range for C PyTime_t".
- time-sleep: "After EINTR the signal handlers run": PyErr_CheckSignals() runs them in the main thread only.
- time-clock-ids: clock_getres() takes its number with "i", so "x" and 2**31 have other texts than for clock_gettime(); in the law only.
- bugs/corelibs-sleep-largest-time.yaml: in step with the law (wrap in pysleep and PauseSays; line 2246, main 2336 today).
  "for the clock is above 0" is a little off: TIMEOUT_MAX is 9223372036.0, so the clock has to be above 0.8547 s.

## Stand-ins
- Each may answer what the real function never does; the frame says so. The one real hypothesis, localtime() with a day of the
  week 0..6 and a month 0..11, is named and true of glibc.
- In corelibs_tmk_shim.c the parsing is a stand-in (said in the entry); the texts of the parser come from the check file only.
- get_zone: the law gives the bytes up to the first NUL; the padding of strncpy() and the missing NUL at n bytes are not in it.
  init_timezone() writes janname[9] itself, so nothing is lost.

## Exclusions of this file: all five right
- timegm (549): HAVE_TIMEGM is 1 in the build. _PyTime_GetThreadTimeWithInfo (1464 Windows, 1503 AIX, 1527 Solaris): not compiled.
- time_module_traverse (2173): one Py_VISIT, by the policy for GC.
- tmtotuple() is modelled (law `tuple`) and named in pyFns, but has no row in the tsv.

## Possible CPython bugs
- Only the recorded one. clock_settime_ns() names clock_settime() in its error: cosmetic.

## Not checked
- No lean, lake or difftest run; proofs and Wrong.lean were only searched for sorry/axiom/native_decide (none) and counted.
- clock_settime() with the right to set a clock, a thread number that is no thread, and failures of memory were not run.
- The issue search of the bug record was not repeated.
