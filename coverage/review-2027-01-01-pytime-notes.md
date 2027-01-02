# Notes: Python/pytime.c, CoreLibs/Ptm (62 rows: 57 FAITHFUL, 5 HOLLOW)
Each law gives one exact result; no neighbouring rounding mode, clamp off by one or wrong sign passes. Below "run" is a program on 3.15.2.

## HOLLOW
1. _PyLong_AsTime_t (pytime-object), English only. "An object for which PyIndex_Check() is true ... is converted by PyLong_AsLongLong(), and each other object by PyFloat_AsDouble()" stands for all functions of the entry. This one does not ask PyIndex_Check(). Input 1.5: TypeError "'float' object cannot be interpreted as an integer", run with os.utime(f, ns=(1.5, 2)).
   Mend: "_PyLong_AsTime_t(o) does not ask, and calls PyLong_AsLongLong() for each object; a float is its TypeError." The same words in the frame: "PyIndex_Check() is asked first, but not by _PyLong_AsTime_t()".
2. py_get_system_clock, py_get_monotonic_clock, _PyTime_localtime, _PyTime_gmtime. `World.fromErrno : St S -> St S` has no class. Input: clock_gettime(), clock_getres() (monotonic), localtime_r() or gmtime_r() fails. Wrong function that passes: PyErr_SetFromErrno(PyExc_ValueError). The English says OSError, the laws do not; only the shim looks at the class (abort()).
   Mend: fromErrno takes the class (a small type with OSError and another, or a String), the laws say OSError, one wrong function for each of the four. The wrappers (PyTime_Time, PyTime_Monotonic, ...WithInfo, PyTime_PerfCounter) get it by the same change; they do not call it themselves and are FAITHFUL here.

## Words to mend (not HOLLOW)
- pytime-object: "After a failure the numerator is 0, and *sec is -1 for an int and as it was for a float." True only for a failure of the conversion, as the entry defines it, and for NaN. For 1e300 or inf the result is -1 too and the numerator is NOT written (pytime-double says so, and the law). Say "after a failed conversion or a NaN the numerator is 0; out of range, a float leaves both as they were".
- pytime-object: for pytime_from_object, *tp after a TypeError or NaN is as it was, and 0 only for a double out of range. The law has it, the English names the int only.
- pytime-arith, notes: "On Linux no fraction is used by the clocks; the functions are those of the clocks of macOS and Windows" is wrong: Modules/timemodule.c:2153 and :2161 set two fractions when the module time is made, and :152-168 (clock()) and :1277-1293 (times()) use them, as fallbacks of time.process_time().
- pytime-arith, notes: "at most 10**9 over 2**32" fits none of the sources: the numerator of mach_timebase_info() is any uint32_t, and the frequency of Windows is 64 bits. With numerator and denominator both near 2**32 the product does not fit. Say "the known fractions".
- pytime-arith: _PyTimeFraction_Resolution also rounds numer and denom to doubles first, which matters above 2**53. The law has it.
- _PyTime_AsTime_t, pytime_as_timeval_struct: the parts for a time_t below 64 bits and for Windows (_PyTime_AsCLong) are left out by the frame ("64-bit Linux"); the entry pytime-divide could name the call of _PyTime_AsCLong().

## Undefined in C
c64 gives `none` there. Two places are left: tv_usec * 1000 (pytime_fromtimeval) and deadline - now (_PyDeadline_Get). Both are named, and the difftest does not run them. I found no third; the divisors are positive and both casts from double are guarded.

## Exclusions
- _PyTime_AsCLong: right, pytime.c:257 opens #ifdef MS_WINDOWS, and its only call (:872) is in one too.
- py_mach_timebase_info: right, in #ifdef __APPLE__ (:1147), and its only call too.

## CPython
Main has rewritten the conversion of objects (as_integer_ratio(), exact products), so the double rounding of 3.15.2 (0.1 s upwards is 10**8 ns) is changed there. No new bug found.

## Difftest
The whole file is compiled and the real conversions run. Limits: the branches for a failure of a clock are run with stand-ins only, which is right; no case for odd k (named).

## Not checked
No build, no audit, no difftest run. Of the proofs only the top theorem (Law for every typed world) and the laws were read. Failing clocks, raise_exc = 0 and _PyTimeFraction_* were read, not run. Of main only the diff was read, in part.
