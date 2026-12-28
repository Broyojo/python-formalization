import PyLean.CoreLibs.NetMod.Base

/-! Lib/http/cookiejar.py, CPython 3.15.2: wrong functions -/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PyLean.CoreLibs.NetMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.EmailMod
open PyLean.CoreLibs.SubprocMod
open PyLean.CoreLibs.Cli (raise finallyX cs)

section
variable {U O : Type} (W : World U O)

/-- A `_debug` that logs only while debug is off -/
def cjDebug_w1 (a : O) : M U O O := do
  let args := a
  let x1 ← W.call "debug" []
  let c2 ← W.truth x1
  if c2 = true then do
    return W.none
  else do
    let r3 ← joined (α := Unit) (do
      let x6 ← W.call "logger" []
      let c7 ← W.truth x6
      if (!c7) = true then do
        let logging ← W.call "import logging" []
        let x8 ← W.call "_.getLogger(_)" [logging, (W.s "http.cookiejar")]
        do_ W "logger = _" [x8]
        return ()
      else do
        return ())
    let x4 ← W.call "logger" []
    let x5 ← W.call "_.debug(*_)" [x4, args]
    return x5

/-- A `_debug` that takes the logger of another name -/
def cjDebug_w2 (a : O) : M U O O := do
  let args := a
  let x1 ← W.call "debug" []
  let c2 ← W.truth x1
  if (!c2) = true then do
    return W.none
  else do
    let r3 ← joined (α := Unit) (do
      let x6 ← W.call "logger" []
      let c7 ← W.truth x6
      if (!c7) = true then do
        let logging ← W.call "import logging" []
        let x8 ← W.call "_.getLogger(_)" [logging, (W.s "cookiejar")]
        do_ W "logger = _" [x8]
        return ()
      else do
        return ())
    let x4 ← W.call "logger" []
    let x5 ← W.call "_.debug(*_)" [x4, args]
    return x5

/-- A `_debug` that has the condition `not debug` the other way round -/
def cjDebug_w3 (a : O) : M U O O := do
  let args := a
  let x1 ← W.call "debug" []
  let c2 ← W.truth x1
  if c2 = true then do
    return W.none
  else do
    let r3 ← joined (α := Unit) (do
      let x6 ← W.call "logger" []
      let c7 ← W.truth x6
      if (!c7) = true then do
        let logging ← W.call "import logging" []
        let x8 ← W.call "_.getLogger(_)" [logging, (W.s "http.cookiejar")]
        do_ W "logger = _" [x8]
        return ()
      else do
        return ())
    let x4 ← W.call "logger" []
    let x5 ← W.call "_.debug(*_)" [x4, args]
    return x5

/-- A `_warn_unhandled_exception` that warns with stacklevel 1 -/
def cjWarn_w1 (a : Unit) : M U O O := do
  let io ← W.call "import io" []
  let warnings ← W.call "import warnings" []
  let traceback ← W.call "import traceback" []
  let x1 ← W.call "_.StringIO()" [io]
  let f := x1
  do_ W "_.print_exc(_, _)" [traceback, W.none, f]
  let x2 ← W.call "_.getvalue()" [f]
  let msg := x2
  let x3 ← W.call "'http.cookiejar bug!\\n%s' % _" [msg]
  do_ W "_.warn(_, stacklevel=_)" [warnings, x3, (W.int 1)]
  return W.none

/-- A `_warn_unhandled_exception` that prints no line of the traceback -/
def cjWarn_w2 (a : Unit) : M U O O := do
  let io ← W.call "import io" []
  let warnings ← W.call "import warnings" []
  let traceback ← W.call "import traceback" []
  let x1 ← W.call "_.StringIO()" [io]
  let f := x1
  do_ W "_.print_exc(_, _)" [traceback, (W.int 0), f]
  let x2 ← W.call "_.getvalue()" [f]
  let msg := x2
  let x3 ← W.call "'http.cookiejar bug!\\n%s' % _" [msg]
  do_ W "_.warn(_, stacklevel=_)" [warnings, x3, (W.int 2)]
  return W.none

/-- A `_warn_unhandled_exception` that does not do `traceback.print_exc(None, f)` -/
def cjWarn_w3 (a : Unit) : M U O O := do
  let io ← W.call "import io" []
  let warnings ← W.call "import warnings" []
  let traceback ← W.call "import traceback" []
  let x1 ← W.call "_.StringIO()" [io]
  let f := x1
  let x2 ← W.call "_.getvalue()" [f]
  let msg := x2
  let x3 ← W.call "'http.cookiejar bug!\\n%s' % _" [msg]
  do_ W "_.warn(_, stacklevel=_)" [warnings, x3, (W.int 2)]
  return W.none

/-- A `_timegm` that takes no hour 24 -/
def cjTimegm_w1 (a : O) : M U O O := do
  let tt := a
  let x1 ← W.call "_[:_]" [tt, (W.int 6)]
  let l2 ← unp W 6 x1
  let year := l2.getD 0 W.none
  let month := l2.getD 1 W.none
  let mday := l2.getD 2 W.none
  let hour := l2.getD 3 W.none
  let min := l2.getD 4 W.none
  let sec := l2.getD 5 W.none
  let b3 ← joined (do
    let c5 ← W.test "_ >= _" [year, (W.glob "EPOCH_YEAR")]
    if c5 = true then do
      let b6 ← joined (do
        let c19 ← W.test "_ <= _" [(W.int 1), month]
        if c19 = true then do
          let c20 ← W.test "_ <= _" [month, (W.int 12)]
          return c20
        else do
          return false)
      if b6 = true then do
        let b7 ← joined (do
          let c17 ← W.test "_ <= _" [(W.int 1), mday]
          if c17 = true then do
            let c18 ← W.test "_ <= _" [mday, (W.int 31)]
            return c18
          else do
            return false)
        if b7 = true then do
          let b8 ← joined (do
            let c15 ← W.test "_ <= _" [(W.int 0), hour]
            if c15 = true then do
              let c16 ← W.test "_ <= _" [hour, (W.int 23)]
              return c16
            else do
              return false)
          if b8 = true then do
            let b9 ← joined (do
              let c13 ← W.test "_ <= _" [(W.int 0), min]
              if c13 = true then do
                let c14 ← W.test "_ <= _" [min, (W.int 59)]
                return c14
              else do
                return false)
            if b9 = true then do
              let b10 ← joined (do
                let c11 ← W.test "_ <= _" [(W.int 0), sec]
                if c11 = true then do
                  let c12 ← W.test "_ <= _" [sec, (W.int 61)]
                  return c12
                else do
                  return false)
              return b10
            else do
              return false
          else do
            return false
        else do
          return false
      else do
        return false
    else do
      return false)
  if b3 = true then do
    let x4 ← W.call "timegm(_)" [tt]
    return x4
  else do
    return W.none

/-- A `_timegm` that takes no leap second -/
def cjTimegm_w2 (a : O) : M U O O := do
  let tt := a
  let x1 ← W.call "_[:_]" [tt, (W.int 6)]
  let l2 ← unp W 6 x1
  let year := l2.getD 0 W.none
  let month := l2.getD 1 W.none
  let mday := l2.getD 2 W.none
  let hour := l2.getD 3 W.none
  let min := l2.getD 4 W.none
  let sec := l2.getD 5 W.none
  let b3 ← joined (do
    let c5 ← W.test "_ >= _" [year, (W.glob "EPOCH_YEAR")]
    if c5 = true then do
      let b6 ← joined (do
        let c19 ← W.test "_ <= _" [(W.int 1), month]
        if c19 = true then do
          let c20 ← W.test "_ <= _" [month, (W.int 12)]
          return c20
        else do
          return false)
      if b6 = true then do
        let b7 ← joined (do
          let c17 ← W.test "_ <= _" [(W.int 1), mday]
          if c17 = true then do
            let c18 ← W.test "_ <= _" [mday, (W.int 31)]
            return c18
          else do
            return false)
        if b7 = true then do
          let b8 ← joined (do
            let c15 ← W.test "_ <= _" [(W.int 0), hour]
            if c15 = true then do
              let c16 ← W.test "_ <= _" [hour, (W.int 24)]
              return c16
            else do
              return false)
          if b8 = true then do
            let b9 ← joined (do
              let c13 ← W.test "_ <= _" [(W.int 0), min]
              if c13 = true then do
                let c14 ← W.test "_ <= _" [min, (W.int 59)]
                return c14
              else do
                return false)
            if b9 = true then do
              let b10 ← joined (do
                let c11 ← W.test "_ <= _" [(W.int 0), sec]
                if c11 = true then do
                  let c12 ← W.test "_ <= _" [sec, (W.int 59)]
                  return c12
                else do
                  return false)
              return b10
            else do
              return false
          else do
            return false
        else do
          return false
      else do
        return false
    else do
      return false)
  if b3 = true then do
    let x4 ← W.call "timegm(_)" [tt]
    return x4
  else do
    return W.none

/-- A `_timegm` that has the condition `year >= EPOCH_YEAR and 1 <= month <= 12 and (1 <= mday <= 31) and (0 <= hour <= 24) and (0 <= min <= 59) and (0 <= sec <= 61)` the other way round -/
def cjTimegm_w3 (a : O) : M U O O := do
  let tt := a
  let x1 ← W.call "_[:_]" [tt, (W.int 6)]
  let l2 ← unp W 6 x1
  let year := l2.getD 0 W.none
  let month := l2.getD 1 W.none
  let mday := l2.getD 2 W.none
  let hour := l2.getD 3 W.none
  let min := l2.getD 4 W.none
  let sec := l2.getD 5 W.none
  let b3 ← joined (do
    let c5 ← W.test "_ >= _" [year, (W.glob "EPOCH_YEAR")]
    if c5 = true then do
      let b6 ← joined (do
        let c19 ← W.test "_ <= _" [(W.int 1), month]
        if c19 = true then do
          let c20 ← W.test "_ <= _" [month, (W.int 12)]
          return c20
        else do
          return false)
      if b6 = true then do
        let b7 ← joined (do
          let c17 ← W.test "_ <= _" [(W.int 1), mday]
          if c17 = true then do
            let c18 ← W.test "_ <= _" [mday, (W.int 31)]
            return c18
          else do
            return false)
        if b7 = true then do
          let b8 ← joined (do
            let c15 ← W.test "_ <= _" [(W.int 0), hour]
            if c15 = true then do
              let c16 ← W.test "_ <= _" [hour, (W.int 24)]
              return c16
            else do
              return false)
          if b8 = true then do
            let b9 ← joined (do
              let c13 ← W.test "_ <= _" [(W.int 0), min]
              if c13 = true then do
                let c14 ← W.test "_ <= _" [min, (W.int 59)]
                return c14
              else do
                return false)
            if b9 = true then do
              let b10 ← joined (do
                let c11 ← W.test "_ <= _" [(W.int 0), sec]
                if c11 = true then do
                  let c12 ← W.test "_ <= _" [sec, (W.int 61)]
                  return c12
                else do
                  return false)
              return b10
            else do
              return false
          else do
            return false
        else do
          return false
      else do
        return false
    else do
      return false)
  if (!b3) = true then do
    let x4 ← W.call "timegm(_)" [tt]
    return x4
  else do
    return W.none

/-- A `time2isoz` that writes the day before the month -/
def time2isoz_w1 (a : Option O) : M U O O := do
  let t := a.getD W.none
  let r1 ← joined (α := O) (do
    if (W.isNone t) = true then do
      let x9 ← W.call "datetime.datetime.now(tz=_)" [(W.glob "datetime.UTC")]
      let dt := x9
      return dt
    else do
      let x10 ← W.call "datetime.datetime.fromtimestamp(_, tz=_)" [t, (W.glob "datetime.UTC")]
      let dt := x10
      return dt)
  let dt := r1
  let x2 ← W.attr "year" dt
  let x3 ← W.attr "day" dt
  let x4 ← W.attr "month" dt
  let x5 ← W.attr "hour" dt
  let x6 ← W.attr "minute" dt
  let x7 ← W.attr "second" dt
  let x8 ← W.call "'%04d-%02d-%02d %02d:%02d:%02dZ' % (_, _, _, _, _, _)" [x2, x3, x4, x5, x6, x7]
  return x8

/-- A `time2isoz` that takes the local time -/
def time2isoz_w2 (a : Option O) : M U O O := do
  let t := a.getD W.none
  let r1 ← joined (α := O) (do
    if (W.isNone t) = true then do
      let x9 ← W.call "datetime.datetime.now(tz=_)" [(W.glob "datetime.UTC")]
      let dt := x9
      return dt
    else do
      let x10 ← W.call "datetime.datetime.fromtimestamp(_)" [t]
      let dt := x10
      return dt)
  let dt := r1
  let x2 ← W.attr "year" dt
  let x3 ← W.attr "month" dt
  let x4 ← W.attr "day" dt
  let x5 ← W.attr "hour" dt
  let x6 ← W.attr "minute" dt
  let x7 ← W.attr "second" dt
  let x8 ← W.call "'%04d-%02d-%02d %02d:%02d:%02dZ' % (_, _, _, _, _, _)" [x2, x3, x4, x5, x6, x7]
  return x8

/-- A `time2isoz` that has the condition `t is None` the other way round -/
def time2isoz_w3 (a : Option O) : M U O O := do
  let t := a.getD W.none
  let r1 ← joined (α := O) (do
    if (!(W.isNone t)) = true then do
      let x9 ← W.call "datetime.datetime.now(tz=_)" [(W.glob "datetime.UTC")]
      let dt := x9
      return dt
    else do
      let x10 ← W.call "datetime.datetime.fromtimestamp(_, tz=_)" [t, (W.glob "datetime.UTC")]
      let dt := x10
      return dt)
  let dt := r1
  let x2 ← W.attr "year" dt
  let x3 ← W.attr "month" dt
  let x4 ← W.attr "day" dt
  let x5 ← W.attr "hour" dt
  let x6 ← W.attr "minute" dt
  let x7 ← W.attr "second" dt
  let x8 ← W.call "'%04d-%02d-%02d %02d:%02d:%02dZ' % (_, _, _, _, _, _)" [x2, x3, x4, x5, x6, x7]
  return x8

/-- A `time2netscape` that takes the name of the next month -/
def time2netscape_w1 (a : Option O) : M U O O := do
  let t := a.getD W.none
  let r1 ← joined (α := O) (do
    if (W.isNone t) = true then do
      let x12 ← W.call "datetime.datetime.now(tz=_)" [(W.glob "datetime.UTC")]
      let dt := x12
      return dt
    else do
      let x13 ← W.call "datetime.datetime.fromtimestamp(_, tz=_)" [t, (W.glob "datetime.UTC")]
      let dt := x13
      return dt)
  let dt := r1
  let x2 ← W.call "_.weekday()" [dt]
  let x3 ← W.call "_[_]" [(W.glob "DAYS"), x2]
  let x4 ← W.attr "day" dt
  let x5 ← W.attr "month" dt
  let x6 ← W.call "_[_]" [(W.glob "MONTHS"), x5]
  let x7 ← W.attr "year" dt
  let x8 ← W.attr "hour" dt
  let x9 ← W.attr "minute" dt
  let x10 ← W.attr "second" dt
  let x11 ← W.call "'%s, %02d-%s-%04d %02d:%02d:%02d GMT' % (_, _, _, _, _, _, _)" [x3, x4, x6, x7, x8, x9, x10]
  return x11

/-- A `time2netscape` that takes 0 as the present time -/
def time2netscape_w2 (a : Option O) : M U O O := do
  let t := a.getD W.none
  let r1 ← joined (α := O) (do
    let c13 ← W.truth t
    if (!c13) = true then do
      let x14 ← W.call "datetime.datetime.now(tz=_)" [(W.glob "datetime.UTC")]
      let dt := x14
      return dt
    else do
      let x15 ← W.call "datetime.datetime.fromtimestamp(_, tz=_)" [t, (W.glob "datetime.UTC")]
      let dt := x15
      return dt)
  let dt := r1
  let x2 ← W.call "_.weekday()" [dt]
  let x3 ← W.call "_[_]" [(W.glob "DAYS"), x2]
  let x4 ← W.attr "day" dt
  let x5 ← W.attr "month" dt
  let x6 ← W.call "_ - _" [x5, (W.int 1)]
  let x7 ← W.call "_[_]" [(W.glob "MONTHS"), x6]
  let x8 ← W.attr "year" dt
  let x9 ← W.attr "hour" dt
  let x10 ← W.attr "minute" dt
  let x11 ← W.attr "second" dt
  let x12 ← W.call "'%s, %02d-%s-%04d %02d:%02d:%02d GMT' % (_, _, _, _, _, _, _)" [x3, x4, x7, x8, x9, x10, x11]
  return x12

/-- A `time2netscape` that has the condition `t is None` the other way round -/
def time2netscape_w3 (a : Option O) : M U O O := do
  let t := a.getD W.none
  let r1 ← joined (α := O) (do
    if (!(W.isNone t)) = true then do
      let x13 ← W.call "datetime.datetime.now(tz=_)" [(W.glob "datetime.UTC")]
      let dt := x13
      return dt
    else do
      let x14 ← W.call "datetime.datetime.fromtimestamp(_, tz=_)" [t, (W.glob "datetime.UTC")]
      let dt := x14
      return dt)
  let dt := r1
  let x2 ← W.call "_.weekday()" [dt]
  let x3 ← W.call "_[_]" [(W.glob "DAYS"), x2]
  let x4 ← W.attr "day" dt
  let x5 ← W.attr "month" dt
  let x6 ← W.call "_ - _" [x5, (W.int 1)]
  let x7 ← W.call "_[_]" [(W.glob "MONTHS"), x6]
  let x8 ← W.attr "year" dt
  let x9 ← W.attr "hour" dt
  let x10 ← W.attr "minute" dt
  let x11 ← W.attr "second" dt
  let x12 ← W.call "'%s, %02d-%s-%04d %02d:%02d:%02d GMT' % (_, _, _, _, _, _, _)" [x3, x4, x7, x8, x9, x10, x11]
  return x12

/-- A `offset_from_tz_string` that counts a minute as 6 seconds -/
def offsetFromTz_w1 (a : O) : M U O O := do
  let tz := a
  let offset := W.none
  let r1 ← joined (α := O) (do
    let c2 ← W.test "_ in _" [tz, (W.glob "UTC_ZONES")]
    if c2 = true then do
      let offset := (W.int 0)
      return offset
    else do
      let x3 ← W.call "TIMEZONE_RE.search(_)" [tz]
      let m := x3
      let r4 ← joined (α := O) (do
        let c5 ← W.truth m
        if c5 = true then do
          let x6 ← W.call "_.group(_)" [m, (W.int 2)]
          let x7 ← W.call "int(_)" [x6]
          let x8 ← W.call "_ * _" [(W.int 3600), x7]
          let offset := x8
          let r9 ← joined (α := O) (do
            let x14 ← W.call "_.group(_)" [m, (W.int 3)]
            let c15 ← W.truth x14
            if c15 = true then do
              let x16 ← W.call "_.group(_)" [m, (W.int 3)]
              let x17 ← W.call "int(_)" [x16]
              let x18 ← W.call "_ * _" [(W.int 6), x17]
              let x19 ← W.call "_ + _" [offset, x18]
              let offset := x19
              return offset
            else do
              return offset)
          let offset := r9
          let r10 ← joined (α := O) (do
            let x12 ← W.call "_.group(_)" [m, (W.int 1)]
            let c11 ← W.test "_ == _" [x12, (W.s "-")]
            if c11 = true then do
              let x13 ← W.call "-_" [offset]
              let offset := x13
              return offset
            else do
              return offset)
          let offset := r10
          return offset
        else do
          return offset)
      let offset := r4
      return offset)
  let offset := r1
  return offset

/-- A `offset_from_tz_string` that turns the sign for '+' -/
def offsetFromTz_w2 (a : O) : M U O O := do
  let tz := a
  let offset := W.none
  let r1 ← joined (α := O) (do
    let c2 ← W.test "_ in _" [tz, (W.glob "UTC_ZONES")]
    if c2 = true then do
      let offset := (W.int 0)
      return offset
    else do
      let x3 ← W.call "TIMEZONE_RE.search(_)" [tz]
      let m := x3
      let r4 ← joined (α := O) (do
        let c5 ← W.truth m
        if c5 = true then do
          let x6 ← W.call "_.group(_)" [m, (W.int 2)]
          let x7 ← W.call "int(_)" [x6]
          let x8 ← W.call "_ * _" [(W.int 3600), x7]
          let offset := x8
          let r9 ← joined (α := O) (do
            let x14 ← W.call "_.group(_)" [m, (W.int 3)]
            let c15 ← W.truth x14
            if c15 = true then do
              let x16 ← W.call "_.group(_)" [m, (W.int 3)]
              let x17 ← W.call "int(_)" [x16]
              let x18 ← W.call "_ * _" [(W.int 60), x17]
              let x19 ← W.call "_ + _" [offset, x18]
              let offset := x19
              return offset
            else do
              return offset)
          let offset := r9
          let r10 ← joined (α := O) (do
            let x12 ← W.call "_.group(_)" [m, (W.int 1)]
            let c11 ← W.test "_ == _" [x12, (W.s "+")]
            if c11 = true then do
              let x13 ← W.call "-_" [offset]
              let offset := x13
              return offset
            else do
              return offset)
          let offset := r10
          return offset
        else do
          return offset)
      let offset := r4
      return offset)
  let offset := r1
  return offset

/-- A `offset_from_tz_string` that has the condition `tz in UTC_ZONES` the other way round -/
def offsetFromTz_w3 (a : O) : M U O O := do
  let tz := a
  let offset := W.none
  let r1 ← joined (α := O) (do
    let c2 ← W.test "_ in _" [tz, (W.glob "UTC_ZONES")]
    if (!c2) = true then do
      let offset := (W.int 0)
      return offset
    else do
      let x3 ← W.call "TIMEZONE_RE.search(_)" [tz]
      let m := x3
      let r4 ← joined (α := O) (do
        let c5 ← W.truth m
        if c5 = true then do
          let x6 ← W.call "_.group(_)" [m, (W.int 2)]
          let x7 ← W.call "int(_)" [x6]
          let x8 ← W.call "_ * _" [(W.int 3600), x7]
          let offset := x8
          let r9 ← joined (α := O) (do
            let x14 ← W.call "_.group(_)" [m, (W.int 3)]
            let c15 ← W.truth x14
            if c15 = true then do
              let x16 ← W.call "_.group(_)" [m, (W.int 3)]
              let x17 ← W.call "int(_)" [x16]
              let x18 ← W.call "_ * _" [(W.int 60), x17]
              let x19 ← W.call "_ + _" [offset, x18]
              let offset := x19
              return offset
            else do
              return offset)
          let offset := r9
          let r10 ← joined (α := O) (do
            let x12 ← W.call "_.group(_)" [m, (W.int 1)]
            let c11 ← W.test "_ == _" [x12, (W.s "-")]
            if c11 = true then do
              let x13 ← W.call "-_" [offset]
              let offset := x13
              return offset
            else do
              return offset)
          let offset := r10
          return offset
        else do
          return offset)
      let offset := r4
      return offset)
  let offset := r1
  return offset

/-- A `_str2time` that moves the century at a difference of 50 too -/
def str2time_w1 (a : O × O × O × O × O × O × O) : M U O O := do
  let day := a.1
  let mon := a.2.1
  let yr := a.2.2.1
  let hr := a.2.2.2.1
  let min := a.2.2.2.2.1
  let sec := a.2.2.2.2.2.1
  let tz := a.2.2.2.2.2.2
  let x1 ← W.call "int(_)" [yr]
  let yr := x1
  let c2 ← W.test "_ > _" [yr, (W.glob "datetime.MAXYEAR")]
  if c2 = true then do
    return W.none
  else do
    let r3 ← joined (α := O ⊕ O) (do
      catchX (do
        let x38 ← W.call "_.lower()" [mon]
        let x39 ← W.call "MONTHS_LOWER.index(_)" [x38]
        let x40 ← W.call "_ + _" [x39, (W.int 1)]
        let mon := x40
        return (.inl mon)) fun e37 => do
        if (W.isExc "ValueError" e37) = true then do
          let r41 ← joined (α := O ⊕ O) (do
            catchX (do
              let x48 ← W.call "int(_)" [mon]
              let imon := x48
              return (.inl imon)) fun e47 => do
              if (W.isExc "ValueError" e47) = true then do
                return (.inr W.none)
              else do
                raise e47)
          sumE r41 (fun v42 => do
            let imon := v42
            let b44 ← joined (do
              let c45 ← W.test "_ <= _" [(W.int 1), imon]
              if c45 = true then do
                let c46 ← W.test "_ <= _" [imon, (W.int 12)]
                return c46
              else do
                return false)
            if b44 = true then do
              let mon := imon
              return (.inl mon)
            else do
              return (.inr W.none)) fun v43 => do
            return (.inr v43)
        else do
          raise e37)
    sumE r3 (fun v4 => do
      let mon := v4
      let r6 ← joined (α := O) (do
        if (W.isNone hr) = true then do
          let hr := (W.int 0)
          return hr
        else do
          return hr)
      let hr := r6
      let r7 ← joined (α := O) (do
        if (W.isNone min) = true then do
          let min := (W.int 0)
          return min
        else do
          return min)
      let min := r7
      let r8 ← joined (α := O) (do
        if (W.isNone sec) = true then do
          let sec := (W.int 0)
          return sec
        else do
          return sec)
      let sec := r8
      let x9 ← W.call "int(_)" [day]
      let day := x9
      let x10 ← W.call "int(_)" [hr]
      let hr := x10
      let x11 ← W.call "int(_)" [min]
      let min := x11
      let x12 ← W.call "int(_)" [sec]
      let sec := x12
      let r13 ← joined (α := O) (do
        let c22 ← W.test "_ < _" [yr, (W.int 1000)]
        if c22 = true then do
          let x23 ← W.call "time.time()" []
          let x24 ← W.call "time.localtime(_)" [x23]
          let x25 ← W.call "_[_]" [x24, (W.int 0)]
          let cur_yr := x25
          let x26 ← W.call "_ % _" [cur_yr, (W.int 100)]
          let m := x26
          let tmp := yr
          let x27 ← W.call "_ + _" [yr, cur_yr]
          let x28 ← W.call "_ - _" [x27, m]
          let yr := x28
          let x29 ← W.call "_ - _" [m, tmp]
          let m := x29
          let r30 ← joined (α := O) (do
            let x32 ← W.call "abs(_)" [m]
            let c31 ← W.test "_ >= _" [x32, (W.int 50)]
            if c31 = true then do
              let r33 ← joined (α := O) (do
                let c34 ← W.test "_ > _" [m, (W.int 0)]
                if c34 = true then do
                  let x35 ← W.call "_ + _" [yr, (W.int 100)]
                  let yr := x35
                  return yr
                else do
                  let x36 ← W.call "_ - _" [yr, (W.int 100)]
                  let yr := x36
                  return yr)
              let yr := r33
              return yr
            else do
              return yr)
          let yr := r30
          return yr
        else do
          return yr)
      let yr := r13
      let x14 ← W.call "_timegm(_)" [(W.tup [yr, mon, day, hr, min, sec, tz])]
      let t := x14
      let r15 ← joined (α := O ⊕ O) (do
        if (!W.isNone t) = true then do
          let r18 ← joined (α := O) (do
            if (W.isNone tz) = true then do
              let tz := (W.s "UTC")
              return tz
            else do
              return tz)
          let tz := r18
          let x19 ← W.call "_.upper()" [tz]
          let tz := x19
          let x20 ← W.call "offset_from_tz_string(_)" [tz]
          let offset := x20
          if (W.isNone offset) = true then do
            return (.inr W.none)
          else do
            let x21 ← W.call "_ - _" [t, offset]
            let t := x21
            return (.inl t)
        else do
          return (.inl t))
      sumE r15 (fun v16 => do
        let t := v16
        return t) fun v17 => do
        return v17) fun v5 => do
      return v5

/-- A `_str2time` that takes a year of three digits as it is -/
def str2time_w2 (a : O × O × O × O × O × O × O) : M U O O := do
  let day := a.1
  let mon := a.2.1
  let yr := a.2.2.1
  let hr := a.2.2.2.1
  let min := a.2.2.2.2.1
  let sec := a.2.2.2.2.2.1
  let tz := a.2.2.2.2.2.2
  let x1 ← W.call "int(_)" [yr]
  let yr := x1
  let c2 ← W.test "_ > _" [yr, (W.glob "datetime.MAXYEAR")]
  if c2 = true then do
    return W.none
  else do
    let r3 ← joined (α := O ⊕ O) (do
      catchX (do
        let x38 ← W.call "_.lower()" [mon]
        let x39 ← W.call "MONTHS_LOWER.index(_)" [x38]
        let x40 ← W.call "_ + _" [x39, (W.int 1)]
        let mon := x40
        return (.inl mon)) fun e37 => do
        if (W.isExc "ValueError" e37) = true then do
          let r41 ← joined (α := O ⊕ O) (do
            catchX (do
              let x48 ← W.call "int(_)" [mon]
              let imon := x48
              return (.inl imon)) fun e47 => do
              if (W.isExc "ValueError" e47) = true then do
                return (.inr W.none)
              else do
                raise e47)
          sumE r41 (fun v42 => do
            let imon := v42
            let b44 ← joined (do
              let c45 ← W.test "_ <= _" [(W.int 1), imon]
              if c45 = true then do
                let c46 ← W.test "_ <= _" [imon, (W.int 12)]
                return c46
              else do
                return false)
            if b44 = true then do
              let mon := imon
              return (.inl mon)
            else do
              return (.inr W.none)) fun v43 => do
            return (.inr v43)
        else do
          raise e37)
    sumE r3 (fun v4 => do
      let mon := v4
      let r6 ← joined (α := O) (do
        if (W.isNone hr) = true then do
          let hr := (W.int 0)
          return hr
        else do
          return hr)
      let hr := r6
      let r7 ← joined (α := O) (do
        if (W.isNone min) = true then do
          let min := (W.int 0)
          return min
        else do
          return min)
      let min := r7
      let r8 ← joined (α := O) (do
        if (W.isNone sec) = true then do
          let sec := (W.int 0)
          return sec
        else do
          return sec)
      let sec := r8
      let x9 ← W.call "int(_)" [day]
      let day := x9
      let x10 ← W.call "int(_)" [hr]
      let hr := x10
      let x11 ← W.call "int(_)" [min]
      let min := x11
      let x12 ← W.call "int(_)" [sec]
      let sec := x12
      let r13 ← joined (α := O) (do
        let c22 ← W.test "_ < _" [yr, (W.int 100)]
        if c22 = true then do
          let x23 ← W.call "time.time()" []
          let x24 ← W.call "time.localtime(_)" [x23]
          let x25 ← W.call "_[_]" [x24, (W.int 0)]
          let cur_yr := x25
          let x26 ← W.call "_ % _" [cur_yr, (W.int 100)]
          let m := x26
          let tmp := yr
          let x27 ← W.call "_ + _" [yr, cur_yr]
          let x28 ← W.call "_ - _" [x27, m]
          let yr := x28
          let x29 ← W.call "_ - _" [m, tmp]
          let m := x29
          let r30 ← joined (α := O) (do
            let x32 ← W.call "abs(_)" [m]
            let c31 ← W.test "_ > _" [x32, (W.int 50)]
            if c31 = true then do
              let r33 ← joined (α := O) (do
                let c34 ← W.test "_ > _" [m, (W.int 0)]
                if c34 = true then do
                  let x35 ← W.call "_ + _" [yr, (W.int 100)]
                  let yr := x35
                  return yr
                else do
                  let x36 ← W.call "_ - _" [yr, (W.int 100)]
                  let yr := x36
                  return yr)
              let yr := r33
              return yr
            else do
              return yr)
          let yr := r30
          return yr
        else do
          return yr)
      let yr := r13
      let x14 ← W.call "_timegm(_)" [(W.tup [yr, mon, day, hr, min, sec, tz])]
      let t := x14
      let r15 ← joined (α := O ⊕ O) (do
        if (!W.isNone t) = true then do
          let r18 ← joined (α := O) (do
            if (W.isNone tz) = true then do
              let tz := (W.s "UTC")
              return tz
            else do
              return tz)
          let tz := r18
          let x19 ← W.call "_.upper()" [tz]
          let tz := x19
          let x20 ← W.call "offset_from_tz_string(_)" [tz]
          let offset := x20
          if (W.isNone offset) = true then do
            return (.inr W.none)
          else do
            let x21 ← W.call "_ - _" [t, offset]
            let t := x21
            return (.inl t)
        else do
          return (.inl t))
      sumE r15 (fun v16 => do
        let t := v16
        return t) fun v17 => do
        return v17) fun v5 => do
      return v5

/-- A `_str2time` that adds the offset -/
def str2time_w3 (a : O × O × O × O × O × O × O) : M U O O := do
  let day := a.1
  let mon := a.2.1
  let yr := a.2.2.1
  let hr := a.2.2.2.1
  let min := a.2.2.2.2.1
  let sec := a.2.2.2.2.2.1
  let tz := a.2.2.2.2.2.2
  let x1 ← W.call "int(_)" [yr]
  let yr := x1
  let c2 ← W.test "_ > _" [yr, (W.glob "datetime.MAXYEAR")]
  if c2 = true then do
    return W.none
  else do
    let r3 ← joined (α := O ⊕ O) (do
      catchX (do
        let x38 ← W.call "_.lower()" [mon]
        let x39 ← W.call "MONTHS_LOWER.index(_)" [x38]
        let x40 ← W.call "_ + _" [x39, (W.int 1)]
        let mon := x40
        return (.inl mon)) fun e37 => do
        if (W.isExc "ValueError" e37) = true then do
          let r41 ← joined (α := O ⊕ O) (do
            catchX (do
              let x48 ← W.call "int(_)" [mon]
              let imon := x48
              return (.inl imon)) fun e47 => do
              if (W.isExc "ValueError" e47) = true then do
                return (.inr W.none)
              else do
                raise e47)
          sumE r41 (fun v42 => do
            let imon := v42
            let b44 ← joined (do
              let c45 ← W.test "_ <= _" [(W.int 1), imon]
              if c45 = true then do
                let c46 ← W.test "_ <= _" [imon, (W.int 12)]
                return c46
              else do
                return false)
            if b44 = true then do
              let mon := imon
              return (.inl mon)
            else do
              return (.inr W.none)) fun v43 => do
            return (.inr v43)
        else do
          raise e37)
    sumE r3 (fun v4 => do
      let mon := v4
      let r6 ← joined (α := O) (do
        if (W.isNone hr) = true then do
          let hr := (W.int 0)
          return hr
        else do
          return hr)
      let hr := r6
      let r7 ← joined (α := O) (do
        if (W.isNone min) = true then do
          let min := (W.int 0)
          return min
        else do
          return min)
      let min := r7
      let r8 ← joined (α := O) (do
        if (W.isNone sec) = true then do
          let sec := (W.int 0)
          return sec
        else do
          return sec)
      let sec := r8
      let x9 ← W.call "int(_)" [day]
      let day := x9
      let x10 ← W.call "int(_)" [hr]
      let hr := x10
      let x11 ← W.call "int(_)" [min]
      let min := x11
      let x12 ← W.call "int(_)" [sec]
      let sec := x12
      let r13 ← joined (α := O) (do
        let c22 ← W.test "_ < _" [yr, (W.int 1000)]
        if c22 = true then do
          let x23 ← W.call "time.time()" []
          let x24 ← W.call "time.localtime(_)" [x23]
          let x25 ← W.call "_[_]" [x24, (W.int 0)]
          let cur_yr := x25
          let x26 ← W.call "_ % _" [cur_yr, (W.int 100)]
          let m := x26
          let tmp := yr
          let x27 ← W.call "_ + _" [yr, cur_yr]
          let x28 ← W.call "_ - _" [x27, m]
          let yr := x28
          let x29 ← W.call "_ - _" [m, tmp]
          let m := x29
          let r30 ← joined (α := O) (do
            let x32 ← W.call "abs(_)" [m]
            let c31 ← W.test "_ > _" [x32, (W.int 50)]
            if c31 = true then do
              let r33 ← joined (α := O) (do
                let c34 ← W.test "_ > _" [m, (W.int 0)]
                if c34 = true then do
                  let x35 ← W.call "_ + _" [yr, (W.int 100)]
                  let yr := x35
                  return yr
                else do
                  let x36 ← W.call "_ - _" [yr, (W.int 100)]
                  let yr := x36
                  return yr)
              let yr := r33
              return yr
            else do
              return yr)
          let yr := r30
          return yr
        else do
          return yr)
      let yr := r13
      let x14 ← W.call "_timegm(_)" [(W.tup [yr, mon, day, hr, min, sec, tz])]
      let t := x14
      let r15 ← joined (α := O ⊕ O) (do
        if (!W.isNone t) = true then do
          let r18 ← joined (α := O) (do
            if (W.isNone tz) = true then do
              let tz := (W.s "UTC")
              return tz
            else do
              return tz)
          let tz := r18
          let x19 ← W.call "_.upper()" [tz]
          let tz := x19
          let x20 ← W.call "offset_from_tz_string(_)" [tz]
          let offset := x20
          if (W.isNone offset) = true then do
            return (.inr W.none)
          else do
            let x21 ← W.call "_ + _" [t, offset]
            let t := x21
            return (.inl t)
        else do
          return (.inl t))
      sumE r15 (fun v16 => do
        let t := v16
        return t) fun v17 => do
        return v17) fun v5 => do
      return v5

/-- A `_str2time` that has the condition `yr > datetime.MAXYEAR` the other way round -/
def str2time_w4 (a : O × O × O × O × O × O × O) : M U O O := do
  let day := a.1
  let mon := a.2.1
  let yr := a.2.2.1
  let hr := a.2.2.2.1
  let min := a.2.2.2.2.1
  let sec := a.2.2.2.2.2.1
  let tz := a.2.2.2.2.2.2
  let x1 ← W.call "int(_)" [yr]
  let yr := x1
  let c2 ← W.test "_ > _" [yr, (W.glob "datetime.MAXYEAR")]
  if (!c2) = true then do
    return W.none
  else do
    let r3 ← joined (α := O ⊕ O) (do
      catchX (do
        let x38 ← W.call "_.lower()" [mon]
        let x39 ← W.call "MONTHS_LOWER.index(_)" [x38]
        let x40 ← W.call "_ + _" [x39, (W.int 1)]
        let mon := x40
        return (.inl mon)) fun e37 => do
        if (W.isExc "ValueError" e37) = true then do
          let r41 ← joined (α := O ⊕ O) (do
            catchX (do
              let x48 ← W.call "int(_)" [mon]
              let imon := x48
              return (.inl imon)) fun e47 => do
              if (W.isExc "ValueError" e47) = true then do
                return (.inr W.none)
              else do
                raise e47)
          sumE r41 (fun v42 => do
            let imon := v42
            let b44 ← joined (do
              let c45 ← W.test "_ <= _" [(W.int 1), imon]
              if c45 = true then do
                let c46 ← W.test "_ <= _" [imon, (W.int 12)]
                return c46
              else do
                return false)
            if b44 = true then do
              let mon := imon
              return (.inl mon)
            else do
              return (.inr W.none)) fun v43 => do
            return (.inr v43)
        else do
          raise e37)
    sumE r3 (fun v4 => do
      let mon := v4
      let r6 ← joined (α := O) (do
        if (W.isNone hr) = true then do
          let hr := (W.int 0)
          return hr
        else do
          return hr)
      let hr := r6
      let r7 ← joined (α := O) (do
        if (W.isNone min) = true then do
          let min := (W.int 0)
          return min
        else do
          return min)
      let min := r7
      let r8 ← joined (α := O) (do
        if (W.isNone sec) = true then do
          let sec := (W.int 0)
          return sec
        else do
          return sec)
      let sec := r8
      let x9 ← W.call "int(_)" [day]
      let day := x9
      let x10 ← W.call "int(_)" [hr]
      let hr := x10
      let x11 ← W.call "int(_)" [min]
      let min := x11
      let x12 ← W.call "int(_)" [sec]
      let sec := x12
      let r13 ← joined (α := O) (do
        let c22 ← W.test "_ < _" [yr, (W.int 1000)]
        if c22 = true then do
          let x23 ← W.call "time.time()" []
          let x24 ← W.call "time.localtime(_)" [x23]
          let x25 ← W.call "_[_]" [x24, (W.int 0)]
          let cur_yr := x25
          let x26 ← W.call "_ % _" [cur_yr, (W.int 100)]
          let m := x26
          let tmp := yr
          let x27 ← W.call "_ + _" [yr, cur_yr]
          let x28 ← W.call "_ - _" [x27, m]
          let yr := x28
          let x29 ← W.call "_ - _" [m, tmp]
          let m := x29
          let r30 ← joined (α := O) (do
            let x32 ← W.call "abs(_)" [m]
            let c31 ← W.test "_ > _" [x32, (W.int 50)]
            if c31 = true then do
              let r33 ← joined (α := O) (do
                let c34 ← W.test "_ > _" [m, (W.int 0)]
                if c34 = true then do
                  let x35 ← W.call "_ + _" [yr, (W.int 100)]
                  let yr := x35
                  return yr
                else do
                  let x36 ← W.call "_ - _" [yr, (W.int 100)]
                  let yr := x36
                  return yr)
              let yr := r33
              return yr
            else do
              return yr)
          let yr := r30
          return yr
        else do
          return yr)
      let yr := r13
      let x14 ← W.call "_timegm(_)" [(W.tup [yr, mon, day, hr, min, sec, tz])]
      let t := x14
      let r15 ← joined (α := O ⊕ O) (do
        if (!W.isNone t) = true then do
          let r18 ← joined (α := O) (do
            if (W.isNone tz) = true then do
              let tz := (W.s "UTC")
              return tz
            else do
              return tz)
          let tz := r18
          let x19 ← W.call "_.upper()" [tz]
          let tz := x19
          let x20 ← W.call "offset_from_tz_string(_)" [tz]
          let offset := x20
          if (W.isNone offset) = true then do
            return (.inr W.none)
          else do
            let x21 ← W.call "_ - _" [t, offset]
            let t := x21
            return (.inl t)
        else do
          return (.inl t))
      sumE r15 (fun v16 => do
        let t := v16
        return t) fun v17 => do
        return v17) fun v5 => do
      return v5

/-- A `http2time` that does not strip the text -/
def http2time_w1 (a : O) : M U O O := do
  let text := a
  let x1 ← W.call "STRICT_DATE_RE.search(_)" [text]
  let m := x1
  let c2 ← W.truth m
  if c2 = true then do
    let x3 ← W.call "_.groups()" [m]
    let g := x3
    let x4 ← W.call "_[_]" [g, (W.int 1)]
    let x5 ← W.call "_.lower()" [x4]
    let x6 ← W.call "MONTHS_LOWER.index(_)" [x5]
    let x7 ← W.call "_ + _" [x6, (W.int 1)]
    let mon := x7
    let x8 ← W.call "_[_]" [g, (W.int 2)]
    let x9 ← W.call "int(_)" [x8]
    let x10 ← W.call "_[_]" [g, (W.int 0)]
    let x11 ← W.call "int(_)" [x10]
    let x12 ← W.call "_[_]" [g, (W.int 3)]
    let x13 ← W.call "int(_)" [x12]
    let x14 ← W.call "_[_]" [g, (W.int 4)]
    let x15 ← W.call "int(_)" [x14]
    let x16 ← W.call "_[_]" [g, (W.int 5)]
    let x17 ← W.call "float(_)" [x16]
    let tt := (W.tup [x9, mon, x11, x13, x15, x17])
    let x18 ← W.call "_timegm(_)" [tt]
    return x18
  else do
    let x19 ← W.call "WEEKDAY_RE.sub(_, _, _)" [(W.s ""), text, (W.int 1)]
    let text := x19
    let x20 ← W.call "[_]" [W.none]
    let x21 ← W.call "_ * _" [x20, (W.int 7)]
    let l22 ← unp W 7 x21
    let day := l22.getD 0 W.none
    let mon := l22.getD 1 W.none
    let yr := l22.getD 2 W.none
    let hr := l22.getD 3 W.none
    let min := l22.getD 4 W.none
    let sec := l22.getD 5 W.none
    let tz := l22.getD 6 W.none
    let x23 ← W.call "LOOSE_HTTP_DATE_RE.search(_)" [text]
    let m := x23
    if (!W.isNone m) = true then do
      let x24 ← W.call "_.groups()" [m]
      let l25 ← unp W 7 x24
      let day := l25.getD 0 W.none
      let mon := l25.getD 1 W.none
      let yr := l25.getD 2 W.none
      let hr := l25.getD 3 W.none
      let min := l25.getD 4 W.none
      let sec := l25.getD 5 W.none
      let tz := l25.getD 6 W.none
      let x26 ← W.call "_str2time(_, _, _, _, _, _, _)" [day, mon, yr, hr, min, sec, tz]
      return x26
    else do
      return W.none

/-- A `http2time` that forgets the zone -/
def http2time_w2 (a : O) : M U O O := do
  let text := a
  let x1 ← W.call "STRICT_DATE_RE.search(_)" [text]
  let m := x1
  let c2 ← W.truth m
  if c2 = true then do
    let x3 ← W.call "_.groups()" [m]
    let g := x3
    let x4 ← W.call "_[_]" [g, (W.int 1)]
    let x5 ← W.call "_.lower()" [x4]
    let x6 ← W.call "MONTHS_LOWER.index(_)" [x5]
    let x7 ← W.call "_ + _" [x6, (W.int 1)]
    let mon := x7
    let x8 ← W.call "_[_]" [g, (W.int 2)]
    let x9 ← W.call "int(_)" [x8]
    let x10 ← W.call "_[_]" [g, (W.int 0)]
    let x11 ← W.call "int(_)" [x10]
    let x12 ← W.call "_[_]" [g, (W.int 3)]
    let x13 ← W.call "int(_)" [x12]
    let x14 ← W.call "_[_]" [g, (W.int 4)]
    let x15 ← W.call "int(_)" [x14]
    let x16 ← W.call "_[_]" [g, (W.int 5)]
    let x17 ← W.call "float(_)" [x16]
    let tt := (W.tup [x9, mon, x11, x13, x15, x17])
    let x18 ← W.call "_timegm(_)" [tt]
    return x18
  else do
    let x19 ← W.call "_.lstrip()" [text]
    let text := x19
    let x20 ← W.call "WEEKDAY_RE.sub(_, _, _)" [(W.s ""), text, (W.int 1)]
    let text := x20
    let x21 ← W.call "[_]" [W.none]
    let x22 ← W.call "_ * _" [x21, (W.int 7)]
    let l23 ← unp W 7 x22
    let day := l23.getD 0 W.none
    let mon := l23.getD 1 W.none
    let yr := l23.getD 2 W.none
    let hr := l23.getD 3 W.none
    let min := l23.getD 4 W.none
    let sec := l23.getD 5 W.none
    let tz := l23.getD 6 W.none
    let x24 ← W.call "LOOSE_HTTP_DATE_RE.search(_)" [text]
    let m := x24
    if (!W.isNone m) = true then do
      let x25 ← W.call "_.groups()" [m]
      let l26 ← unp W 7 x25
      let day := l26.getD 0 W.none
      let mon := l26.getD 1 W.none
      let yr := l26.getD 2 W.none
      let hr := l26.getD 3 W.none
      let min := l26.getD 4 W.none
      let sec := l26.getD 5 W.none
      let tz := l26.getD 6 W.none
      let x27 ← W.call "_str2time(_, _, _, _, _, _, _)" [day, mon, yr, hr, min, sec, W.none]
      return x27
    else do
      return W.none

/-- A `http2time` that has the condition `m` the other way round -/
def http2time_w3 (a : O) : M U O O := do
  let text := a
  let x1 ← W.call "STRICT_DATE_RE.search(_)" [text]
  let m := x1
  let c2 ← W.truth m
  if (!c2) = true then do
    let x3 ← W.call "_.groups()" [m]
    let g := x3
    let x4 ← W.call "_[_]" [g, (W.int 1)]
    let x5 ← W.call "_.lower()" [x4]
    let x6 ← W.call "MONTHS_LOWER.index(_)" [x5]
    let x7 ← W.call "_ + _" [x6, (W.int 1)]
    let mon := x7
    let x8 ← W.call "_[_]" [g, (W.int 2)]
    let x9 ← W.call "int(_)" [x8]
    let x10 ← W.call "_[_]" [g, (W.int 0)]
    let x11 ← W.call "int(_)" [x10]
    let x12 ← W.call "_[_]" [g, (W.int 3)]
    let x13 ← W.call "int(_)" [x12]
    let x14 ← W.call "_[_]" [g, (W.int 4)]
    let x15 ← W.call "int(_)" [x14]
    let x16 ← W.call "_[_]" [g, (W.int 5)]
    let x17 ← W.call "float(_)" [x16]
    let tt := (W.tup [x9, mon, x11, x13, x15, x17])
    let x18 ← W.call "_timegm(_)" [tt]
    return x18
  else do
    let x19 ← W.call "_.lstrip()" [text]
    let text := x19
    let x20 ← W.call "WEEKDAY_RE.sub(_, _, _)" [(W.s ""), text, (W.int 1)]
    let text := x20
    let x21 ← W.call "[_]" [W.none]
    let x22 ← W.call "_ * _" [x21, (W.int 7)]
    let l23 ← unp W 7 x22
    let day := l23.getD 0 W.none
    let mon := l23.getD 1 W.none
    let yr := l23.getD 2 W.none
    let hr := l23.getD 3 W.none
    let min := l23.getD 4 W.none
    let sec := l23.getD 5 W.none
    let tz := l23.getD 6 W.none
    let x24 ← W.call "LOOSE_HTTP_DATE_RE.search(_)" [text]
    let m := x24
    if (!W.isNone m) = true then do
      let x25 ← W.call "_.groups()" [m]
      let l26 ← unp W 7 x25
      let day := l26.getD 0 W.none
      let mon := l26.getD 1 W.none
      let yr := l26.getD 2 W.none
      let hr := l26.getD 3 W.none
      let min := l26.getD 4 W.none
      let sec := l26.getD 5 W.none
      let tz := l26.getD 6 W.none
      let x27 ← W.call "_str2time(_, _, _, _, _, _, _)" [day, mon, yr, hr, min, sec, tz]
      return x27
    else do
      return W.none

/-- A `iso2time` that reads the day before the month -/
def iso2time_w1 (a : O) : M U O O := do
  let text := a
  let x1 ← W.call "_.lstrip()" [text]
  let text := x1
  let x2 ← W.call "[_]" [W.none]
  let x3 ← W.call "_ * _" [x2, (W.int 7)]
  let l4 ← unp W 7 x3
  let day := l4.getD 0 W.none
  let mon := l4.getD 1 W.none
  let yr := l4.getD 2 W.none
  let hr := l4.getD 3 W.none
  let min := l4.getD 4 W.none
  let sec := l4.getD 5 W.none
  let tz := l4.getD 6 W.none
  let x5 ← W.call "ISO_DATE_RE.search(_)" [text]
  let m := x5
  if (!W.isNone m) = true then do
    let x6 ← W.call "_.groups()" [m]
    let l7 ← unp W 8 x6
    let yr := l7.getD 0 W.none
    let day := l7.getD 1 W.none
    let mon := l7.getD 2 W.none
    let hr := l7.getD 3 W.none
    let min := l7.getD 4 W.none
    let sec := l7.getD 5 W.none
    let tz := l7.getD 6 W.none
    let x_ := l7.getD 7 W.none
    let x8 ← W.call "_str2time(_, _, _, _, _, _, _)" [day, mon, yr, hr, min, sec, tz]
    return x8
  else do
    return W.none

/-- A `iso2time` that forgets the seconds -/
def iso2time_w2 (a : O) : M U O O := do
  let text := a
  let x1 ← W.call "_.lstrip()" [text]
  let text := x1
  let x2 ← W.call "[_]" [W.none]
  let x3 ← W.call "_ * _" [x2, (W.int 7)]
  let l4 ← unp W 7 x3
  let day := l4.getD 0 W.none
  let mon := l4.getD 1 W.none
  let yr := l4.getD 2 W.none
  let hr := l4.getD 3 W.none
  let min := l4.getD 4 W.none
  let sec := l4.getD 5 W.none
  let tz := l4.getD 6 W.none
  let x5 ← W.call "ISO_DATE_RE.search(_)" [text]
  let m := x5
  if (!W.isNone m) = true then do
    let x6 ← W.call "_.groups()" [m]
    let l7 ← unp W 8 x6
    let yr := l7.getD 0 W.none
    let mon := l7.getD 1 W.none
    let day := l7.getD 2 W.none
    let hr := l7.getD 3 W.none
    let min := l7.getD 4 W.none
    let sec := l7.getD 5 W.none
    let tz := l7.getD 6 W.none
    let x_ := l7.getD 7 W.none
    let x8 ← W.call "_str2time(_, _, _, _, _, _, _)" [day, mon, yr, hr, min, (W.int 0), tz]
    return x8
  else do
    return W.none

/-- A `iso2time` that has the condition `m is not None` the other way round -/
def iso2time_w3 (a : O) : M U O O := do
  let text := a
  let x1 ← W.call "_.lstrip()" [text]
  let text := x1
  let x2 ← W.call "[_]" [W.none]
  let x3 ← W.call "_ * _" [x2, (W.int 7)]
  let l4 ← unp W 7 x3
  let day := l4.getD 0 W.none
  let mon := l4.getD 1 W.none
  let yr := l4.getD 2 W.none
  let hr := l4.getD 3 W.none
  let min := l4.getD 4 W.none
  let sec := l4.getD 5 W.none
  let tz := l4.getD 6 W.none
  let x5 ← W.call "ISO_DATE_RE.search(_)" [text]
  let m := x5
  if W.isNone m = true then do
    let x6 ← W.call "_.groups()" [m]
    let l7 ← unp W 8 x6
    let yr := l7.getD 0 W.none
    let mon := l7.getD 1 W.none
    let day := l7.getD 2 W.none
    let hr := l7.getD 3 W.none
    let min := l7.getD 4 W.none
    let sec := l7.getD 5 W.none
    let tz := l7.getD 6 W.none
    let x_ := l7.getD 7 W.none
    let x8 ← W.call "_str2time(_, _, _, _, _, _, _)" [day, mon, yr, hr, min, sec, tz]
    return x8
  else do
    return W.none
end
end PyLean.CoreLibs.NetMod
