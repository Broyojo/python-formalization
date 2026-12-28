import PyLean.CoreLibs.NetMod.CjDates

/-! Lib/http/cookiejar.py, CPython 3.15.2: what each function returns, raises, changes and calls, for every outside -/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace PyLean.CoreLibs.NetMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.EmailMod
open PyLean.CoreLibs.SubprocMod
open PyLean.CoreLibs.Cli (raise finallyX cs)

section
variable {U O : Type} (W : World U O)

/-- `_debug`: None while `debug` is false. Else `logger`, if it is false, becomes `logging.getLogger('http.cookiejar')`, and the result of `logger.debug` with the arguments is given. -/
def CjDebugIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let args := a;
  after x1 := W.call "debug" [];
  after c2 := W.truth x1;
  if (!c2) = true then
    gives W.none
  else
    Join (fun (r3 : Unit) s =>
      after x4 := W.call "logger" [];
      after x5 := W.call "_.debug(*_)" [x4, args];
      gives x5) fun k =>
      after x6 := W.call "logger" [];
      after c7 := W.truth x6;
      if (!c7) = true then
        after logging := W.call "import logging" [];
        after x8 := W.call "_.getLogger(_)" [logging, (W.s "http.cookiejar")];
        then! W.call "logger = _" [x8];
        k () s
      else
        k () s
theorem cjDebug_only : Only (fun a s R => CjDebugIs W a s (Ret R) (Err R)) (cjDebug W) := by same_n cjDebug CjDebugIs

/-- `_warn_unhandled_exception`: The traceback of the exception in hand is printed to a new StringIO, and `warnings.warn` is called with `'http.cookiejar bug!\n'` and its text, with stacklevel 2; None. -/
def CjWarnIs (a : Unit) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after io := W.call "import io" [];
  after warnings := W.call "import warnings" [];
  after traceback := W.call "import traceback" [];
  after x1 := W.call "_.StringIO()" [io];
  let f := x1;
  then! W.call "_.print_exc(_, _)" [traceback, W.none, f];
  after x2 := W.call "_.getvalue()" [f];
  let msg := x2;
  after x3 := W.call "'http.cookiejar bug!\\n%s' % _" [msg];
  then! W.call "_.warn(_, stacklevel=_)" [warnings, x3, (W.int 2)];
  gives W.none
theorem cjWarn_only : Only (fun a s R => CjWarnIs W a s (Ret R) (Err R)) (cjWarn W) := by same_n cjWarn CjWarnIs

/-- `_timegm`: `tt[:6]` has to have six items. `timegm(tt)` of the whole `tt` if the year is at least EPOCH_YEAR, the month 1 to 12, the day 1 to 31, the hour 0 to 24, the minute 0 to 59 and the second 0 to 61, asked in this order up to the first that fails; else None. -/
def CjTimegmIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let tt := a;
  after x1 := W.call "_[:_]" [tt, (W.int 6)];
  after l2 := unp W 6 x1;
  let year := l2.getD 0 W.none;
  let month := l2.getD 1 W.none;
  let mday := l2.getD 2 W.none;
  let hour := l2.getD 3 W.none;
  let min := l2.getD 4 W.none;
  let sec := l2.getD 5 W.none;
  Join (fun (b3 : Bool) s =>
    if b3 = true then
      after x4 := W.call "timegm(_)" [tt];
      gives x4
    else
      gives W.none) fun k =>
    after c5 := W.test "_ >= _" [year, (W.glob "EPOCH_YEAR")];
    if c5 = true then
      Join (fun (b6 : Bool) s =>
        if b6 = true then
          Join (fun (b7 : Bool) s =>
            if b7 = true then
              Join (fun (b8 : Bool) s =>
                if b8 = true then
                  Join (fun (b9 : Bool) s =>
                    if b9 = true then
                      Join (fun (b10 : Bool) s =>
                        k b10 s) fun k =>
                        after c11 := W.test "_ <= _" [(W.int 0), sec];
                        if c11 = true then
                          after c12 := W.test "_ <= _" [sec, (W.int 61)];
                          k c12 s
                        else
                          k false s
                    else
                      k false s) fun k =>
                    after c13 := W.test "_ <= _" [(W.int 0), min];
                    if c13 = true then
                      after c14 := W.test "_ <= _" [min, (W.int 59)];
                      k c14 s
                    else
                      k false s
                else
                  k false s) fun k =>
                after c15 := W.test "_ <= _" [(W.int 0), hour];
                if c15 = true then
                  after c16 := W.test "_ <= _" [hour, (W.int 24)];
                  k c16 s
                else
                  k false s
            else
              k false s) fun k =>
            after c17 := W.test "_ <= _" [(W.int 1), mday];
            if c17 = true then
              after c18 := W.test "_ <= _" [mday, (W.int 31)];
              k c18 s
            else
              k false s
        else
          k false s) fun k =>
        after c19 := W.test "_ <= _" [(W.int 1), month];
        if c19 = true then
          after c20 := W.test "_ <= _" [month, (W.int 12)];
          k c20 s
        else
          k false s
    else
      k false s
theorem cjTimegm_only : Only (fun a s R => CjTimegmIs W a s (Ret R) (Err R)) (cjTimegm W) := by same_n cjTimegm CjTimegmIs

/-- `time2isoz`: The time `t`, or the present one if `t` is None, in UTC, as `'%04d-%02d-%02d %02d:%02d:%02dZ'` with year, month, day, hour, minute and second. What `fromtimestamp` raises goes on. -/
def Time2isozIs (a : Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let t := a.getD W.none;
  Join (fun (r1 : O) s =>
    let dt := r1;
    after x2 := W.attr "year" dt;
    after x3 := W.attr "month" dt;
    after x4 := W.attr "day" dt;
    after x5 := W.attr "hour" dt;
    after x6 := W.attr "minute" dt;
    after x7 := W.attr "second" dt;
    after x8 := W.call "'%04d-%02d-%02d %02d:%02d:%02dZ' % (_, _, _, _, _, _)" [x2, x3, x4, x5, x6, x7];
    gives x8) fun k =>
    if (W.isNone t) = true then
      after x9 := W.call "datetime.datetime.now(tz=_)" [(W.glob "datetime.UTC")];
      let dt := x9;
      k dt s
    else
      after x10 := W.call "datetime.datetime.fromtimestamp(_, tz=_)" [t, (W.glob "datetime.UTC")];
      let dt := x10;
      k dt s
theorem time2isoz_only : Only (fun a s R => Time2isozIs W a s (Ret R) (Err R)) (time2isoz W) := by same_n time2isoz Time2isozIs

/-- `time2netscape`: The time `t`, or the present one if `t` is None, in UTC, as `'%s, %02d-%s-%04d %02d:%02d:%02d GMT'` with the name of the weekday from DAYS and that of the month from MONTHS. -/
def Time2netscapeIs (a : Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let t := a.getD W.none;
  Join (fun (r1 : O) s =>
    let dt := r1;
    after x2 := W.call "_.weekday()" [dt];
    after x3 := W.call "_[_]" [(W.glob "DAYS"), x2];
    after x4 := W.attr "day" dt;
    after x5 := W.attr "month" dt;
    after x6 := W.call "_ - _" [x5, (W.int 1)];
    after x7 := W.call "_[_]" [(W.glob "MONTHS"), x6];
    after x8 := W.attr "year" dt;
    after x9 := W.attr "hour" dt;
    after x10 := W.attr "minute" dt;
    after x11 := W.attr "second" dt;
    after x12 := W.call "'%s, %02d-%s-%04d %02d:%02d:%02d GMT' % (_, _, _, _, _, _, _)" [x3, x4, x7, x8, x9, x10, x11];
    gives x12) fun k =>
    if (W.isNone t) = true then
      after x13 := W.call "datetime.datetime.now(tz=_)" [(W.glob "datetime.UTC")];
      let dt := x13;
      k dt s
    else
      after x14 := W.call "datetime.datetime.fromtimestamp(_, tz=_)" [t, (W.glob "datetime.UTC")];
      let dt := x14;
      k dt s
theorem time2netscape_only : Only (fun a s R => Time2netscapeIs W a s (Ret R) (Err R)) (time2netscape W) := by same_n time2netscape Time2netscapeIs

/-- `offset_from_tz_string`: 0 for a name in UTC_ZONES; for a match of TIMEZONE_RE 3600 times the hours, with 60 times the minutes if there are any, the negative of it for the sign '-'; else None. -/
def OffsetFromTzIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let tz := a;
  let offset := W.none;
  Join (fun (r1 : O) s =>
    let offset := r1;
    gives offset) fun k =>
    after c2 := W.test "_ in _" [tz, (W.glob "UTC_ZONES")];
    if c2 = true then
      let offset := (W.int 0);
      k offset s
    else
      after x3 := W.call "TIMEZONE_RE.search(_)" [tz];
      let m := x3;
      Join (fun (r4 : O) s =>
        let offset := r4;
        k offset s) fun k =>
        after c5 := W.truth m;
        if c5 = true then
          after x6 := W.call "_.group(_)" [m, (W.int 2)];
          after x7 := W.call "int(_)" [x6];
          after x8 := W.call "_ * _" [(W.int 3600), x7];
          let offset := x8;
          Join (fun (r9 : O) s =>
            let offset := r9;
            Join (fun (r10 : O) s =>
              let offset := r10;
              k offset s) fun k =>
              after x12 := W.call "_.group(_)" [m, (W.int 1)];
              after c11 := W.test "_ == _" [x12, (W.s "-")];
              if c11 = true then
                after x13 := W.call "-_" [offset];
                let offset := x13;
                k offset s
              else
                k offset s) fun k =>
            after x14 := W.call "_.group(_)" [m, (W.int 3)];
            after c15 := W.truth x14;
            if c15 = true then
              after x16 := W.call "_.group(_)" [m, (W.int 3)];
              after x17 := W.call "int(_)" [x16];
              after x18 := W.call "_ * _" [(W.int 60), x17];
              after x19 := W.call "_ + _" [offset, x18];
              let offset := x19;
              k offset s
            else
              k offset s
        else
          k offset s
theorem offsetFromTz_only : Only (fun a s R => OffsetFromTzIs W a s (Ret R) (Err R)) (offsetFromTz W) := by same_n offsetFromTz OffsetFromTzIs

/-- `_str2time`: A year above `datetime.MAXYEAR` gives None. The month is a name of MONTHS_LOWER or else a number 1 to 12; another gives None. hour, minute and second that are None are 0. A year below 1000 is put in the century that makes it closest to the present year, by a difference of more than 50. The result of `_timegm` less the offset of the zone in capital letters, 'UTC' for None; None if `_timegm` gives None or the zone is not known. A ValueError of the other `int()` calls goes on. -/
def Str2timeIs (a : O × O × O × O × O × O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let day := a.1;
  let mon := a.2.1;
  let yr := a.2.2.1;
  let hr := a.2.2.2.1;
  let min := a.2.2.2.2.1;
  let sec := a.2.2.2.2.2.1;
  let tz := a.2.2.2.2.2.2;
  after x1 := W.call "int(_)" [yr];
  let yr := x1;
  after c2 := W.test "_ > _" [yr, (W.glob "datetime.MAXYEAR")];
  if c2 = true then
    gives W.none
  else
    Join (fun (r3 : O ⊕ O) s =>
      SumE r3 (fun v4 s =>
        let mon := v4;
        Join (fun (r6 : O) s =>
          let hr := r6;
          Join (fun (r7 : O) s =>
            let min := r7;
            Join (fun (r8 : O) s =>
              let sec := r8;
              after x9 := W.call "int(_)" [day];
              let day := x9;
              after x10 := W.call "int(_)" [hr];
              let hr := x10;
              after x11 := W.call "int(_)" [min];
              let min := x11;
              after x12 := W.call "int(_)" [sec];
              let sec := x12;
              Join (fun (r13 : O) s =>
                let yr := r13;
                after x14 := W.call "_timegm(_)" [(W.tup [yr, mon, day, hr, min, sec, tz])];
                let t := x14;
                Join (fun (r15 : O ⊕ O) s =>
                  SumE r15 (fun v16 s =>
                    let t := v16;
                    gives t) (fun v17 s =>
                    gives v17) s) fun k =>
                  if (!W.isNone t) = true then
                    Join (fun (r18 : O) s =>
                      let tz := r18;
                      after x19 := W.call "_.upper()" [tz];
                      let tz := x19;
                      after x20 := W.call "offset_from_tz_string(_)" [tz];
                      let offset := x20;
                      if (W.isNone offset) = true then
                        k (.inr W.none) s
                      else
                        after x21 := W.call "_ - _" [t, offset];
                        let t := x21;
                        k (.inl t) s) fun k =>
                      if (W.isNone tz) = true then
                        let tz := (W.s "UTC");
                        k tz s
                      else
                        k tz s
                  else
                    k (.inl t) s) fun k =>
                after c22 := W.test "_ < _" [yr, (W.int 1000)];
                if c22 = true then
                  after x23 := W.call "time.time()" [];
                  after x24 := W.call "time.localtime(_)" [x23];
                  after x25 := W.call "_[_]" [x24, (W.int 0)];
                  let cur_yr := x25;
                  after x26 := W.call "_ % _" [cur_yr, (W.int 100)];
                  let m := x26;
                  let tmp := yr;
                  after x27 := W.call "_ + _" [yr, cur_yr];
                  after x28 := W.call "_ - _" [x27, m];
                  let yr := x28;
                  after x29 := W.call "_ - _" [m, tmp];
                  let m := x29;
                  Join (fun (r30 : O) s =>
                    let yr := r30;
                    k yr s) fun k =>
                    after x32 := W.call "abs(_)" [m];
                    after c31 := W.test "_ > _" [x32, (W.int 50)];
                    if c31 = true then
                      Join (fun (r33 : O) s =>
                        let yr := r33;
                        k yr s) fun k =>
                        after c34 := W.test "_ > _" [m, (W.int 0)];
                        if c34 = true then
                          after x35 := W.call "_ + _" [yr, (W.int 100)];
                          let yr := x35;
                          k yr s
                        else
                          after x36 := W.call "_ - _" [yr, (W.int 100)];
                          let yr := x36;
                          k yr s
                    else
                      k yr s
                else
                  k yr s) fun k =>
              if (W.isNone sec) = true then
                let sec := (W.int 0);
                k sec s
              else
                k sec s) fun k =>
            if (W.isNone min) = true then
              let min := (W.int 0);
              k min s
            else
              k min s) fun k =>
          if (W.isNone hr) = true then
            let hr := (W.int 0);
            k hr s
          else
            k hr s) (fun v5 s =>
        gives v5) s) fun k =>
      Handle (fun (e37 : O) s =>
        if (W.isExc "ValueError" e37) = true then
          Join (fun (r38 : O ⊕ O) s =>
            SumE r38 (fun v39 s =>
              let imon := v39;
              Join (fun (b41 : Bool) s =>
                if b41 = true then
                  let mon := imon;
                  k (.inl mon) s
                else
                  k (.inr W.none) s) fun k =>
                after c42 := W.test "_ <= _" [(W.int 1), imon];
                if c42 = true then
                  after c43 := W.test "_ <= _" [imon, (W.int 12)];
                  k c43 s
                else
                  k false s) (fun v40 s =>
              k (.inr v40) s) s) fun k =>
            Handle (fun (e44 : O) s =>
              if (W.isExc "ValueError" e44) = true then
                k (.inr W.none) s
              else
                h e44 s) fun h =>
              after x45 := W.call "int(_)" [mon];
              let imon := x45;
              k (.inl imon) s
        else
          h e37 s) fun h =>
        after x46 := W.call "_.lower()" [mon];
        after x47 := W.call "MONTHS_LOWER.index(_)" [x46];
        after x48 := W.call "_ + _" [x47, (W.int 1)];
        let mon := x48;
        k (.inl mon) s
theorem str2time_only : Only (fun a s R => Str2timeIs W a s (Ret R) (Err R)) (str2time W) := by same_n str2time Str2timeIs

/-- `http2time`: For a match of STRICT_DATE_RE `_timegm` of year, month, day, hour, minute as ints and the second as a float. Else the text without white space at its left and without a weekday is given to LOOSE_HTTP_DATE_RE: None without a match, else `_str2time` of its seven groups. -/
def Http2timeIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let text := a;
  after x1 := W.call "STRICT_DATE_RE.search(_)" [text];
  let m := x1;
  after c2 := W.truth m;
  if c2 = true then
    after x3 := W.call "_.groups()" [m];
    let g := x3;
    after x4 := W.call "_[_]" [g, (W.int 1)];
    after x5 := W.call "_.lower()" [x4];
    after x6 := W.call "MONTHS_LOWER.index(_)" [x5];
    after x7 := W.call "_ + _" [x6, (W.int 1)];
    let mon := x7;
    after x8 := W.call "_[_]" [g, (W.int 2)];
    after x9 := W.call "int(_)" [x8];
    after x10 := W.call "_[_]" [g, (W.int 0)];
    after x11 := W.call "int(_)" [x10];
    after x12 := W.call "_[_]" [g, (W.int 3)];
    after x13 := W.call "int(_)" [x12];
    after x14 := W.call "_[_]" [g, (W.int 4)];
    after x15 := W.call "int(_)" [x14];
    after x16 := W.call "_[_]" [g, (W.int 5)];
    after x17 := W.call "float(_)" [x16];
    let tt := (W.tup [x9, mon, x11, x13, x15, x17]);
    after x18 := W.call "_timegm(_)" [tt];
    gives x18
  else
    after x19 := W.call "_.lstrip()" [text];
    let text := x19;
    after x20 := W.call "WEEKDAY_RE.sub(_, _, _)" [(W.s ""), text, (W.int 1)];
    let text := x20;
    after x21 := W.call "[_]" [W.none];
    after x22 := W.call "_ * _" [x21, (W.int 7)];
    after l23 := unp W 7 x22;
    let day := l23.getD 0 W.none;
    let mon := l23.getD 1 W.none;
    let yr := l23.getD 2 W.none;
    let hr := l23.getD 3 W.none;
    let min := l23.getD 4 W.none;
    let sec := l23.getD 5 W.none;
    let tz := l23.getD 6 W.none;
    after x24 := W.call "LOOSE_HTTP_DATE_RE.search(_)" [text];
    let m := x24;
    if (!W.isNone m) = true then
      after x25 := W.call "_.groups()" [m];
      after l26 := unp W 7 x25;
      let day := l26.getD 0 W.none;
      let mon := l26.getD 1 W.none;
      let yr := l26.getD 2 W.none;
      let hr := l26.getD 3 W.none;
      let min := l26.getD 4 W.none;
      let sec := l26.getD 5 W.none;
      let tz := l26.getD 6 W.none;
      after x27 := W.call "_str2time(_, _, _, _, _, _, _)" [day, mon, yr, hr, min, sec, tz];
      gives x27
    else
      gives W.none
theorem http2time_only : Only (fun a s R => Http2timeIs W a s (Ret R) (Err R)) (http2time W) := by same_n http2time Http2timeIs

/-- `iso2time`: The text without white space at its left is given to ISO_DATE_RE: None without a match, else `_str2time` of its first seven groups, where year, month and day are the first three; the eighth is not used. -/
def Iso2timeIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let text := a;
  after x1 := W.call "_.lstrip()" [text];
  let text := x1;
  after x2 := W.call "[_]" [W.none];
  after x3 := W.call "_ * _" [x2, (W.int 7)];
  after l4 := unp W 7 x3;
  let day := l4.getD 0 W.none;
  let mon := l4.getD 1 W.none;
  let yr := l4.getD 2 W.none;
  let hr := l4.getD 3 W.none;
  let min := l4.getD 4 W.none;
  let sec := l4.getD 5 W.none;
  let tz := l4.getD 6 W.none;
  after x5 := W.call "ISO_DATE_RE.search(_)" [text];
  let m := x5;
  if (!W.isNone m) = true then
    after x6 := W.call "_.groups()" [m];
    after l7 := unp W 8 x6;
    let yr := l7.getD 0 W.none;
    let mon := l7.getD 1 W.none;
    let day := l7.getD 2 W.none;
    let hr := l7.getD 3 W.none;
    let min := l7.getD 4 W.none;
    let sec := l7.getD 5 W.none;
    let tz := l7.getD 6 W.none;
    let x_ := l7.getD 7 W.none;
    after x8 := W.call "_str2time(_, _, _, _, _, _, _)" [day, mon, yr, hr, min, sec, tz];
    gives x8
  else
    gives W.none
theorem iso2time_only : Only (fun a s R => Iso2timeIs W a s (Ret R) (Err R)) (iso2time W) := by same_n iso2time Iso2timeIs
end
end PyLean.CoreLibs.NetMod
