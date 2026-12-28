import PyLean.CoreLibs.NetMod.RpFile

/-! Lib/urllib/robotparser.py, CPython 3.15.2: what each function returns, raises, changes and calls, for every outside -/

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

/-- `RobotFileParser.__init__`: New empty `entries`, `groups` and `sitemaps`; `default_entry` None, `disallow_all` and `allow_all` False; `set_url(url)`; then `last_checked` 0. -/
def RpInitIs (a : O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1;
  let url := a.2.getD (W.s "");
  after x1 := W.call "[]" [];
  put "entries" self x1;
  after x2 := W.call "{}" [];
  put "groups" self x2;
  after x3 := W.call "[]" [];
  put "sitemaps" self x3;
  put "default_entry" self W.none;
  put "disallow_all" self (W.bool false);
  put "allow_all" self (W.bool false);
  then! W.call "_.set_url(_)" [self, url];
  put "last_checked" self (W.int 0);
  gives W.none
theorem rpInit_only : Only (fun a s R => RpInitIs W a s (Ret R) (Err R)) (rpInit W) := by same_n rpInit RpInitIs

/-- `RobotFileParser.mtime`: `last_checked`. -/
def RpMtimeIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a;
  after x1 := W.attr "last_checked" self;
  gives x1
theorem rpMtime_only : Only (fun a s R => RpMtimeIs W a s (Ret R) (Err R)) (rpMtime W) := by same_n rpMtime RpMtimeIs

/-- `RobotFileParser.modified`: `last_checked` is `time.time()`; None. -/
def RpModifiedIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a;
  after time := W.call "import time" [];
  after x1 := W.call "_.time()" [time];
  put "last_checked" self x1;
  gives W.none
theorem rpModified_only : Only (fun a s R => RpModifiedIs W a s (Ret R) (Err R)) (rpModified W) := by same_n rpModified RpModifiedIs

/-- `RobotFileParser.set_url`: `url` is set; `host` and `path` are the second and third part of its `urlsplit`. -/
def RpSetUrlIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1;
  let url := a.2;
  put "url" self url;
  after x1 := W.call "urllib.parse.urlsplit(_)" [url];
  after x2 := W.call "_[_:_]" [x1, (W.int 1), (W.int 3)];
  after l3 := unp W 2 x2;
  put "host" self (l3.getD 0 W.none);
  put "path" self (l3.getD 1 W.none);
  gives W.none
theorem rpSetUrl_only : Only (fun a s R => RpSetUrlIs W a s (Ret R) (Err R)) (rpSetUrl W) := by same_n rpSetUrl RpSetUrlIs

/-- `RobotFileParser.read`: The url is opened. An HTTPError with the code 401 or 403 sets `disallow_all`, another from 400 to 499 `allow_all`, one from 500 to 599 `disallow_all`, and is closed; other exceptions go on. Else all of it is read, decoded from UTF-8 with surrogateescape, split into lines and given to `parse`. -/
def RpReadIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a;
  let fine := (W.bool false);
  Join (fun (r1 : O × O) s =>
    let f := r1.1;
    let fine := r1.2;
    after c2 := W.truth fine;
    if c2 = true then
      after x3 := W.call "_.read()" [f];
      let raw := x3;
      after x4 := W.call "_.decode(_, _)" [raw, (W.s "utf-8"), (W.s "surrogateescape")];
      after x5 := W.call "_.splitlines()" [x4];
      then! W.call "_.parse(_)" [self, x5];
      gives W.none
    else
      gives W.none) fun k =>
    Handle (fun (e6 : O) s =>
      if (W.isExc "urllib.error.HTTPError" e6) = true then
        let err := e6;
        Join (fun (r7 : Unit) s =>
          then! W.call "_.close()" [err];
          k (W.none, fine) s) fun k =>
          after x9 := W.attr "code" err;
          after c8 := W.test "_ in _" [x9, (W.tup [(W.int 401), (W.int 403)])];
          if c8 = true then
            put "disallow_all" self (W.bool true);
            k () s
          else
            Join (fun (r10 : Unit) s =>
              k () s) fun k =>
              Join (fun (b13 : Bool) s =>
                if b13 = true then
                  put "allow_all" self (W.bool true);
                  k () s
                else
                  Join (fun (r14 : Unit) s =>
                    k () s) fun k =>
                    Join (fun (b17 : Bool) s =>
                      if b17 = true then
                        put "disallow_all" self (W.bool true);
                        k () s
                      else
                        k () s) fun k =>
                      after x18 := W.attr "code" err;
                      after c15 := W.test "_ <= _" [(W.int 500), x18];
                      if c15 = true then
                        after c16 := W.test "_ < _" [x18, (W.int 600)];
                        k c16 s
                      else
                        k false s) fun k =>
                after x19 := W.attr "code" err;
                after c11 := W.test "_ <= _" [(W.int 400), x19];
                if c11 = true then
                  after c12 := W.test "_ < _" [x19, (W.int 500)];
                  k c12 s
                else
                  k false s
      else
        h e6 s) fun h =>
      after x20 := W.attr "url" self;
      after x21 := W.call "urllib.request.urlopen(_)" [x20];
      let f := x21;
      let fine := (W.bool true);
      k (f, fine) s
theorem rpRead_only : Only (fun a s R => RpReadIs W a s (Ret R) (Err R)) (rpRead W) := by same_n rpRead RpReadIs

/-- `RobotFileParser._add_entry`: The entry is appended to `entries`; for each of its agents, in lower case, it is the group of that name, or merged behind the group that is there. -/
def RpAddEntryIs (n : Nat) (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1;
  let entry := a.2;
  after x1 := W.attr "entries" self;
  then! W.call "_.append(_)" [x1, entry];
  after x2 := W.attr "useragents" entry;
  Join (fun (r4 : Unit) s =>
    gives W.none) fun k =>
    OverE W h n x2 () (fun (st : Unit) i3 s k =>
      let agent := i3;
      after x5 := W.call "_.lower()" [agent];
      let agent := x5;
      Join (fun (r6 : Unit) s =>
        k (.inl ()) s) fun k =>
        after x8 := W.attr "groups" self;
        after c7 := W.test "_ in _" [agent, x8];
        if (!c7) = true then
          after x9 := W.attr "groups" self;
          then! W.call "_[_] = _" [x9, agent, entry];
          k () s
        else
          after x10 := W.attr "groups" self;
          after x11 := W.call "_[_]" [x10, agent];
          after x12 := W.call "merge_entries(_, _)" [x11, entry];
          after x13 := W.attr "groups" self;
          then! W.call "_[_] = _" [x13, agent, x12];
          k () s) (fun st => st) s k
theorem rpAddEntry_only (n : Nat) : Only (fun a s R => RpAddEntryIs W n a s (Ret R) (Err R)) (rpAddEntry W n) := by same_n rpAddEntry RpAddEntryIs

/-- `RobotFileParser.parse`: `modified()` first. Each line loses what is after '#' and white space at its ends; empty ones are left out; it is split at the first ':', the name in lower case. 'user-agent' after rules begins a new entry, after adding the old one, and adds the name. 'disallow' and 'allow' add a RuleLine to the entry, unless it is a ValueError; 'crawl-delay' sets the delay if it is decimal; 'request-rate' the rate if it is two decimals with '/'; these four only after a 'user-agent', and they count as rules even if they are bad. 'sitemap' is kept in any state. The last entry is added if there was a 'user-agent'. -/
def RpParseIs (n : Nat) (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1;
  let lines := a.2;
  after x1 := W.call "[]" [];
  let entries := x1;
  let state := (W.int 0);
  after x2 := W.call "Entry()" [];
  let entry := x2;
  then! W.call "_.modified()" [self];
  Join (fun (r4 : O × O) s =>
    let entry := r4.1;
    let state := r4.2;
    after c5 := W.test "_ != _" [state, (W.int 0)];
    if c5 = true then
      then! W.call "_._add_entry(_)" [self, entry];
      gives W.none
    else
      gives W.none) fun k =>
    OverE W h n lines (entry, state) (fun (st : O × O) i3 s k =>
      let entry := st.1;
      let state := st.2;
      let line := i3;
      after x6 := W.call "_.find(_)" [line, (W.s "#")];
      let i := x6;
      Join (fun (r7 : O) s =>
        let line := r7;
        after x8 := W.call "_.strip()" [line];
        let line := x8;
        after c9 := W.truth line;
        if (!c9) = true then
          k (.inl (entry, state)) s
        else
          after x10 := W.call "_.split(_, _)" [line, (W.s ":"), (W.int 1)];
          let line := x10;
          Join (fun (r11 : O × O × O × O) s =>
            let entry := r11.1;
            let product_token := r11.2.1;
            let state := r11.2.2.1;
            let numbers := r11.2.2.2;
            k (.inl (entry, state)) s) fun k =>
            after x13 := W.call "len(_)" [line];
            after c12 := W.test "_ == _" [x13, (W.int 2)];
            if c12 = true then
              after x14 := W.call "_[_]" [line, (W.int 0)];
              after x15 := W.call "_.strip()" [x14];
              after x16 := W.call "_.lower()" [x15];
              then! W.call "_[_] = _" [line, (W.int 0), x16];
              after x17 := W.call "_[_]" [line, (W.int 1)];
              after x18 := W.call "_.strip()" [x17];
              then! W.call "_[_] = _" [line, (W.int 1), x18];
              Join (fun (r19 : O × O × O × O) s =>
                let entry := r19.1;
                let product_token := r19.2.1;
                let state := r19.2.2.1;
                let numbers := r19.2.2.2;
                k (entry, product_token, state, numbers) s) fun k =>
                after x21 := W.call "_[_]" [line, (W.int 0)];
                after c20 := W.test "_ == _" [x21, (W.s "user-agent")];
                if c20 = true then
                  Join (fun (r22 : O) s =>
                    let entry := r22;
                    after x23 := W.call "_[_]" [line, (W.int 1)];
                    let product_token := x23;
                    after x24 := W.attr "useragents" entry;
                    then! W.call "_.append(_)" [x24, product_token];
                    let state := (W.int 1);
                    k (entry, product_token, state, W.none) s) fun k =>
                    after c25 := W.test "_ == _" [state, (W.int 2)];
                    if c25 = true then
                      then! W.call "_._add_entry(_)" [self, entry];
                      after x26 := W.call "Entry()" [];
                      let entry := x26;
                      k entry s
                    else
                      k entry s
                else
                  Join (fun (r27 : O × O) s =>
                    let state := r27.1;
                    let numbers := r27.2;
                    k (entry, W.none, state, numbers) s) fun k =>
                    after x29 := W.call "_[_]" [line, (W.int 0)];
                    after c28 := W.test "_ == _" [x29, (W.s "disallow")];
                    if c28 = true then
                      Join (fun (r30 : O) s =>
                        let state := r30;
                        k (state, W.none) s) fun k =>
                        after c31 := W.test "_ != _" [state, (W.int 0)];
                        if c31 = true then
                          let state := (W.int 2);
                          Join (fun (r32 : Unit) s =>
                            k state s) fun k =>
                            Handle (fun (e33 : O) s =>
                              if (W.isExc "ValueError" e33) = true then
                                k () s
                              else
                                h e33 s) fun h =>
                              after x34 := W.attr "rulelines" entry;
                              after x35 := W.call "_[_]" [line, (W.int 1)];
                              after x36 := W.call "RuleLine(_, _)" [x35, (W.bool false)];
                              then! W.call "_.append(_)" [x34, x36];
                              k () s
                        else
                          k state s
                    else
                      Join (fun (r37 : O × O) s =>
                        let state := r37.1;
                        let numbers := r37.2;
                        k (state, numbers) s) fun k =>
                        after x39 := W.call "_[_]" [line, (W.int 0)];
                        after c38 := W.test "_ == _" [x39, (W.s "allow")];
                        if c38 = true then
                          Join (fun (r40 : O) s =>
                            let state := r40;
                            k (state, W.none) s) fun k =>
                            after c41 := W.test "_ != _" [state, (W.int 0)];
                            if c41 = true then
                              let state := (W.int 2);
                              Join (fun (r42 : Unit) s =>
                                k state s) fun k =>
                                Handle (fun (e43 : O) s =>
                                  if (W.isExc "ValueError" e43) = true then
                                    k () s
                                  else
                                    h e43 s) fun h =>
                                  after x44 := W.attr "rulelines" entry;
                                  after x45 := W.call "_[_]" [line, (W.int 1)];
                                  after x46 := W.call "RuleLine(_, _)" [x45, (W.bool true)];
                                  then! W.call "_.append(_)" [x44, x46];
                                  k () s
                            else
                              k state s
                        else
                          Join (fun (r47 : O × O) s =>
                            let state := r47.1;
                            let numbers := r47.2;
                            k (state, numbers) s) fun k =>
                            after x49 := W.call "_[_]" [line, (W.int 0)];
                            after c48 := W.test "_ == _" [x49, (W.s "crawl-delay")];
                            if c48 = true then
                              Join (fun (r50 : O) s =>
                                let state := r50;
                                k (state, W.none) s) fun k =>
                                after c51 := W.test "_ != _" [state, (W.int 0)];
                                if c51 = true then
                                  Join (fun (r52 : Unit) s =>
                                    let state := (W.int 2);
                                    k state s) fun k =>
                                    after x53 := W.call "_[_]" [line, (W.int 1)];
                                    after x54 := W.call "_.strip()" [x53];
                                    after x55 := W.call "_.isdecimal()" [x54];
                                    after c56 := W.truth x55;
                                    if c56 = true then
                                      after x57 := W.call "_[_]" [line, (W.int 1)];
                                      after x58 := W.call "int(_)" [x57];
                                      put "delay" entry x58;
                                      k () s
                                    else
                                      k () s
                                else
                                  k state s
                            else
                              Join (fun (r59 : O × O) s =>
                                let numbers := r59.1;
                                let state := r59.2;
                                k (state, numbers) s) fun k =>
                                after x61 := W.call "_[_]" [line, (W.int 0)];
                                after c60 := W.test "_ == _" [x61, (W.s "request-rate")];
                                if c60 = true then
                                  Join (fun (r62 : O × O) s =>
                                    let numbers := r62.1;
                                    let state := r62.2;
                                    k (numbers, state) s) fun k =>
                                    after c63 := W.test "_ != _" [state, (W.int 0)];
                                    if c63 = true then
                                      after x64 := W.call "_[_]" [line, (W.int 1)];
                                      after x65 := W.call "_.split(_)" [x64, (W.s "/")];
                                      let numbers := x65;
                                      Join (fun (r66 : Unit) s =>
                                        let state := (W.int 2);
                                        k (numbers, state) s) fun k =>
                                        Join (fun (b67 : Bool) s =>
                                          if b67 = true then
                                            after x68 := W.call "_[_]" [numbers, (W.int 0)];
                                            after x69 := W.call "int(_)" [x68];
                                            after x70 := W.call "_[_]" [numbers, (W.int 1)];
                                            after x71 := W.call "int(_)" [x70];
                                            after x72 := W.call "RequestRate(_, _)" [x69, x71];
                                            put "req_rate" entry x72;
                                            k () s
                                          else
                                            k () s) fun k =>
                                          after x74 := W.call "len(_)" [numbers];
                                          after c73 := W.test "_ == _" [x74, (W.int 2)];
                                          if c73 = true then
                                            after x75 := W.call "_[_]" [numbers, (W.int 0)];
                                            after x76 := W.call "_.strip()" [x75];
                                            after x77 := W.call "_.isdecimal()" [x76];
                                            after c78 := W.truth x77;
                                            if c78 = true then
                                              after x79 := W.call "_[_]" [numbers, (W.int 1)];
                                              after x80 := W.call "_.strip()" [x79];
                                              after x81 := W.call "_.isdecimal()" [x80];
                                              after c82 := W.truth x81;
                                              k c82 s
                                            else
                                              k false s
                                          else
                                            k false s
                                    else
                                      k (W.none, state) s
                                else
                                  Join (fun (r83 : Unit) s =>
                                    k (W.none, state) s) fun k =>
                                    after x85 := W.call "_[_]" [line, (W.int 0)];
                                    after c84 := W.test "_ == _" [x85, (W.s "sitemap")];
                                    if c84 = true then
                                      after x86 := W.attr "sitemaps" self;
                                      after x87 := W.call "_[_]" [line, (W.int 1)];
                                      then! W.call "_.append(_)" [x86, x87];
                                      k () s
                                    else
                                      k () s
            else
              k (entry, W.none, state, W.none) s) fun k =>
        after c88 := W.test "_ >= _" [i, (W.int 0)];
        if c88 = true then
          after x89 := W.call "_[:_]" [line, i];
          let line := x89;
          k line s
        else
          k line s) (fun st => st) s k
theorem rpParse_only (n : Nat) : Only (fun a s R => RpParseIs W n a s (Ret R) (Err R)) (rpParse W n) := by same_n rpParse RpParseIs

/-- `RobotFileParser._find_entry`: The group of the whole name in lower case, if there is one that is not None; else the first group that `applies_to` the name; else the group '*', or None. -/
def RpFindEntryIs (n : Nat) (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1;
  let useragent := a.2;
  after x1 := W.attr "groups" self;
  after x2 := W.call "_.lower()" [useragent];
  after x3 := W.call "_.get(_)" [x1, x2];
  let entry := x3;
  if (!W.isNone entry) = true then
    gives entry
  else
    after x4 := W.attr "groups" self;
    after x5 := W.call "_.values()" [x4];
    Join (fun (r7 : O ⊕ O) s =>
      SumE r7 (fun v8 s =>
        let entry := v8;
        after x10 := W.attr "groups" self;
        after x11 := W.call "_.get(_)" [x10, (W.s "*")];
        gives x11) (fun v9 s =>
        gives v9) s) fun k =>
      OverE W h n x5 entry (fun (st : O) i6 s k =>
        let entry := st;
        let entry := i6;
        after x12 := W.call "_.applies_to(_)" [entry, useragent];
        after c13 := W.truth x12;
        if c13 = true then
          k (.inr (.inr entry)) s
        else
          k (.inl entry) s) (fun st => (.inl st)) s k
theorem rpFindEntry_only (n : Nat) : Only (fun a s R => RpFindEntryIs W n a s (Ret R) (Err R)) (rpFindEntry W n) := by same_n rpFindEntry RpFindEntryIs

/-- `RobotFileParser.can_fetch`: False if `disallow_all`; True if `allow_all`; False if nothing was read. The url without scheme and host is normalized, '/' if it is empty. '/robots.txt' is allowed. Without an entry for the agent True, else what its `allowance` says. -/
def RpCanFetchIs (a : O × O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1;
  let useragent := a.2.1;
  let url := a.2.2;
  after x1 := W.attr "disallow_all" self;
  after c2 := W.truth x1;
  if c2 = true then
    gives (W.bool false)
  else
    after x3 := W.attr "allow_all" self;
    after c4 := W.truth x3;
    if c4 = true then
      gives (W.bool true)
    else
      after x5 := W.attr "last_checked" self;
      after c6 := W.truth x5;
      if (!c6) = true then
        gives (W.bool false)
      else
        after x7 := W.call "urllib.parse._urlsplit(_, _)" [url, (W.s "")];
        let parsed_url := x7;
        after x8 := W.call "_[_:]" [parsed_url, (W.int 2)];
        after x9 := W.call "urllib.parse._urlunsplit(_, _, *_)" [W.none, W.none, x8];
        let url := x9;
        after x10 := W.call "normalize_uri(_)" [url];
        let url := x10;
        Join (fun (r11 : O) s =>
          let url := r11;
          after c12 := W.test "_ == _" [url, (W.s "/robots.txt")];
          if c12 = true then
            gives (W.bool true)
          else
            after x13 := W.call "_._find_entry(_)" [self, useragent];
            let entry := x13;
            if (W.isNone entry) = true then
              gives (W.bool true)
            else
              after x14 := W.call "_.allowance(_)" [entry, url];
              gives x14) fun k =>
          after c15 := W.truth url;
          if (!c15) = true then
            let url := (W.s "/");
            k url s
          else
            k url s
theorem rpCanFetch_only : Only (fun a s R => RpCanFetchIs W a s (Ret R) (Err R)) (rpCanFetch W) := by same_n rpCanFetch RpCanFetchIs

/-- `RobotFileParser.crawl_delay`: None if `mtime()` is false or there is no entry for the agent; else its `delay`. -/
def RpCrawlDelayIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1;
  let useragent := a.2;
  after x1 := W.call "_.mtime()" [self];
  after c2 := W.truth x1;
  if (!c2) = true then
    gives W.none
  else
    after x3 := W.call "_._find_entry(_)" [self, useragent];
    let entry := x3;
    if (W.isNone entry) = true then
      gives W.none
    else
      after x4 := W.attr "delay" entry;
      gives x4
theorem rpCrawlDelay_only : Only (fun a s R => RpCrawlDelayIs W a s (Ret R) (Err R)) (rpCrawlDelay W) := by same_n rpCrawlDelay RpCrawlDelayIs

/-- `RobotFileParser.request_rate`: None if `mtime()` is false or there is no entry for the agent; else its `req_rate`. -/
def RpRequestRateIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1;
  let useragent := a.2;
  after x1 := W.call "_.mtime()" [self];
  after c2 := W.truth x1;
  if (!c2) = true then
    gives W.none
  else
    after x3 := W.call "_._find_entry(_)" [self, useragent];
    let entry := x3;
    if (W.isNone entry) = true then
      gives W.none
    else
      after x4 := W.attr "req_rate" entry;
      gives x4
theorem rpRequestRate_only : Only (fun a s R => RpRequestRateIs W a s (Ret R) (Err R)) (rpRequestRate W) := by same_n rpRequestRate RpRequestRateIs

/-- `RobotFileParser.site_maps`: `sitemaps`, None for an empty list. -/
def RpSiteMapsIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a;
  after x1 := W.attr "sitemaps" self;
  after c2 := W.truth x1;
  if (!c2) = true then
    gives W.none
  else
    after x3 := W.attr "sitemaps" self;
    gives x3
theorem rpSiteMaps_only : Only (fun a s R => RpSiteMapsIs W a s (Ret R) (Err R)) (rpSiteMaps W) := by same_n rpSiteMaps RpSiteMapsIs

/-- `RobotFileParser.__str__`: The texts of the entries, and of the default entry if there is one, that are not empty, joined with an empty line. -/
def RpStrIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a;
  after x1 := W.attr "entries" self;
  let entries := x1;
  Join (fun (r2 : O) s =>
    let entries := r2;
    after x3 := W.call "map(_, _)" [(W.glob "str"), entries];
    after x4 := W.call "filter(_, _)" [W.none, x3];
    after x5 := W.call "'\\n\\n'.join(_)" [x4];
    gives x5) fun k =>
    after x6 := W.attr "default_entry" self;
    if (!W.isNone x6) = true then
      after x7 := W.attr "default_entry" self;
      after x8 := W.call "[_]" [x7];
      after x9 := W.call "_ + _" [entries, x8];
      let entries := x9;
      k entries s
    else
      k entries s
theorem rpStr_only : Only (fun a s R => RpStrIs W a s (Ret R) (Err R)) (rpStr W) := by same_n rpStr RpStrIs
end
end PyLean.CoreLibs.NetMod
