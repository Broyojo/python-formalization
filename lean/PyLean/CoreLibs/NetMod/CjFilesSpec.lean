import PyLean.CoreLibs.NetMod.CjFiles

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

/-- `FileCookieJar.__init__`: `CookieJar.__init__` with the policy; `filename` by `os.fspath` unless it is None; `delayload` as a bool. -/
def FjInitIs (a : O × Option O × Option O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1;
  let filename := a.2.1.getD W.none;
  let delayload := a.2.2.1.getD (W.bool false);
  let policy := a.2.2.2.getD W.none;
  then! W.call "CookieJar.__init__(_, _)" [self, policy];
  Join (fun (r1 : O) s =>
    let filename := r1;
    put "filename" self filename;
    after c2 := W.truth delayload;
    put "delayload" self (W.bool c2);
    gives W.none) fun k =>
    if (!W.isNone filename) = true then
      after x3 := W.call "os.fspath(_)" [filename];
      let filename := x3;
      k filename s
    else
      k filename s
theorem fjInit_only : Only (fun a s R => FjInitIs W a s (Ret R) (Err R)) (fjInit W) := by same_n fjInit FjInitIs

/-- `FileCookieJar.save`: Constant body: NotImplementedError() for all arguments, without a step. -/
def FjSaveIs (a : O × Option O × Option O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1;
  let filename := a.2.1.getD W.none;
  let ignore_discard := a.2.2.1.getD (W.bool false);
  let ignore_expires := a.2.2.2.getD (W.bool false);
  h (W.exc "NotImplementedError" []) s
theorem fjSave_only : Only (fun a s R => FjSaveIs W a s (Ret R) (Err R)) (fjSave W) := by same_n fjSave FjSaveIs

/-- `FileCookieJar.load`: The file is `filename`, or for None `self.filename`; if that is None too, ValueError(MISSING_FILENAME_TEXT). It is opened to read as text, `_really_load` is called with it, the name and the two flags, and it is closed in any case. -/
def FjLoadIs (a : O × Option O × Option O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1;
  let filename := a.2.1.getD W.none;
  let ignore_discard := a.2.2.1.getD (W.bool false);
  let ignore_expires := a.2.2.2.getD (W.bool false);
  Join (fun (r1 : O) s =>
    let filename := r1;
    after x2 := W.call "open(_)" [filename];
    Join (fun (r3 : Unit) s =>
      gives W.none) fun k =>
      WithE W h x2 s k fun f s k h =>
        then! W.call "_._really_load(_, _, _, _)" [self, f, filename, ignore_discard, ignore_expires];
        k () s) fun k =>
    if (W.isNone filename) = true then
      after x4 := W.attr "filename" self;
      if (!W.isNone x4) = true then
        after x5 := W.attr "filename" self;
        let filename := x5;
        k filename s
      else
        h (W.exc "ValueError" [(W.glob "MISSING_FILENAME_TEXT")]) s
    else
      k filename s
theorem fjLoad_only : Only (fun a s R => FjLoadIs W a s (Ret R) (Err R)) (fjLoad W) := by same_n fjLoad FjLoadIs

/-- `FileCookieJar.revert`: The file as in `load`. Under the lock, which is released in any case: a deep copy of `_cookies` is kept, `_cookies` is a new dict, and `load` is called; after an OSError (a LoadError too) `_cookies` is the copy again and the exception goes on. After any other exception `_cookies` stays as `load` left it. -/
def FjRevertIs (a : O × Option O × Option O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1;
  let filename := a.2.1.getD W.none;
  let ignore_discard := a.2.2.1.getD (W.bool false);
  let ignore_expires := a.2.2.2.getD (W.bool false);
  Join (fun (r1 : O) s =>
    let filename := r1;
    after x2 := W.attr "_cookies_lock" self;
    then! W.call "_.acquire()" [x2];
    Join (fun (r3 : Unit) s =>
      gives W.none) fun k =>
      Cleanup (fun k s =>
        after x4 := W.attr "_cookies_lock" self;
        then! W.call "_.release()" [x4];
        k s) (fun k h =>
        after x5 := W.attr "_cookies" self;
        after x6 := W.call "copy.deepcopy(_)" [x5];
        let old_state := x6;
        after x7 := W.call "{}" [];
        put "_cookies" self x7;
        Join (fun (r8 : Unit) s =>
          k () s) fun k =>
          Handle (fun (e9 : O) s =>
            if (W.isExc "OSError" e9) = true then
              put "_cookies" self old_state;
              h e9 s
            else
              h e9 s) fun h =>
            then! W.call "_.load(_, _, _)" [self, filename, ignore_discard, ignore_expires];
            k () s) k h) fun k =>
    if (W.isNone filename) = true then
      after x10 := W.attr "filename" self;
      if (!W.isNone x10) = true then
        after x11 := W.attr "filename" self;
        let filename := x11;
        k filename s
      else
        h (W.exc "ValueError" [(W.glob "MISSING_FILENAME_TEXT")]) s
    else
      k filename s
theorem fjRevert_only : Only (fun a s R => FjRevertIs W a s (Ret R) (Err R)) (fjRevert W) := by same_n fjRevert FjRevertIs

/-- `lwp_cookie_str`: `join_header_words` of one list: name and value, path, domain; port unless None; path_spec, port_spec, domain_dot, secure without a value if true; expires by `time2isoz` if true; discard, comment, commenturl if true; the names of `_rest` in their order, with the text of the value; the version as a text. -/
def LwpCookieStrIs (n : Nat) (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let cookie := a;
  after x1 := W.attr "name" cookie;
  after x2 := W.attr "value" cookie;
  after x3 := W.attr "path" cookie;
  after x4 := W.attr "domain" cookie;
  after x5 := W.call "[_, _, _]" [(W.tup [x1, x2]), (W.tup [(W.s "path"), x3]), (W.tup [(W.s "domain"), x4])];
  let h' := x5;
  Join (fun (r6 : Unit) s =>
    Join (fun (r7 : Unit) s =>
      Join (fun (r8 : Unit) s =>
        Join (fun (r9 : Unit) s =>
          Join (fun (r10 : Unit) s =>
            Join (fun (r11 : Unit) s =>
              Join (fun (r12 : Unit) s =>
                Join (fun (r13 : Unit) s =>
                  Join (fun (r14 : Unit) s =>
                    after x15 := W.attr "_rest" cookie;
                    after x16 := W.call "_.keys()" [x15];
                    after x17 := W.call "sorted(_)" [x16];
                    let keys := x17;
                    Join (fun (r19 : Unit) s =>
                      after x20 := W.attr "version" cookie;
                      after x21 := W.call "str(_)" [x20];
                      then! W.call "_.append(_)" [h', (W.tup [(W.s "version"), x21])];
                      after x22 := W.call "[_]" [h'];
                      after x23 := W.call "join_header_words(_)" [x22];
                      gives x23) fun k =>
                      OverE W h n keys () (fun (st : Unit) i18 s k =>
                        let k' := i18;
                        after x24 := W.attr "_rest" cookie;
                        after x25 := W.call "_[_]" [x24, k'];
                        after x26 := W.call "str(_)" [x25];
                        then! W.call "_.append(_)" [h', (W.tup [k', x26])];
                        k (.inl ()) s) (fun st => st) s k) fun k =>
                    after x27 := W.attr "comment_url" cookie;
                    after c28 := W.truth x27;
                    if c28 = true then
                      after x29 := W.attr "comment_url" cookie;
                      then! W.call "_.append(_)" [h', (W.tup [(W.s "commenturl"), x29])];
                      k () s
                    else
                      k () s) fun k =>
                  after x30 := W.attr "comment" cookie;
                  after c31 := W.truth x30;
                  if c31 = true then
                    after x32 := W.attr "comment" cookie;
                    then! W.call "_.append(_)" [h', (W.tup [(W.s "comment"), x32])];
                    k () s
                  else
                    k () s) fun k =>
                after x33 := W.attr "discard" cookie;
                after c34 := W.truth x33;
                if c34 = true then
                  then! W.call "_.append(_)" [h', (W.tup [(W.s "discard"), W.none])];
                  k () s
                else
                  k () s) fun k =>
              after x35 := W.attr "expires" cookie;
              after c36 := W.truth x35;
              if c36 = true then
                after x37 := W.attr "expires" cookie;
                after x38 := W.call "float(_)" [x37];
                after x39 := W.call "time2isoz(_)" [x38];
                then! W.call "_.append(_)" [h', (W.tup [(W.s "expires"), x39])];
                k () s
              else
                k () s) fun k =>
            after x40 := W.attr "secure" cookie;
            after c41 := W.truth x40;
            if c41 = true then
              then! W.call "_.append(_)" [h', (W.tup [(W.s "secure"), W.none])];
              k () s
            else
              k () s) fun k =>
          after x42 := W.attr "domain_initial_dot" cookie;
          after c43 := W.truth x42;
          if c43 = true then
            then! W.call "_.append(_)" [h', (W.tup [(W.s "domain_dot"), W.none])];
            k () s
          else
            k () s) fun k =>
        after x44 := W.attr "port_specified" cookie;
        after c45 := W.truth x44;
        if c45 = true then
          then! W.call "_.append(_)" [h', (W.tup [(W.s "port_spec"), W.none])];
          k () s
        else
          k () s) fun k =>
      after x46 := W.attr "path_specified" cookie;
      after c47 := W.truth x46;
      if c47 = true then
        then! W.call "_.append(_)" [h', (W.tup [(W.s "path_spec"), W.none])];
        k () s
      else
        k () s) fun k =>
    after x48 := W.attr "port" cookie;
    if (!W.isNone x48) = true then
      after x49 := W.attr "port" cookie;
      then! W.call "_.append(_)" [h', (W.tup [(W.s "port"), x49])];
      k () s
    else
      k () s
theorem lwpCookieStr_only (n : Nat) : Only (fun a s R => LwpCookieStrIs W n a s (Ret R) (Err R)) (lwpCookieStr W n) := by same_n lwpCookieStr LwpCookieStrIs

/-- `LWPCookieJar.as_lwp_str`: A line 'Set-Cookie3: ' and `lwp_cookie_str` for each cookie, and an empty one at the end; without those to be discarded unless `ignore_discard`, and those expired at one time unless `ignore_expires`. -/
def LwpAsStrIs (n : Nat) (a : O × Option O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1;
  let ignore_discard := a.2.1.getD (W.bool true);
  let ignore_expires := a.2.2.getD (W.bool true);
  after x1 := W.call "time.time()" [];
  let now := x1;
  after x2 := W.call "[]" [];
  let r' := x2;
  Join (fun (r4 : Unit) s =>
    after x5 := W.call "[_]" [(W.s "")];
    after x6 := W.call "_ + _" [r', x5];
    after x7 := W.call "'\\n'.join(_)" [x6];
    gives x7) fun k =>
    OverE W h n self () (fun (st : Unit) i3 s k =>
      let cookie := i3;
      Join (fun (b8 : Bool) s =>
        if b8 = true then
          k (.inl ()) s
        else
          Join (fun (b9 : Bool) s =>
            if b9 = true then
              k (.inl ()) s
            else
              after x10 := W.call "lwp_cookie_str(_)" [cookie];
              after x11 := W.call "'Set-Cookie3: %s' % _" [x10];
              then! W.call "_.append(_)" [r', x11];
              k (.inl ()) s) fun k =>
            after c12 := W.truth ignore_expires;
            if (!c12) = true then
              after x13 := W.call "_.is_expired(_)" [cookie, now];
              after c14 := W.truth x13;
              k c14 s
            else
              k false s) fun k =>
        after c15 := W.truth ignore_discard;
        if (!c15) = true then
          after x16 := W.attr "discard" cookie;
          after c17 := W.truth x16;
          k c17 s
        else
          k false s) (fun st => st) s k
theorem lwpAsStr_only (n : Nat) : Only (fun a s R => LwpAsStrIs W n a s (Ret R) (Err R)) (lwpAsStr W n) := by same_n lwpAsStr LwpAsStrIs

/-- `LWPCookieJar.save`: The file as in `load`; it is made or cut to nothing with the mode 0o600, gets '#LWP-Cookies-2.0' and the text of `as_lwp_str` with the two flags, and is closed in any case. -/
def LwpSaveIs (a : O × Option O × Option O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1;
  let filename := a.2.1.getD W.none;
  let ignore_discard := a.2.2.1.getD (W.bool false);
  let ignore_expires := a.2.2.2.getD (W.bool false);
  Join (fun (r1 : O) s =>
    let filename := r1;
    after x2 := W.call "_ | _" [(W.glob "os.O_CREAT"), (W.glob "os.O_WRONLY")];
    after x3 := W.call "_ | _" [x2, (W.glob "os.O_TRUNC")];
    after x4 := W.call "os.open(_, _, _)" [filename, x3, (W.int 384)];
    after x5 := W.call "os.fdopen(_, _)" [x4, (W.s "w")];
    Join (fun (r6 : Unit) s =>
      gives W.none) fun k =>
      WithE W h x5 s k fun f s k h =>
        then! W.call "_.write(_)" [f, (W.s "#LWP-Cookies-2.0\n")];
        after x7 := W.call "_.as_lwp_str(_, _)" [self, ignore_discard, ignore_expires];
        then! W.call "_.write(_)" [f, x7];
        k () s) fun k =>
    if (W.isNone filename) = true then
      after x8 := W.attr "filename" self;
      if (!W.isNone x8) = true then
        after x9 := W.attr "filename" self;
        let filename := x9;
        k filename s
      else
        h (W.exc "ValueError" [(W.glob "MISSING_FILENAME_TEXT")]) s
    else
      k filename s
theorem lwpSave_only : Only (fun a s R => LwpSaveIs W a s (Ret R) (Err R)) (lwpSave W) := by same_n lwpSave LwpSaveIs

/-- `LWPCookieJar._really_load`: A first line without the magic text is a LoadError. Each line up to '' that starts with 'Set-Cookie3:' is split into words; the first pair is name and value; the five flags are False unless given, and True without a value; known keys are made lower case, others go to `rest`. `expires` is read by `iso2time`; without a time the cookie is to be discarded. It is specified for its domain if that starts with '.'. It is set unless it is to be discarded or expired and that is not ignored. An OSError goes on; another Exception is a warning and a LoadError with file name and line; before a first line is read that is an UnboundLocalError. -/
def LwpReallyLoadIs (n : Nat) (a : O × O × O × O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1;
  let f := a.2.1;
  let filename := a.2.2.1;
  let ignore_discard := a.2.2.2.1;
  let ignore_expires := a.2.2.2.2;
  after x1 := W.call "_.readline()" [f];
  let magic := x1;
  after x2 := W.attr "magic_re" self;
  after x3 := W.call "_.search(_)" [x2, magic];
  after c4 := W.truth x3;
  if (!c4) = true then
    after x5 := W.call "'%r does not look like a Set-Cookie3 (LWP) format file' % _" [filename];
    let msg := x5;
    h (W.exc "LoadError" [msg]) s
  else
    after x6 := W.call "time.time()" [];
    let now := x6;
    let header := (W.s "Set-Cookie3:");
    let boolean_attrs := (W.tup [(W.s "port_spec"), (W.s "path_spec"), (W.s "domain_dot"), (W.s "secure"), (W.s "discard")]);
    let value_attrs := (W.tup [(W.s "version"), (W.s "port"), (W.s "path"), (W.s "domain"), (W.s "expires"), (W.s "comment"), (W.s "commenturl")]);
    let line := W.none;
    let bound := (W.bool false);
    Join (fun (r7 : O × O) s =>
      let line := r7.1;
      let bound := r7.2;
      gives W.none) fun k =>
      While W h (fun (st : O × O) s k =>
        let line := st.1;
        let bound := st.2;
        Join (fun (r8 : O) s =>
          let line2 := r8;
          let line := line2;
          let bound := (W.bool true);
          Join (fun (r9 : O ⊕ O ⊕ O) s =>
            SumE r9 (fun v10 s =>
              let line2 := v10;
              let line := line2;
              Join (fun (r12 : O × O × O × O × O × O × O × O × O × O × O × O × O × O) s =>
                let data := r12.1;
                let name := r12.2.1;
                let value := r12.2.2.1;
                let standard := r12.2.2.2.1;
                let rest := r12.2.2.2.2.1;
                let k' := r12.2.2.2.2.2.1;
                let v := r12.2.2.2.2.2.2.1;
                let lc := r12.2.2.2.2.2.2.2.1;
                let h' := r12.2.2.2.2.2.2.2.2.1;
                let expires := r12.2.2.2.2.2.2.2.2.2.1;
                let discard := r12.2.2.2.2.2.2.2.2.2.2.1;
                let domain := r12.2.2.2.2.2.2.2.2.2.2.2.1;
                let domain_specified := r12.2.2.2.2.2.2.2.2.2.2.2.2.1;
                let c := r12.2.2.2.2.2.2.2.2.2.2.2.2.2;
                k (.inl (line, bound)) s) fun k =>
                Handle (fun (e13 : O) s =>
                  if (W.isExc "OSError" e13) = true then
                    h e13 s
                  else
                    if (W.isExc "Exception" e13) = true then
                      then! W.call "_warn_unhandled_exception()" [];
                      after x14 := W.call "'invalid Set-Cookie3 format file %r: %r' % (_, _)" [filename, line];
                      h (W.exc "LoadError" [x14]) s
                    else
                      h e13 s) fun h =>
                  after x15 := W.call "[_]" [line];
                  after x16 := W.call "split_header_words(_)" [x15];
                  Join (fun (r18 : O × O × O × O × O × O × O × O × O × O × O × O × O × O) s =>
                    let data := r18.1;
                    let name := r18.2.1;
                    let value := r18.2.2.1;
                    let standard := r18.2.2.2.1;
                    let rest := r18.2.2.2.2.1;
                    let k' := r18.2.2.2.2.2.1;
                    let v := r18.2.2.2.2.2.2.1;
                    let lc := r18.2.2.2.2.2.2.2.1;
                    let h' := r18.2.2.2.2.2.2.2.2.1;
                    let expires := r18.2.2.2.2.2.2.2.2.2.1;
                    let discard := r18.2.2.2.2.2.2.2.2.2.2.1;
                    let domain := r18.2.2.2.2.2.2.2.2.2.2.2.1;
                    let domain_specified := r18.2.2.2.2.2.2.2.2.2.2.2.2.1;
                    let c := r18.2.2.2.2.2.2.2.2.2.2.2.2.2;
                    k (data, name, value, standard, rest, k', v, lc, h', expires, discard, domain, domain_specified, c) s) fun k =>
                    OverE W h n x16 (W.none, W.none, W.none, W.none, W.none, W.none, W.none, W.none, W.none, W.none, W.none, W.none, W.none, W.none) (fun (st : O × O × O × O × O × O × O × O × O × O × O × O × O × O) i17 s k =>
                      let data := st.1;
                      let name := st.2.1;
                      let value := st.2.2.1;
                      let standard := st.2.2.2.1;
                      let rest := st.2.2.2.2.1;
                      let k' := st.2.2.2.2.2.1;
                      let v := st.2.2.2.2.2.2.1;
                      let lc := st.2.2.2.2.2.2.2.1;
                      let h' := st.2.2.2.2.2.2.2.2.1;
                      let expires := st.2.2.2.2.2.2.2.2.2.1;
                      let discard := st.2.2.2.2.2.2.2.2.2.2.1;
                      let domain := st.2.2.2.2.2.2.2.2.2.2.2.1;
                      let domain_specified := st.2.2.2.2.2.2.2.2.2.2.2.2.1;
                      let c := st.2.2.2.2.2.2.2.2.2.2.2.2.2;
                      let data := i17;
                      after x19 := W.call "_[_]" [data, (W.int 0)];
                      after l20 := unp W 2 x19;
                      let name := l20.getD 0 W.none;
                      let value := l20.getD 1 W.none;
                      after x21 := W.call "{}" [];
                      let standard := x21;
                      after x22 := W.call "{}" [];
                      let rest := x22;
                      Join (fun (r24 : O) s =>
                        let k' := r24;
                        after x25 := W.call "_[_:]" [data, (W.int 1)];
                        Join (fun (r27 : O × O × O) s =>
                          let k' := r27.1;
                          let v := r27.2.1;
                          let lc := r27.2.2;
                          after x28 := W.attr "get" standard;
                          let h' := x28;
                          after x29 := W.call "_(_)" [h', (W.s "expires")];
                          let expires := x29;
                          after x30 := W.call "_(_)" [h', (W.s "discard")];
                          let discard := x30;
                          Join (fun (r31 : O) s =>
                            let expires := r31;
                            Join (fun (r32 : O) s =>
                              let discard := r32;
                              after x33 := W.call "_(_)" [h', (W.s "domain")];
                              let domain := x33;
                              after x34 := W.call "_.startswith(_)" [domain, (W.s ".")];
                              let domain_specified := x34;
                              after x35 := W.call "_(_)" [h', (W.s "version")];
                              after x36 := W.call "_(_)" [h', (W.s "port")];
                              after x37 := W.call "_(_)" [h', (W.s "port_spec")];
                              after x38 := W.call "_(_)" [h', (W.s "domain_dot")];
                              after x39 := W.call "_(_)" [h', (W.s "path")];
                              after x40 := W.call "_(_)" [h', (W.s "path_spec")];
                              after x41 := W.call "_(_)" [h', (W.s "secure")];
                              after x42 := W.call "_(_)" [h', (W.s "comment")];
                              after x43 := W.call "_(_)" [h', (W.s "commenturl")];
                              after x44 := W.call "Cookie(_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _)" [x35, name, value, x36, x37, domain, domain_specified, x38, x39, x40, x41, expires, discard, x42, x43, rest];
                              let c := x44;
                              Join (fun (b45 : Bool) s =>
                                if b45 = true then
                                  k (.inl (data, name, value, standard, rest, k', v, lc, h', expires, discard, domain, domain_specified, c)) s
                                else
                                  Join (fun (b46 : Bool) s =>
                                    if b46 = true then
                                      k (.inl (data, name, value, standard, rest, k', v, lc, h', expires, discard, domain, domain_specified, c)) s
                                    else
                                      then! W.call "_.set_cookie(_)" [self, c];
                                      k (.inl (data, name, value, standard, rest, k', v, lc, h', expires, discard, domain, domain_specified, c)) s) fun k =>
                                    after c47 := W.truth ignore_expires;
                                    if (!c47) = true then
                                      after x48 := W.call "_.is_expired(_)" [c, now];
                                      after c49 := W.truth x48;
                                      k c49 s
                                    else
                                      k false s) fun k =>
                                after c50 := W.truth ignore_discard;
                                if (!c50) = true then
                                  after x51 := W.attr "discard" c;
                                  after c52 := W.truth x51;
                                  k c52 s
                                else
                                  k false s) fun k =>
                              if (W.isNone expires) = true then
                                let discard := (W.bool true);
                                k discard s
                              else
                                k discard s) fun k =>
                            if (!W.isNone expires) = true then
                              after x53 := W.call "iso2time(_)" [expires];
                              let expires := x53;
                              k expires s
                            else
                              k expires s) fun k =>
                          OverE W h n x25 (k', v, lc) (fun (st : O × O × O) i26 s k =>
                            let k' := st.1;
                            let v := st.2.1;
                            let lc := st.2.2;
                            after l54 := unp W 2 i26;
                            let k' := l54.getD 0 W.none;
                            let v := l54.getD 1 W.none;
                            Join (fun (r55 : O) s =>
                              let lc := r55;
                              Join (fun (r56 : O) s =>
                                let k' := r56;
                                Join (fun (r57 : O) s =>
                                  let v := r57;
                                  k (.inl (k', v, lc)) s) fun k =>
                                  after c58 := W.test "_ in _" [k', boolean_attrs];
                                  if c58 = true then
                                    Join (fun (r59 : O) s =>
                                      let v := r59;
                                      then! W.call "_[_] = _" [standard, k', v];
                                      k v s) fun k =>
                                      if (W.isNone v) = true then
                                        let v := (W.bool true);
                                        k v s
                                      else
                                        k v s
                                  else
                                    Join (fun (r60 : Unit) s =>
                                      k v s) fun k =>
                                      after c61 := W.test "_ in _" [k', value_attrs];
                                      if c61 = true then
                                        then! W.call "_[_] = _" [standard, k', v];
                                        k () s
                                      else
                                        then! W.call "_[_] = _" [rest, k', v];
                                        k () s) fun k =>
                                Join (fun (b62 : Bool) s =>
                                  if b62 = true then
                                    let k' := lc;
                                    k k' s
                                  else
                                    k k' s) fun k =>
                                  after c63 := W.test "_ in _" [lc, value_attrs];
                                  if c63 = true then
                                    k true s
                                  else
                                    after c64 := W.test "_ in _" [lc, boolean_attrs];
                                    k c64 s) fun k =>
                              if (!W.isNone k') = true then
                                after x65 := W.call "_.lower()" [k'];
                                let lc := x65;
                                k lc s
                              else
                                let lc := W.none;
                                k lc s) (fun st => st) s k) fun k =>
                        OverE W h n boolean_attrs k' (fun (st : O) i23 s k =>
                          let k' := st;
                          let k' := i23;
                          then! W.call "_[_] = _" [standard, k', (W.bool false)];
                          k (.inl k') s) (fun st => st) s k) (fun st => st) s k) (fun v11 s =>
              SumE v11 (fun v66 s =>
                let line2 := v66;
                k (.inr (line, bound)) s) (fun v67 s =>
                let line2 := v67;
                k (.inl (line, bound)) s) s) s) fun k =>
            Handle (fun (e68 : O) s =>
              if (W.isExc "OSError" e68) = true then
                h e68 s
              else
                if (W.isExc "Exception" e68) = true then
                  then! W.call "_warn_unhandled_exception()" [];
                  after x69 := W.call "'invalid Set-Cookie3 format file %r: %r' % (_, _)" [filename, line];
                  h (W.exc "LoadError" [x69]) s
                else
                  h e68 s) fun h =>
              after c70 := W.test "_ != _" [line, (W.s "")];
              if (!c70) = true then
                k (.inr (.inl line2)) s
              else
                after x71 := W.call "_.startswith(_)" [line, header];
                after c72 := W.truth x71;
                if (!c72) = true then
                  k (.inr (.inr line2)) s
                else
                  after x73 := W.call "len(_)" [header];
                  after x74 := W.call "_[_:]" [line, x73];
                  after x75 := W.call "_.strip()" [x74];
                  let line2 := x75;
                  k (.inl line2) s) fun k =>
          Handle (fun (e76 : O) s =>
            if (W.isExc "OSError" e76) = true then
              h e76 s
            else
              if (W.isExc "Exception" e76) = true then
                then! W.call "_warn_unhandled_exception()" [];
                after c77 := W.truth bound;
                if (!c77) = true then
                  h (W.exc "UnboundLocalError" [(W.s "cannot access local variable 'line' where it is not associated with a value")]) s
                else
                  after x78 := W.call "'invalid Set-Cookie3 format file %r: %r' % (_, _)" [filename, line];
                  h (W.exc "LoadError" [x78]) s
              else
                h e76 s) fun h =>
            after x79 := W.call "_.readline()" [f];
            let line2 := x79;
            k line2 s) n (line, bound) s k
theorem lwpReallyLoad_only (n : Nat) : Only (fun a s R => LwpReallyLoadIs W n a s (Ret R) (Err R)) (lwpReallyLoad W n) := by same_n lwpReallyLoad LwpReallyLoadIs

/-- `MozillaCookieJar._really_load`: A first line that is no match of NETSCAPE_MAGIC_RGX is a LoadError. Each line up to '': '#HttpOnly_' at the start is taken off and kept in `rest`, then a line break at the end; empty lines and those that start with '#' or '$' are left out. It must have seven fields between tabs. An empty name takes the value, which is None then. The second field must be TRUE just if the domain starts with '.', else it is an AssertionError. Without a time, '' or '0', the cookie is to be discarded. It is set unless it is to be discarded or expired and that is not ignored. An OSError goes on; another Exception is a warning and a LoadError with file name and line; before a first line is read that is an UnboundLocalError. -/
def MozReallyLoadIs (n : Nat) (a : O × O × O × O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1;
  let f := a.2.1;
  let filename := a.2.2.1;
  let ignore_discard := a.2.2.2.1;
  let ignore_expires := a.2.2.2.2;
  after x1 := W.call "time.time()" [];
  let now := x1;
  after x2 := W.call "_.readline()" [f];
  after x3 := W.call "NETSCAPE_MAGIC_RGX.match(_)" [x2];
  after c4 := W.truth x3;
  if (!c4) = true then
    after x5 := W.call "'%r does not look like a Netscape format cookies file' % _" [filename];
    h (W.exc "LoadError" [x5]) s
  else
    let line := W.none;
    let bound := (W.bool false);
    Join (fun (r6 : O × O) s =>
      let line := r6.1;
      let bound := r6.2;
      gives W.none) fun k =>
      While W h (fun (st : O × O) s k =>
        let line := st.1;
        let bound := st.2;
        Join (fun (r7 : O) s =>
          let line2 := r7;
          let line := line2;
          let bound := (W.bool true);
          Join (fun (r8 : (O × O) ⊕ (O × O)) s =>
            SumE r8 (fun v9 s =>
              let line2 := v9.1;
              let rest := v9.2;
              let line := line2;
              Join (fun (r11 : O) s =>
                let line2 := r11;
                let line := line2;
                Join (fun (r12 : (O × O × O × O × O × O × O × O × O × O) ⊕ (O × O × O × O × O × O × O × O × O × O)) s =>
                  SumE r12 (fun v13 s =>
                    let domain := v13.1;
                    let domain_specified := v13.2.1;
                    let path := v13.2.2.1;
                    let secure := v13.2.2.2.1;
                    let expires := v13.2.2.2.2.1;
                    let name := v13.2.2.2.2.2.1;
                    let value := v13.2.2.2.2.2.2.1;
                    let initial_dot := v13.2.2.2.2.2.2.2.1;
                    let discard := v13.2.2.2.2.2.2.2.2.1;
                    let c := v13.2.2.2.2.2.2.2.2.2;
                    k (.inl (line, bound)) s) (fun v14 s =>
                    let domain := v14.1;
                    let domain_specified := v14.2.1;
                    let path := v14.2.2.1;
                    let secure := v14.2.2.2.1;
                    let expires := v14.2.2.2.2.1;
                    let name := v14.2.2.2.2.2.1;
                    let value := v14.2.2.2.2.2.2.1;
                    let initial_dot := v14.2.2.2.2.2.2.2.1;
                    let discard := v14.2.2.2.2.2.2.2.2.1;
                    let c := v14.2.2.2.2.2.2.2.2.2;
                    k (.inl (line, bound)) s) s) fun k =>
                  Handle (fun (e15 : O) s =>
                    if (W.isExc "OSError" e15) = true then
                      h e15 s
                    else
                      if (W.isExc "Exception" e15) = true then
                        then! W.call "_warn_unhandled_exception()" [];
                        after x16 := W.call "'invalid Netscape format cookies file %r: %r' % (_, _)" [filename, line];
                        h (W.exc "LoadError" [x16]) s
                      else
                        h e15 s) fun h =>
                    Join (fun (b17 : Bool) s =>
                      if b17 = true then
                        k (.inr (W.none, W.none, W.none, W.none, W.none, W.none, W.none, W.none, W.none, W.none)) s
                      else
                        after x18 := W.call "_.split(_)" [line, (W.s "\t")];
                        after l19 := unp W 7 x18;
                        let domain := l19.getD 0 W.none;
                        let domain_specified := l19.getD 1 W.none;
                        let path := l19.getD 2 W.none;
                        let secure := l19.getD 3 W.none;
                        let expires := l19.getD 4 W.none;
                        let name := l19.getD 5 W.none;
                        let value := l19.getD 6 W.none;
                        after x20 := W.call "_ == _" [secure, (W.s "TRUE")];
                        let secure := x20;
                        after x21 := W.call "_ == _" [domain_specified, (W.s "TRUE")];
                        let domain_specified := x21;
                        Join (fun (r22 : O × O) s =>
                          let name := r22.1;
                          let value := r22.2;
                          after x23 := W.call "_.startswith(_)" [domain, (W.s ".")];
                          let initial_dot := x23;
                          after c24 := W.test "_ == _" [domain_specified, initial_dot];
                          if (!c24) = true then
                            h (W.exc "AssertionError" []) s
                          else
                            let discard := (W.bool false);
                            Join (fun (r25 : O × O) s =>
                              let expires := r25.1;
                              let discard := r25.2;
                              after x26 := W.call "Cookie(_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _)" [(W.int 0), name, value, W.none, (W.bool false), domain, domain_specified, initial_dot, path, (W.bool false), secure, expires, discard, W.none, W.none, rest];
                              let c := x26;
                              Join (fun (b27 : Bool) s =>
                                if b27 = true then
                                  k (.inr (domain, domain_specified, path, secure, expires, name, value, initial_dot, discard, c)) s
                                else
                                  Join (fun (b28 : Bool) s =>
                                    if b28 = true then
                                      k (.inr (domain, domain_specified, path, secure, expires, name, value, initial_dot, discard, c)) s
                                    else
                                      then! W.call "_.set_cookie(_)" [self, c];
                                      k (.inl (domain, domain_specified, path, secure, expires, name, value, initial_dot, discard, c)) s) fun k =>
                                    after c29 := W.truth ignore_expires;
                                    if (!c29) = true then
                                      after x30 := W.call "_.is_expired(_)" [c, now];
                                      after c31 := W.truth x30;
                                      k c31 s
                                    else
                                      k false s) fun k =>
                                after c32 := W.truth ignore_discard;
                                if (!c32) = true then
                                  after x33 := W.attr "discard" c;
                                  after c34 := W.truth x33;
                                  k c34 s
                                else
                                  k false s) fun k =>
                              Join (fun (b35 : Bool) s =>
                                if b35 = true then
                                  let expires := W.none;
                                  let discard := (W.bool true);
                                  k (expires, discard) s
                                else
                                  k (expires, discard) s) fun k =>
                                after c36 := W.test "_ == _" [expires, (W.s "0")];
                                if c36 = true then
                                  k true s
                                else
                                  after c37 := W.test "_ == _" [expires, (W.s "")];
                                  k c37 s) fun k =>
                          after c38 := W.test "_ == _" [name, (W.s "")];
                          if c38 = true then
                            let name := value;
                            let value := W.none;
                            k (name, value) s
                          else
                            k (name, value) s) fun k =>
                      after x39 := W.call "_.strip()" [line];
                      after x40 := W.call "_.startswith(_)" [x39, (W.tup [(W.s "#"), (W.s "$")])];
                      after c41 := W.truth x40;
                      if c41 = true then
                        k true s
                      else
                        after x43 := W.call "_.strip()" [line];
                        after c42 := W.test "_ == _" [x43, (W.s "")];
                        k c42 s) fun k =>
                Handle (fun (e44 : O) s =>
                  if (W.isExc "OSError" e44) = true then
                    h e44 s
                  else
                    if (W.isExc "Exception" e44) = true then
                      then! W.call "_warn_unhandled_exception()" [];
                      after x45 := W.call "'invalid Netscape format cookies file %r: %r' % (_, _)" [filename, line];
                      h (W.exc "LoadError" [x45]) s
                    else
                      h e44 s) fun h =>
                  let line2 := line;
                  Join (fun (r46 : O) s =>
                    let line2 := r46;
                    k line2 s) fun k =>
                    after x47 := W.call "_.endswith(_)" [line, (W.s "\n")];
                    after c48 := W.truth x47;
                    if c48 = true then
                      after x49 := W.call "_[:_]" [line, (W.int (-1))];
                      let line2 := x49;
                      k line2 s
                    else
                      k line2 s) (fun v10 s =>
              let line2 := v10.1;
              let rest := v10.2;
              k (.inr (line, bound)) s) s) fun k =>
            Handle (fun (e50 : O) s =>
              if (W.isExc "OSError" e50) = true then
                h e50 s
              else
                if (W.isExc "Exception" e50) = true then
                  then! W.call "_warn_unhandled_exception()" [];
                  after x51 := W.call "'invalid Netscape format cookies file %r: %r' % (_, _)" [filename, line];
                  h (W.exc "LoadError" [x51]) s
                else
                  h e50 s) fun h =>
              let line2 := line;
              after c52 := W.test "_ != _" [line, (W.s "")];
              if (!c52) = true then
                k (.inr (line2, W.none)) s
              else
                after x53 := W.call "{}" [];
                let rest := x53;
                Join (fun (r54 : O) s =>
                  let line2 := r54;
                  k (.inl (line2, rest)) s) fun k =>
                  after x55 := W.call "_.startswith(_)" [line, (W.glob "HTTPONLY_PREFIX")];
                  after c56 := W.truth x55;
                  if c56 = true then
                    then! W.call "_[_] = _" [rest, (W.glob "HTTPONLY_ATTR"), (W.s "")];
                    after x57 := W.call "len(_)" [(W.glob "HTTPONLY_PREFIX")];
                    after x58 := W.call "_[_:]" [line, x57];
                    let line2 := x58;
                    k line2 s
                  else
                    k line2 s) fun k =>
          Handle (fun (e59 : O) s =>
            if (W.isExc "OSError" e59) = true then
              h e59 s
            else
              if (W.isExc "Exception" e59) = true then
                then! W.call "_warn_unhandled_exception()" [];
                after c60 := W.truth bound;
                if (!c60) = true then
                  h (W.exc "UnboundLocalError" [(W.s "cannot access local variable 'line' where it is not associated with a value")]) s
                else
                  after x61 := W.call "'invalid Netscape format cookies file %r: %r' % (_, _)" [filename, line];
                  h (W.exc "LoadError" [x61]) s
              else
                h e59 s) fun h =>
            after x62 := W.call "_.readline()" [f];
            let line2 := x62;
            k line2 s) n (line, bound) s k
theorem mozReallyLoad_only (n : Nat) : Only (fun a s R => MozReallyLoadIs W n a s (Ret R) (Err R)) (mozReallyLoad W n) := by same_n mozReallyLoad MozReallyLoadIs

/-- `MozillaCookieJar.save`: The file as in `load`; it is made or cut to nothing with the mode 0o600, gets NETSCAPE_HEADER_TEXT, and for each cookie that is not left out (as in `as_lwp_str`) a line with seven fields between tabs: the domain, '#HttpOnly_' before it if the cookie has that attribute; TRUE just if it starts with '.'; the path; TRUE for secure; the time, '' for None; name and value, or '' and the name for the value None. It is closed in any case. -/
def MozSaveIs (n : Nat) (a : O × Option O × Option O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1;
  let filename := a.2.1.getD W.none;
  let ignore_discard := a.2.2.1.getD (W.bool false);
  let ignore_expires := a.2.2.2.getD (W.bool false);
  Join (fun (r1 : O) s =>
    let filename := r1;
    after x2 := W.call "_ | _" [(W.glob "os.O_CREAT"), (W.glob "os.O_WRONLY")];
    after x3 := W.call "_ | _" [x2, (W.glob "os.O_TRUNC")];
    after x4 := W.call "os.open(_, _, _)" [filename, x3, (W.int 384)];
    after x5 := W.call "os.fdopen(_, _)" [x4, (W.s "w")];
    Join (fun (r6 : Unit) s =>
      gives W.none) fun k =>
      WithE W h x5 s k fun f s k h =>
        then! W.call "_.write(_)" [f, (W.glob "NETSCAPE_HEADER_TEXT")];
        after x7 := W.call "time.time()" [];
        let now := x7;
        Join (fun (r9 : Unit) s =>
          k () s) fun k =>
          OverE W h n self () (fun (st : Unit) i8 s k =>
            let cookie := i8;
            after x10 := W.attr "domain" cookie;
            let domain := x10;
            Join (fun (b11 : Bool) s =>
              if b11 = true then
                k (.inl ()) s
              else
                Join (fun (b12 : Bool) s =>
                  if b12 = true then
                    k (.inl ()) s
                  else
                    Join (fun (r13 : O) s =>
                      let secure := r13;
                      Join (fun (r14 : O) s =>
                        let initial_dot := r14;
                        Join (fun (r15 : O) s =>
                          let expires := r15;
                          Join (fun (r16 : O × O) s =>
                            let name := r16.1;
                            let value := r16.2;
                            Join (fun (r17 : O) s =>
                              let domain := r17;
                              after x18 := W.attr "path" cookie;
                              after x19 := W.call "[_, _, _, _, _, _, _]" [domain, initial_dot, x18, secure, expires, name, value];
                              after x20 := W.call "'\\t'.join(_)" [x19];
                              after x21 := W.call "_ + _" [x20, (W.s "\n")];
                              then! W.call "_.write(_)" [f, x21];
                              k (.inl ()) s) fun k =>
                              after x22 := W.call "_.has_nonstandard_attr(_)" [cookie, (W.glob "HTTPONLY_ATTR")];
                              after c23 := W.truth x22;
                              if c23 = true then
                                after x24 := W.call "_ + _" [(W.glob "HTTPONLY_PREFIX"), domain];
                                let domain := x24;
                                k domain s
                              else
                                k domain s) fun k =>
                            after x25 := W.attr "value" cookie;
                            if (W.isNone x25) = true then
                              let name := (W.s "");
                              after x26 := W.attr "name" cookie;
                              let value := x26;
                              k (name, value) s
                            else
                              after x27 := W.attr "name" cookie;
                              let name := x27;
                              after x28 := W.attr "value" cookie;
                              let value := x28;
                              k (name, value) s) fun k =>
                          after x29 := W.attr "expires" cookie;
                          if (!W.isNone x29) = true then
                            after x30 := W.attr "expires" cookie;
                            after x31 := W.call "str(_)" [x30];
                            let expires := x31;
                            k expires s
                          else
                            let expires := (W.s "");
                            k expires s) fun k =>
                        after x32 := W.call "_.startswith(_)" [domain, (W.s ".")];
                        after c33 := W.truth x32;
                        if c33 = true then
                          let initial_dot := (W.s "TRUE");
                          k initial_dot s
                        else
                          let initial_dot := (W.s "FALSE");
                          k initial_dot s) fun k =>
                      after x34 := W.attr "secure" cookie;
                      after c35 := W.truth x34;
                      if c35 = true then
                        let secure := (W.s "TRUE");
                        k secure s
                      else
                        let secure := (W.s "FALSE");
                        k secure s) fun k =>
                  after c36 := W.truth ignore_expires;
                  if (!c36) = true then
                    after x37 := W.call "_.is_expired(_)" [cookie, now];
                    after c38 := W.truth x37;
                    k c38 s
                  else
                    k false s) fun k =>
              after c39 := W.truth ignore_discard;
              if (!c39) = true then
                after x40 := W.attr "discard" cookie;
                after c41 := W.truth x40;
                k c41 s
              else
                k false s) (fun st => st) s k) fun k =>
    if (W.isNone filename) = true then
      after x42 := W.attr "filename" self;
      if (!W.isNone x42) = true then
        after x43 := W.attr "filename" self;
        let filename := x43;
        k filename s
      else
        h (W.exc "ValueError" [(W.glob "MISSING_FILENAME_TEXT")]) s
    else
      k filename s
theorem mozSave_only (n : Nat) : Only (fun a s R => MozSaveIs W n a s (Ret R) (Err R)) (mozSave W n) := by same_n mozSave MozSaveIs
end
end PyLean.CoreLibs.NetMod
