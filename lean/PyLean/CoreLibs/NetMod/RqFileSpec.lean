import PyLean.CoreLibs.NetMod.RqFile

/-! Lib/urllib/request.py, CPython 3.15.2: what each function returns, raises, changes and calls, for every outside -/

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

/-- `FileHandler.get_names`: `FileHandler.names`; if it is None it is set first: the addresses of 'localhost' and of the own host name, or after a socket.gaierror the one address of 'localhost'. -/
def FhNamesIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a;
  Join (fun (r1 : Unit) s =>
    after x2 := W.attr "names" (W.glob "FileHandler");
    gives x2) fun k =>
    after x3 := W.attr "names" (W.glob "FileHandler");
    if (W.isNone x3) = true then
      Join (fun (r4 : Unit) s =>
        k () s) fun k =>
        Handle (fun (e5 : O) s =>
          if (W.isExc "socket.gaierror" e5) = true then
            after x6 := W.call "socket.gethostbyname(_)" [(W.s "localhost")];
            put "names" (W.glob "FileHandler") (W.tup [x6]);
            k () s
          else
            h e5 s) fun h =>
          after x7 := W.call "socket.gethostbyname_ex(_)" [(W.s "localhost")];
          after x8 := W.call "_[_]" [x7, (W.int 2)];
          after x9 := W.call "socket.gethostname()" [];
          after x10 := W.call "socket.gethostbyname_ex(_)" [x9];
          after x11 := W.call "_[_]" [x10, (W.int 2)];
          after x12 := W.call "_ + _" [x8, x11];
          after x13 := W.call "tuple(_)" [x12];
          put "names" (W.glob "FileHandler") x13;
          k () s
    else
      k () s
theorem fhNames_only : Only (fun a s R => FhNamesIs W a s (Ret R) (Err R)) (fhNames W) := by same_n fhNames FhNamesIs

/-- `FileHandler.open_local_file`: The path of the url, which must have a scheme and a local host; size, time and type of the file as headers, 'text/plain' for no type; the file is opened as bytes and given with headers and the url of the path. An OSError is an URLError with it and its file name; one of `url2pathname` goes on as it is. -/
def FhOpenIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1;
  let req := a.2;
  after email := W.call "import email.utils" [];
  after mimetypes := W.call "import mimetypes" [];
  after x1 := W.attr "full_url" req;
  after x2 := W.call "url2pathname(_, require_scheme=_, resolve_host=_)" [x1, (W.bool true), (W.bool true)];
  let localfile := x2;
  Join (fun (r3 : O) s =>
    gives r3) fun k =>
    Handle (fun (e4 : O) s =>
      if (W.isExc "OSError" e4) = true then
        let exp := e4;
        after x5 := W.attr "filename" exp;
        h (W.exc "URLError" [exp, x5]) s
      else
        h e4 s) fun h =>
      after x6 := W.call "os.stat(_)" [localfile];
      let stats := x6;
      after x7 := W.attr "st_size" stats;
      let size := x7;
      after x8 := W.attr "utils" email;
      after x9 := W.attr "st_mtime" stats;
      after x10 := W.call "_.formatdate(_, usegmt=_)" [x8, x9, (W.bool true)];
      let modified := x10;
      after x11 := W.call "_.guess_file_type(_)" [mimetypes, localfile];
      after x12 := W.call "_[_]" [x11, (W.int 0)];
      let mtype := x12;
      Join (fun (x13 : O) s =>
        after x14 := W.call "'Content-type: %s\\nContent-length: %d\\nLast-modified: %s\\n' % (_, _, _)" [x13, size, modified];
        after x15 := W.call "_.message_from_string(_)" [email, x14];
        let headers := x15;
        after x16 := W.call "pathname2url(_, add_scheme=_)" [localfile, (W.bool true)];
        let origurl := x16;
        after x17 := W.call "open(_, _)" [localfile, (W.s "rb")];
        k (W.exc "addinfourl" [x17, headers, origurl]) s) fun k =>
        after c18 := W.truth mtype;
        if c18 = true then
          k mtype s
        else
          k (W.s "text/plain") s
theorem fhOpen_only : Only (fun a s R => FhOpenIs W a s (Ret R) (Err R)) (fhOpen W) := by same_n fhOpen FhOpenIs

/-- `_is_local_authority`: True for an empty one, 'localhost' and the own host name. Else False unless `resolve`, and then whether its address is one of those of `get_names`. A gaierror or AttributeError of `gethostname` does not matter; one of `gethostbyname`, or a UnicodeEncodeError, is False. -/
def RqIsLocalIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let authority := a.1;
  let resolve := a.2;
  Join (fun (b1 : Bool) s =>
    if b1 = true then
      gives (W.bool true)
    else
      let fine := (W.bool false);
      Join (fun (r2 : O × O) s =>
        let hostname := r2.1;
        let fine := r2.2;
        Join (fun (r3 : Unit ⊕ O) s =>
          SumE r3 (fun v4 s =>
            after c6 := W.truth resolve;
            if (!c6) = true then
              gives (W.bool false)
            else
              Join (fun (r7 : O ⊕ O) s =>
                SumE r7 (fun v8 s =>
                  let address := v8;
                  after x11 := W.call "FileHandler()" [];
                  after x12 := W.call "_.get_names()" [x11];
                  after c10 := W.test "_ in _" [address, x12];
                  gives (W.bool c10)) (fun v9 s =>
                  gives v9) s) fun k =>
                Handle (fun (e13 : O) s =>
                  if (W.isExc "socket.gaierror" e13 || W.isExc "AttributeError" e13 || W.isExc "UnicodeEncodeError" e13) = true then
                    k (.inr (W.bool false)) s
                  else
                    h e13 s) fun h =>
                  after x14 := W.call "socket.gethostbyname(_)" [authority];
                  let address := x14;
                  k (.inl address) s) (fun v5 s =>
            gives v5) s) fun k =>
          after c15 := W.truth fine;
          if c15 = true then
            after c16 := W.test "_ == _" [authority, hostname];
            if c16 = true then
              k (.inr (W.bool true)) s
            else
              k (.inl ()) s
          else
            k (.inl ()) s) fun k =>
        Handle (fun (e17 : O) s =>
          if (W.isExc "socket.gaierror" e17 || W.isExc "AttributeError" e17) = true then
            k (W.none, fine) s
          else
            h e17 s) fun h =>
          after x18 := W.call "socket.gethostname()" [];
          let hostname := x18;
          let fine := (W.bool true);
          k (hostname, fine) s) fun k =>
    after c19 := W.truth authority;
    if (!c19) = true then
      k true s
    else
      after c20 := W.test "_ == _" [authority, (W.s "localhost")];
      k c20 s
theorem rqIsLocal_only : Only (fun a s R => RqIsLocalIs W a s (Ret R) (Err R)) (rqIsLocal W) := by same_n rqIsLocal RqIsLocalIs

/-- `FTPHandler.connect_ftp`: A new ftpwrapper with these arguments, not persistent. -/
def FtConnectIs (a : O × O × O × O × O × O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1;
  let user := a.2.1;
  let passwd := a.2.2.1;
  let host := a.2.2.2.1;
  let port := a.2.2.2.2.1;
  let dirs := a.2.2.2.2.2.1;
  let timeout := a.2.2.2.2.2.2;
  after x1 := W.call "ftpwrapper(_, _, _, _, _, _, persistent=_)" [user, passwd, host, port, dirs, timeout, (W.bool false)];
  gives x1
theorem ftConnect_only : Only (fun a s R => FtConnectIs W a s (Ret R) (Err R)) (ftConnect W) := by same_n ftConnect FtConnectIs

/-- `CacheFTPHandler.__init__`: Empty dicts `cache` and `timeout`; `soonest` 0, `delay` 60, `max_conns` 16. -/
def CfInitIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a;
  after x1 := W.call "{}" [];
  put "cache" self x1;
  after x2 := W.call "{}" [];
  put "timeout" self x2;
  put "soonest" self (W.int 0);
  put "delay" self (W.int 60);
  put "max_conns" self (W.int 16);
  gives W.none
theorem cfInit_only : Only (fun a s R => CfInitIs W a s (Ret R) (Err R)) (cfInit W) := by same_n cfInit CfInitIs

/-- `CacheFTPHandler.setTimeout`: `delay` is the argument. -/
def CfSetTimeoutIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1;
  let t := a.2;
  put "delay" self t;
  gives W.none
theorem cfSetTimeout_only : Only (fun a s R => CfSetTimeoutIs W a s (Ret R) (Err R)) (cfSetTimeout W) := by same_n cfSetTimeout CfSetTimeoutIs

/-- `CacheFTPHandler.setMaxConns`: `max_conns` is the argument. -/
def CfSetMaxIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1;
  let m := a.2;
  put "max_conns" self m;
  gives W.none
theorem cfSetMax_only : Only (fun a s R => CfSetMaxIs W a s (Ret R) (Err R)) (cfSetMax W) := by same_n cfSetMax CfSetMaxIs

/-- `CacheFTPHandler.connect_ftp`: The connection that is kept under user, host, port, path and timeout, if it is to be kept alive; else it is closed if there was one, and a new one is made and kept. Its time is now and `delay`; then `check_cache()`; it is given. -/
def CfConnectIs (a : O × O × O × O × O × O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1;
  let user := a.2.1;
  let passwd := a.2.2.1;
  let host := a.2.2.2.1;
  let port := a.2.2.2.2.1;
  let dirs := a.2.2.2.2.2.1;
  let timeout := a.2.2.2.2.2.2;
  after x1 := W.call "'/'.join(_)" [dirs];
  let key := (W.tup [user, host, port, x1, timeout]);
  after x2 := W.attr "cache" self;
  after x3 := W.call "_.get(_)" [x2, key];
  let conn := x3;
  Join (fun (r4 : O) s =>
    let conn := r4;
    after x5 := W.call "time.time()" [];
    after x6 := W.attr "delay" self;
    after x7 := W.call "_ + _" [x5, x6];
    after x8 := W.attr "timeout" self;
    then! W.call "_[_] = _" [x8, key, x7];
    then! W.call "_.check_cache()" [self];
    gives conn) fun k =>
    Join (fun (b9 : Bool) s =>
      if b9 = true then
        Join (fun (r10 : Unit) s =>
          after x11 := W.call "ftpwrapper(_, _, _, _, _, _)" [user, passwd, host, port, dirs, timeout];
          let conn := x11;
          after x12 := W.attr "cache" self;
          then! W.call "_[_] = _" [x12, key, x11];
          k conn s) fun k =>
          if (!W.isNone conn) = true then
            then! W.call "_.close()" [conn];
            k () s
          else
            k () s
      else
        k conn s) fun k =>
      if (W.isNone conn) = true then
        k true s
      else
        after x13 := W.attr "keepalive" conn;
        after c14 := W.truth x13;
        k (!c14) s
theorem cfConnect_only : Only (fun a s R => CfConnectIs W a s (Ret R) (Err R)) (cfConnect W) := by same_n cfConnect CfConnectIs

/-- `CacheFTPHandler.check_cache`: If `soonest` is not later than now, each connection whose time is over is closed and forgotten. `soonest` is the least time that is left. If there are exactly `max_conns`, the first one with that time is forgotten, not closed, and `soonest` is found again. `min` of an empty list is a ValueError. -/
def CfCheckIs (n : Nat) (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a;
  after x1 := W.call "time.time()" [];
  let t := x1;
  Join (fun (r2 : O × O) s =>
    let k' := r2.1;
    let v := r2.2;
    after x3 := W.attr "timeout" self;
    after x4 := W.call "_.values()" [x3];
    after x5 := W.call "list(_)" [x4];
    after x6 := W.call "min(_)" [x5];
    put "soonest" self x6;
    after x8 := W.attr "cache" self;
    after x9 := W.call "len(_)" [x8];
    after x10 := W.attr "max_conns" self;
    after c7 := W.test "_ == _" [x9, x10];
    if c7 = true then
      after x11 := W.attr "timeout" self;
      after x12 := W.call "_.items()" [x11];
      after x13 := W.call "list(_)" [x12];
      Join (fun (r15 : O × O) s =>
        let k' := r15.1;
        let v := r15.2;
        after x16 := W.attr "timeout" self;
        after x17 := W.call "_.values()" [x16];
        after x18 := W.call "list(_)" [x17];
        after x19 := W.call "min(_)" [x18];
        put "soonest" self x19;
        gives W.none) fun k =>
        OverE W h n x13 (k', v) (fun (st : O × O) i14 s k =>
          let k' := st.1;
          let v := st.2;
          after l20 := unp W 2 i14;
          let k' := l20.getD 0 W.none;
          let v := l20.getD 1 W.none;
          after x22 := W.attr "soonest" self;
          after c21 := W.test "_ == _" [v, x22];
          if c21 = true then
            after x23 := W.attr "cache" self;
            then! W.call "del _[_]" [x23, k'];
            after x24 := W.attr "timeout" self;
            then! W.call "del _[_]" [x24, k'];
            k (.inr (k', v)) s
          else
            k (.inl (k', v)) s) (fun st => st) s k
    else
      gives W.none) fun k =>
    after x26 := W.attr "soonest" self;
    after c25 := W.test "_ <= _" [x26, t];
    if c25 = true then
      after x27 := W.attr "timeout" self;
      after x28 := W.call "_.items()" [x27];
      after x29 := W.call "list(_)" [x28];
      Join (fun (r31 : O × O) s =>
        let k' := r31.1;
        let v := r31.2;
        k (k', v) s) fun k =>
        OverE W h n x29 (W.none, W.none) (fun (st : O × O) i30 s k =>
          let k' := st.1;
          let v := st.2;
          after l32 := unp W 2 i30;
          let k' := l32.getD 0 W.none;
          let v := l32.getD 1 W.none;
          Join (fun (r33 : Unit) s =>
            k (.inl (k', v)) s) fun k =>
            after c34 := W.test "_ < _" [v, t];
            if c34 = true then
              after x35 := W.attr "cache" self;
              after x36 := W.call "_[_]" [x35, k'];
              then! W.call "_.close()" [x36];
              after x37 := W.attr "cache" self;
              then! W.call "del _[_]" [x37, k'];
              after x38 := W.attr "timeout" self;
              then! W.call "del _[_]" [x38, k'];
              k () s
            else
              k () s) (fun st => st) s k
    else
      k (W.none, W.none) s
theorem cfCheck_only (n : Nat) : Only (fun a s R => CfCheckIs W n a s (Ret R) (Err R)) (cfCheck W n) := by same_n cfCheck CfCheckIs

/-- `CacheFTPHandler.clear_cache`: Each connection is closed, then both dicts are emptied. -/
def CfClearIs (n : Nat) (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a;
  after x1 := W.attr "cache" self;
  after x2 := W.call "_.values()" [x1];
  Join (fun (r4 : Unit) s =>
    after x5 := W.attr "cache" self;
    then! W.call "_.clear()" [x5];
    after x6 := W.attr "timeout" self;
    then! W.call "_.clear()" [x6];
    gives W.none) fun k =>
    OverE W h n x2 () (fun (st : Unit) i3 s k =>
      let conn := i3;
      then! W.call "_.close()" [conn];
      k (.inl ()) s) (fun st => st) s k
theorem cfClear_only (n : Nat) : Only (fun a s R => CfClearIs W n a s (Ret R) (Err R)) (cfClear W n) := by same_n cfClear CfClearIs

/-- `DataHandler.data_open`: What is after the first ':' is split at the first ',' into media type and data. A control character in the type is a ValueError. The data are unquoted, and decoded if the type ends with ';base64', which is cut off; 'text/plain;charset=US-ASCII' for an empty type. The bytes with the headers Content-type and Content-length and the url. -/
def DtOpenIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1;
  let req := a.2;
  after x1 := W.attr "full_url" req;
  let url := x1;
  after x2 := W.call "_.split(_, _)" [url, (W.s ":"), (W.int 1)];
  after l3 := unp W 2 x2;
  let scheme := l3.getD 0 W.none;
  let data := l3.getD 1 W.none;
  after x4 := W.call "_.split(_, _)" [data, (W.s ","), (W.int 1)];
  after l5 := unp W 2 x4;
  let mediatype := l5.getD 0 W.none;
  let data := l5.getD 1 W.none;
  after x6 := W.call "re.search(_, _)" [(W.s "[\\x00-\\x1F\\x7F]"), mediatype];
  after c7 := W.truth x6;
  if c7 = true then
    h (W.exc "ValueError" [(W.s "Control characters not allowed in data: mediatype")]) s
  else
    after x8 := W.call "unquote_to_bytes(_)" [data];
    let data := x8;
    Join (fun (r9 : O × O) s =>
      let data := r9.1;
      let mediatype := r9.2;
      Join (fun (r10 : O) s =>
        let mediatype := r10;
        after x11 := W.call "len(_)" [data];
        after x12 := W.call "'Content-type: %s\\nContent-length: %d\\n' % (_, _)" [mediatype, x11];
        after x13 := W.call "email.message_from_string(_)" [x12];
        let headers := x13;
        after x14 := W.call "io.BytesIO(_)" [data];
        gives (W.exc "addinfourl" [x14, headers, url])) fun k =>
        after c15 := W.truth mediatype;
        if (!c15) = true then
          let mediatype := (W.s "text/plain;charset=US-ASCII");
          k mediatype s
        else
          k mediatype s) fun k =>
      after x16 := W.call "_.endswith(_)" [mediatype, (W.s ";base64")];
      after c17 := W.truth x16;
      if c17 = true then
        after x18 := W.call "base64.decodebytes(_)" [data];
        let data := x18;
        after x19 := W.call "_[:_]" [mediatype, (W.int (-7))];
        let mediatype := x19;
        k (data, mediatype) s
      else
        k (data, mediatype) s
theorem dtOpen_only : Only (fun a s R => DtOpenIs W a s (Ret R) (Err R)) (dtOpen W) := by same_n dtOpen DtOpenIs

/-- `url2pathname`: 'file:' is put before unless `require_scheme`; another scheme is an URLError. On Windows the drive and the host are put together. Else a host that is not local is an URLError. The path is unquoted with the encoding and the error handler of the file system. -/
def RqUrl2pathIs (a : O × Option O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let url := a.1;
  let require_scheme := a.2.1.getD (W.bool false);
  let resolve_host := a.2.2.getD (W.bool false);
  Join (fun (r1 : O) s =>
    let url := r1;
    after x2 := W.call "urlsplit(_)" [url];
    after x3 := W.call "_[:_]" [x2, (W.int 3)];
    after l4 := unp W 3 x3;
    let scheme := l4.getD 0 W.none;
    let authority := l4.getD 1 W.none;
    let url := l4.getD 2 W.none;
    after c5 := W.test "_ != _" [scheme, (W.s "file")];
    if c5 = true then
      h (W.exc "URLError" [(W.s "URL is missing a 'file:' scheme")]) s
    else
      Join (fun (r6 : O) s =>
        let url := r6;
        after x7 := W.call "sys.getfilesystemencoding()" [];
        let encoding := x7;
        after x8 := W.call "sys.getfilesystemencodeerrors()" [];
        let errors := x8;
        after x9 := W.call "unquote(_, encoding=_, errors=_)" [url, encoding, errors];
        gives x9) fun k =>
        after c10 := W.test "_ == _" [(W.glob "os.name"), (W.s "nt")];
        if c10 = true then
          Join (fun (r11 : O) s =>
            let url := r11;
            after x12 := W.call "_.replace(_, _)" [url, (W.s "/"), (W.s "\\")];
            let url := x12;
            k url s) fun k =>
            after x14 := W.call "_[_:_]" [authority, (W.int 1), (W.int 2)];
            after c13 := W.test "_ == _" [x14, (W.s ":")];
            if c13 = true then
              after x15 := W.call "_ + _" [authority, url];
              let url := x15;
              k url s
            else
              Join (fun (r16 : O) s =>
                let url := r16;
                k url s) fun k =>
                after x17 := W.call "_is_local_authority(_, _)" [authority, resolve_host];
                after c18 := W.truth x17;
                if (!c18) = true then
                  after x19 := W.call "_ + _" [(W.s "//"), authority];
                  after x20 := W.call "_ + _" [x19, url];
                  let url := x20;
                  k url s
                else
                  Join (fun (r21 : O) s =>
                    let url := r21;
                    k url s) fun k =>
                    after x23 := W.call "_[:_]" [url, (W.int 3)];
                    after c22 := W.test "_ == _" [x23, (W.s "///")];
                    if c22 = true then
                      after x24 := W.call "_[_:]" [url, (W.int 1)];
                      let url := x24;
                      k url s
                    else
                      Join (fun (r25 : O) s =>
                        let url := r25;
                        Join (fun (r26 : O) s =>
                          let url := r26;
                          k url s) fun k =>
                          after x28 := W.call "_[_:_]" [url, (W.int 1), (W.int 2)];
                          after c27 := W.test "_ == _" [x28, (W.s "|")];
                          if c27 = true then
                            after x29 := W.call "_[:_]" [url, (W.int 1)];
                            after x30 := W.call "_ + _" [x29, (W.s ":")];
                            after x31 := W.call "_[_:]" [url, (W.int 2)];
                            after x32 := W.call "_ + _" [x30, x31];
                            let url := x32;
                            k url s
                          else
                            k url s) fun k =>
                        Join (fun (b33 : Bool) s =>
                          if b33 = true then
                            after x34 := W.call "_[_:]" [url, (W.int 1)];
                            let url := x34;
                            k url s
                          else
                            k url s) fun k =>
                          after x36 := W.call "_[:_]" [url, (W.int 1)];
                          after c35 := W.test "_ == _" [x36, (W.s "/")];
                          if c35 = true then
                            after x38 := W.call "_[_:_]" [url, (W.int 2), (W.int 3)];
                            after c37 := W.test "_ in _" [x38, (W.tup [(W.s ":"), (W.s "|")])];
                            k c37 s
                          else
                            k false s
        else
          after x39 := W.call "_is_local_authority(_, _)" [authority, resolve_host];
          after c40 := W.truth x39;
          if (!c40) = true then
            h (W.exc "URLError" [(W.s "file:// scheme is supported only on localhost")]) s
          else
            k url s) fun k =>
    after c41 := W.truth require_scheme;
    if (!c41) = true then
      after x42 := W.call "_ + _" [(W.s "file:"), url];
      let url := x42;
      k url s
    else
      k url s
theorem rqUrl2path_only : Only (fun a s R => RqUrl2pathIs W a s (Ret R) (Err R)) (rqUrl2path W) := by same_n rqUrl2path RqUrl2pathIs

/-- `pathname2url`: On Windows with '/' for each backslash. The path is split into drive, root and tail; '//' before the root if there is no drive; the tail is quoted with the encoding and the error handler of the file system, the drive too; 'file:' before it with `add_scheme`. -/
def RqPath2urlIs (a : O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let pathname := a.1;
  let add_scheme := a.2.getD (W.bool false);
  Join (fun (r1 : O) s =>
    let pathname := r1;
    after x2 := W.call "sys.getfilesystemencoding()" [];
    let encoding := x2;
    after x3 := W.call "sys.getfilesystemencodeerrors()" [];
    let errors := x3;
    Join (fun (x4 : O) s =>
      let scheme := x4;
      after x5 := W.call "os.path.splitroot(_)" [pathname];
      after l6 := unp W 3 x5;
      let drive := l6.getD 0 W.none;
      let root := l6.getD 1 W.none;
      let tail := l6.getD 2 W.none;
      Join (fun (r7 : O × O) s =>
        let drive := r7.1;
        let root := r7.2;
        after x8 := W.call "quote(_, encoding=_, errors=_)" [tail, encoding, errors];
        let tail := x8;
        after x9 := W.call "_ + _" [scheme, drive];
        after x10 := W.call "_ + _" [x9, root];
        after x11 := W.call "_ + _" [x10, tail];
        gives x11) fun k =>
        after c12 := W.truth drive;
        if c12 = true then
          Join (fun (r13 : O) s =>
            let drive := r13;
            Join (fun (r14 : O) s =>
              let drive := r14;
              after x15 := W.call "quote(_, encoding=_, errors=_, safe=_)" [drive, encoding, errors, (W.s "/:")];
              let drive := x15;
              k (drive, root) s) fun k =>
              after x17 := W.call "_[_:]" [drive, (W.int 1)];
              after c16 := W.test "_ == _" [x17, (W.s ":")];
              if c16 = true then
                after x18 := W.call "_ + _" [(W.s "///"), drive];
                let drive := x18;
                k drive s
              else
                k drive s) fun k =>
            after x20 := W.call "_[:_]" [drive, (W.int 4)];
            after c19 := W.test "_ == _" [x20, (W.s "//?/")];
            if c19 = true then
              after x21 := W.call "_[_:]" [drive, (W.int 4)];
              let drive := x21;
              Join (fun (r22 : O) s =>
                let drive := r22;
                k drive s) fun k =>
                after x24 := W.call "_[:_]" [drive, (W.int 4)];
                after x25 := W.call "_.upper()" [x24];
                after c23 := W.test "_ == _" [x25, (W.s "UNC/")];
                if c23 = true then
                  after x26 := W.call "_[_:]" [drive, (W.int 4)];
                  after x27 := W.call "_ + _" [(W.s "//"), x26];
                  let drive := x27;
                  k drive s
                else
                  k drive s
            else
              k drive s
        else
          Join (fun (r28 : O) s =>
            let root := r28;
            k (drive, root) s) fun k =>
            after c29 := W.truth root;
            if c29 = true then
              after x30 := W.call "_ + _" [(W.s "//"), root];
              let root := x30;
              k root s
            else
              k root s) fun k =>
      after c31 := W.truth add_scheme;
      if c31 = true then
        k (W.s "file:") s
      else
        k (W.s "") s) fun k =>
    after c32 := W.test "_ == _" [(W.glob "os.name"), (W.s "nt")];
    if c32 = true then
      after x33 := W.call "_.replace(_, _)" [pathname, (W.s "\\"), (W.s "/")];
      let pathname := x33;
      k pathname s
    else
      k pathname s
theorem rqPath2url_only : Only (fun a s R => RqPath2urlIs W a s (Ret R) (Err R)) (rqPath2url W) := by same_n rqPath2url RqPath2urlIs

/-- `localhost`: The address of 'localhost', asked for once and kept. -/
def RqLocalhostIs (a : Unit) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  Join (fun (r1 : Unit) s =>
    after x2 := W.call "_localhost" [];
    gives x2) fun k =>
    after x3 := W.call "_localhost" [];
    if (W.isNone x3) = true then
      after x4 := W.call "socket.gethostbyname(_)" [(W.s "localhost")];
      then! W.call "_localhost = _" [x4];
      k () s
    else
      k () s
theorem rqLocalhost_only : Only (fun a s R => RqLocalhostIs W a s (Ret R) (Err R)) (rqLocalhost W) := by same_n rqLocalhost RqLocalhostIs

/-- `thishost`: The tuple of the addresses of the own host name, or after a socket.gaierror those of 'localhost', asked for once and kept. -/
def RqThishostIs (a : Unit) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  Join (fun (r1 : Unit) s =>
    after x2 := W.call "_thishost" [];
    gives x2) fun k =>
    after x3 := W.call "_thishost" [];
    if (W.isNone x3) = true then
      Join (fun (r4 : Unit) s =>
        k () s) fun k =>
        Handle (fun (e5 : O) s =>
          if (W.isExc "socket.gaierror" e5) = true then
            after x6 := W.call "socket.gethostbyname_ex(_)" [(W.s "localhost")];
            after x7 := W.call "_[_]" [x6, (W.int 2)];
            after x8 := W.call "tuple(_)" [x7];
            then! W.call "_thishost = _" [x8];
            k () s
          else
            h e5 s) fun h =>
          after x9 := W.call "socket.gethostname()" [];
          after x10 := W.call "socket.gethostbyname_ex(_)" [x9];
          after x11 := W.call "_[_]" [x10, (W.int 2)];
          after x12 := W.call "tuple(_)" [x11];
          then! W.call "_thishost = _" [x12];
          k () s
    else
      k () s
theorem rqThishost_only : Only (fun a s R => RqThishostIs W a s (Ret R) (Err R)) (rqThishost W) := by same_n rqThishost RqThishostIs

/-- `ftperrors`: `ftplib.all_errors`, asked for once and kept. -/
def RqFtperrorsIs (a : Unit) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  Join (fun (r1 : Unit) s =>
    after x2 := W.call "_ftperrors" [];
    gives x2) fun k =>
    after x3 := W.call "_ftperrors" [];
    if (W.isNone x3) = true then
      after ftplib := W.call "import ftplib" [];
      after x4 := W.attr "all_errors" ftplib;
      then! W.call "_ftperrors = _" [x4];
      k () s
    else
      k () s
theorem rqFtperrors_only : Only (fun a s R => RqFtperrorsIs W a s (Ret R) (Err R)) (rqFtperrors W) := by same_n rqFtperrors RqFtperrorsIs

/-- `noheaders`: An empty message, made once and kept. -/
def RqNoheadersIs (a : Unit) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  Join (fun (r1 : Unit) s =>
    after x2 := W.call "_noheaders" [];
    gives x2) fun k =>
    after x3 := W.call "_noheaders" [];
    if (W.isNone x3) = true then
      after x4 := W.call "email.message_from_string(_)" [(W.s "")];
      then! W.call "_noheaders = _" [x4];
      k () s
    else
      k () s
theorem rqNoheaders_only : Only (fun a s R => RqNoheadersIs W a s (Ret R) (Err R)) (rqNoheaders W) := by same_n rqNoheaders RqNoheadersIs

/-- `ftpwrapper.__init__`: The six arguments, `refcount` 0 and `keepalive` as `persistent`; then `init()`; after any exception of it `close()`, and the exception goes on. -/
def FwInitIs (a : O × O × O × O × O × O × Option O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1;
  let user := a.2.1;
  let passwd := a.2.2.1;
  let host := a.2.2.2.1;
  let port := a.2.2.2.2.1;
  let dirs := a.2.2.2.2.2.1;
  let timeout := a.2.2.2.2.2.2.1.getD W.none;
  let persistent := a.2.2.2.2.2.2.2.getD (W.bool true);
  put "user" self user;
  put "passwd" self passwd;
  put "host" self host;
  put "port" self port;
  put "dirs" self dirs;
  put "timeout" self timeout;
  put "refcount" self (W.int 0);
  put "keepalive" self persistent;
  Join (fun (r1 : Unit) s =>
    gives W.none) fun k =>
    Handle (fun (e2 : O) s =>
      then! W.call "_.close()" [self];
      h e2 s) fun h =>
      then! W.call "_.init()" [self];
      k () s
theorem fwInit_only : Only (fun a s R => FwInitIs W a s (Ret R) (Err R)) (fwInit W) := by same_n fwInit FwInitIs

/-- `ftpwrapper.init`: `busy` 0, a new `ftplib.FTP()`, connected to host and port with the timeout, logged in, and in the directory of the parts joined with '/'. -/
def FwInitConnIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a;
  after ftplib := W.call "import ftplib" [];
  put "busy" self (W.int 0);
  after x1 := W.call "_.FTP()" [ftplib];
  put "ftp" self x1;
  after x2 := W.attr "ftp" self;
  after x3 := W.attr "host" self;
  after x4 := W.attr "port" self;
  after x5 := W.attr "timeout" self;
  then! W.call "_.connect(_, _, _)" [x2, x3, x4, x5];
  after x6 := W.attr "ftp" self;
  after x7 := W.attr "user" self;
  after x8 := W.attr "passwd" self;
  then! W.call "_.login(_, _)" [x6, x7, x8];
  after x9 := W.attr "dirs" self;
  after x10 := W.call "'/'.join(_)" [x9];
  let p_target := x10;
  after x11 := W.attr "ftp" self;
  then! W.call "_.cwd(_)" [x11, p_target];
  gives W.none
theorem fwInitConn_only : Only (fun a s R => FwInitConnIs W a s (Ret R) (Err R)) (fwInitConn W) := by same_n fwInitConn FwInitConnIs

/-- `ftpwrapper.close`: `keepalive` is False; `real_close()` if `refcount` is at most 0. -/
def FwCloseIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a;
  put "keepalive" self (W.bool false);
  after x2 := W.attr "refcount" self;
  after c1 := W.test "_ <= _" [x2, (W.int 0)];
  if c1 = true then
    then! W.call "_.real_close()" [self];
    gives W.none
  else
    gives W.none
theorem fwClose_only : Only (fun a s R => FwCloseIs W a s (Ret R) (Err R)) (fwClose W) := by same_n fwClose FwCloseIs

/-- `ftpwrapper.file_close`: `endtransfer()`; `refcount` is one less; `real_close()` if it is at most 0 and `keepalive` is false. -/
def FwFileCloseIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a;
  then! W.call "_.endtransfer()" [self];
  after x1 := W.attr "refcount" self;
  after x2 := W.call "_ -= _" [x1, (W.int 1)];
  put "refcount" self x2;
  Join (fun (b3 : Bool) s =>
    if b3 = true then
      then! W.call "_.real_close()" [self];
      gives W.none
    else
      gives W.none) fun k =>
    after x5 := W.attr "refcount" self;
    after c4 := W.test "_ <= _" [x5, (W.int 0)];
    if c4 = true then
      after x6 := W.attr "keepalive" self;
      after c7 := W.truth x6;
      k (!c7) s
    else
      k false s
theorem fwFileClose_only : Only (fun a s R => FwFileCloseIs W a s (Ret R) (Err R)) (fwFileClose W) := by same_n fwFileClose FwFileCloseIs
end
end PyLean.CoreLibs.NetMod
