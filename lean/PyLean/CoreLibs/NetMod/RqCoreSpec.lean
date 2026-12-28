import PyLean.CoreLibs.NetMod.RqCore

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

/-- `urlopen`: With a true `context` an opener of its own with `HTTPSHandler(context=context)`, which is not kept; else `_opener`, which is made by `build_opener()` and kept if it is None. Its `open(url, data, timeout)` is given. -/
def RqUrlopenIs (a : O × Option O × Option O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let url := a.1;
  let data := a.2.1.getD W.none;
  let timeout := a.2.2.1.getD (W.glob "socket._GLOBAL_DEFAULT_TIMEOUT");
  let context := a.2.2.2.getD W.none;
  Join (fun (r1 : O) s =>
    let opener := r1;
    after x2 := W.call "_.open(_, _, _)" [opener, url, data, timeout];
    gives x2) fun k =>
    after c3 := W.truth context;
    if c3 = true then
      after x4 := W.call "HTTPSHandler(context=_)" [context];
      let https_handler := x4;
      after x5 := W.call "build_opener(_)" [https_handler];
      let opener := x5;
      k opener s
    else
      Join (fun (r6 : O) s =>
        let opener := r6;
        k opener s) fun k =>
        after x7 := W.call "_opener" [];
        if (W.isNone x7) = true then
          after x8 := W.call "build_opener()" [];
          then! W.call "_opener = _" [x8];
          let opener := x8;
          k opener s
        else
          after x9 := W.call "_opener" [];
          let opener := x9;
          k opener s
theorem rqUrlopen_only : Only (fun a s R => RqUrlopenIs W a s (Ret R) (Err R)) (rqUrlopen W) := by same_n rqUrlopen RqUrlopenIs

/-- `install_opener`: `_opener` becomes the argument; None. -/
def RqInstallIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let opener := a;
  then! W.call "_opener = _" [opener];
  gives W.none
theorem rqInstall_only : Only (fun a s R => RqInstallIs W a s (Ret R) (Err R)) (rqInstall W) := by same_n rqInstall RqInstallIs

/-- `urlretrieve`: The url is split into type and path and opened with `data`; it is closed in any case. For a 'file' url without a file name: the normalized path and the headers, nothing is copied. Else the bytes go to `filename`, or to a new temporary file, whose name is kept in `_url_tempfiles`, in blocks of 8192, up to a false one; `reporthook` is called before the first and after each with the number, the size of a block and the length by Content-Length, -1 without. The file is closed in any case. Fewer bytes than that length are a ContentTooShortError with the result; else the result is the name and the headers. -/
def RqRetrieveIs (n : Nat) (a : O × Option O × Option O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let url := a.1;
  let filename := a.2.1.getD W.none;
  let reporthook := a.2.2.1.getD W.none;
  let data := a.2.2.2.getD W.none;
  after x1 := W.call "_splittype(_)" [url];
  after l2 := unp W 2 x1;
  let url_type := l2.getD 0 W.none;
  let path := l2.getD 1 W.none;
  after x3 := W.call "urlopen(_, _)" [url, data];
  after x4 := W.call "contextlib.closing(_)" [x3];
  Join (fun (r5 : (O × O × O) ⊕ O) s =>
    SumE r5 (fun v6 s =>
      let result := v6.1;
      let size := v6.2.1;
      let read := v6.2.2;
      Join (fun (b8 : Bool) s =>
        if b8 = true then
          after x9 := W.call "'retrieval incomplete: got only %i out of %i bytes' % (_, _)" [read, size];
          h (W.exc "ContentTooShortError" [x9, result]) s
        else
          gives result) fun k =>
        after c10 := W.test "_ >= _" [size, (W.int 0)];
        if c10 = true then
          after c11 := W.test "_ < _" [read, size];
          k c11 s
        else
          k false s) (fun v7 s =>
      gives v7) s) fun k =>
    WithE W h x4 s k fun fp s k h =>
      after x12 := W.call "_.info()" [fp];
      let headers := x12;
      Join (fun (b13 : Bool) s =>
        if b13 = true then
          after x14 := W.call "os.path.normpath(_)" [path];
          k (.inr (W.tup [x14, headers])) s
        else
          Join (fun (r15 : O × O) s =>
            let tfp := r15.1;
            let filename := r15.2;
            Join (fun (r17 : O × O × O) s =>
              let result := r17.1;
              let size := r17.2.1;
              let read := r17.2.2;
              k (.inl (result, size, read)) s) fun k =>
              WithE W h tfp s k fun f16 s k h =>
                let result := (W.tup [filename, headers]);
                after x18 := W.call "_ * _" [(W.int 1024), (W.int 8)];
                let bs := x18;
                let size := (W.int (-1));
                let read := (W.int 0);
                let blocknum := (W.int 0);
                Join (fun (r19 : O) s =>
                  let size := r19;
                  Join (fun (r20 : Unit) s =>
                    Join (fun (r21 : O × O) s =>
                      let read := r21.1;
                      let blocknum := r21.2;
                      k (result, size, read) s) fun k =>
                      While W h (fun (st : O × O) s k =>
                        let read := st.1;
                        let blocknum := st.2;
                        after x22 := W.call "_.read(_)" [fp, bs];
                        let block := x22;
                        after c23 := W.truth block;
                        if (!c23) = true then
                          k (.inr (read, blocknum)) s
                        else
                          after x24 := W.call "len(_)" [block];
                          after x25 := W.call "_ += _" [read, x24];
                          let read := x25;
                          then! W.call "_.write(_)" [tfp, block];
                          after x26 := W.call "_ += _" [blocknum, (W.int 1)];
                          let blocknum := x26;
                          Join (fun (r27 : Unit) s =>
                            k (.inl (read, blocknum)) s) fun k =>
                            after c28 := W.truth reporthook;
                            if c28 = true then
                              then! W.call "_(_, _, _)" [reporthook, blocknum, bs, size];
                              k () s
                            else
                              k () s) n (read, blocknum) s k) fun k =>
                    after c29 := W.truth reporthook;
                    if c29 = true then
                      then! W.call "_(_, _, _)" [reporthook, blocknum, bs, size];
                      k () s
                    else
                      k () s) fun k =>
                  after c30 := W.test "_ in _" [(W.s "content-length"), headers];
                  if c30 = true then
                    after x31 := W.call "_[_]" [headers, (W.s "Content-Length")];
                    after x32 := W.call "int(_)" [x31];
                    let size := x32;
                    k size s
                  else
                    k size s) fun k =>
            after c33 := W.truth filename;
            if c33 = true then
              after x34 := W.call "open(_, _)" [filename, (W.s "wb")];
              let tfp := x34;
              k (tfp, filename) s
            else
              after x35 := W.call "tempfile.NamedTemporaryFile(delete=_)" [(W.bool false)];
              let tfp := x35;
              after x36 := W.attr "name" tfp;
              let filename := x36;
              then! W.call "_url_tempfiles.append(_)" [filename];
              k (tfp, filename) s) fun k =>
        after c37 := W.test "_ == _" [url_type, (W.s "file")];
        if c37 = true then
          after c38 := W.truth filename;
          k (!c38) s
        else
          k false s
theorem rqRetrieve_only (n : Nat) : Only (fun a s R => RqRetrieveIs W n a s (Ret R) (Err R)) (rqRetrieve W n) := by same_n rqRetrieve RqRetrieveIs

/-- `urlcleanup`: Each file of `_url_tempfiles` is removed, an OSError does not matter; the list is emptied; a true `_opener` becomes None. -/
def RqCleanupIs (n : Nat) (a : Unit) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  Join (fun (r2 : Unit) s =>
    then! W.call "del _[:]" [(W.glob "_url_tempfiles")];
    after x3 := W.call "_opener" [];
    after c4 := W.truth x3;
    if c4 = true then
      then! W.call "_opener = _" [W.none];
      gives W.none
    else
      gives W.none) fun k =>
    OverE W h n (W.glob "_url_tempfiles") () (fun (st : Unit) i1 s k =>
      let temp_file := i1;
      Join (fun (r5 : Unit) s =>
        k (.inl ()) s) fun k =>
        Handle (fun (e6 : O) s =>
          if (W.isExc "OSError" e6) = true then
            k () s
          else
            h e6 s) fun h =>
          then! W.call "os.unlink(_)" [temp_file];
          k () s) (fun st => st) s k
theorem rqCleanup_only (n : Nat) : Only (fun a s R => RqCleanupIs W n a s (Ret R) (Err R)) (rqCleanup W n) := by same_n rqCleanup RqCleanupIs

/-- `request_host`: The network location of `full_url`, or the header Host, '' if there is none, if that is ''; without a port at its end, in lower case. -/
def RqHostIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let request := a;
  after x1 := W.attr "full_url" request;
  let url := x1;
  after x2 := W.call "urlparse(_)" [url];
  after x3 := W.call "_[_]" [x2, (W.int 1)];
  let host := x3;
  Join (fun (r4 : O) s =>
    let host := r4;
    after x5 := W.call "_cut_port_re.sub(_, _, _)" [(W.s ""), host, (W.int 1)];
    let host := x5;
    after x6 := W.call "_.lower()" [host];
    gives x6) fun k =>
    after c7 := W.test "_ == _" [host, (W.s "")];
    if c7 = true then
      after x8 := W.call "_.get_header(_, _)" [request, (W.s "Host"), (W.s "")];
      let host := x8;
      k host s
    else
      k host s
theorem rqHost_only : Only (fun a s R => RqHostIs W a s (Ret R) (Err R)) (rqHost W) := by same_n rqHost RqHostIs

/-- `Request.__init__`: `full_url` is set by its setter, then empty dicts `headers` and `unredirected_hdrs`, `_data` None, `data` by its setter, `_tunnel_host` None; each header by `add_header`; `origin_req_host`, or for None `request_host(self)`; `unverifiable`; `method` only if it is true. -/
def RqInitIs (n : Nat) (a : O × O × Option O × Option O × Option O × Option O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1;
  let url := a.2.1;
  let data := a.2.2.1.getD W.none;
  let headers := a.2.2.2.1.getD (W.glob "{}");
  let origin_req_host := a.2.2.2.2.1.getD W.none;
  let unverifiable := a.2.2.2.2.2.1.getD (W.bool false);
  let method := a.2.2.2.2.2.2.getD W.none;
  put "full_url" self url;
  after x1 := W.call "{}" [];
  put "headers" self x1;
  after x2 := W.call "{}" [];
  put "unredirected_hdrs" self x2;
  put "_data" self W.none;
  put "data" self data;
  put "_tunnel_host" self W.none;
  after x3 := W.call "_.items()" [headers];
  Join (fun (r5 : Unit) s =>
    Join (fun (r6 : O) s =>
      let origin_req_host := r6;
      put "origin_req_host" self origin_req_host;
      put "unverifiable" self unverifiable;
      after c7 := W.truth method;
      if c7 = true then
        put "method" self method;
        gives W.none
      else
        gives W.none) fun k =>
      if (W.isNone origin_req_host) = true then
        after x8 := W.call "request_host(_)" [self];
        let origin_req_host := x8;
        k origin_req_host s
      else
        k origin_req_host s) fun k =>
    OverE W h n x3 () (fun (st : Unit) i4 s k =>
      after l9 := unp W 2 i4;
      let key := l9.getD 0 W.none;
      let value := l9.getD 1 W.none;
      then! W.call "_.add_header(_, _)" [self, key, value];
      k (.inl ()) s) (fun st => st) s k
theorem rqInit_only (n : Nat) : Only (fun a s R => RqInitIs W n a s (Ret R) (Err R)) (rqInit W n) := by same_n rqInit RqInitIs

/-- `Request.full_url`: `_full_url`, with '#' and `fragment` if that is true. -/
def RqFullUrlIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a;
  after x1 := W.attr "fragment" self;
  after c2 := W.truth x1;
  if c2 = true then
    after x3 := W.attr "_full_url" self;
    after x4 := W.attr "fragment" self;
    after x5 := W.call "'{}#{}'.format(_, _)" [x3, x4];
    gives x5
  else
    after x6 := W.attr "_full_url" self;
    gives x6
theorem rqFullUrl_only : Only (fun a s R => RqFullUrlIs W a s (Ret R) (Err R)) (rqFullUrl W) := by same_n rqFullUrl RqFullUrlIs

/-- `Request.full_url=`: `_full_url` is the unwrapped url, then it and `fragment` are the two parts by `_splittag`; then `_parse()`. -/
def RqSetFullUrlIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1;
  let url := a.2;
  after x1 := W.call "unwrap(_)" [url];
  put "_full_url" self x1;
  after x2 := W.attr "_full_url" self;
  after x3 := W.call "_splittag(_)" [x2];
  after l4 := unp W 2 x3;
  put "_full_url" self (l4.getD 0 W.none);
  put "fragment" self (l4.getD 1 W.none);
  then! W.call "_._parse()" [self];
  gives W.none
theorem rqSetFullUrl_only : Only (fun a s R => RqSetFullUrlIs W a s (Ret R) (Err R)) (rqSetFullUrl W) := by same_n rqSetFullUrl RqSetFullUrlIs

/-- `Request.full_url$`: `_full_url` and `fragment` become None and `selector` ''. -/
def RqDelFullUrlIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a;
  put "_full_url" self W.none;
  put "fragment" self W.none;
  put "selector" self (W.s "");
  gives W.none
theorem rqDelFullUrl_only : Only (fun a s R => RqDelFullUrlIs W a s (Ret R) (Err R)) (rqDelFullUrl W) := by same_n rqDelFullUrl RqDelFullUrlIs

/-- `Request.data`: `_data`. -/
def RqDataIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a;
  after x1 := W.attr "_data" self;
  gives x1
theorem rqData_only : Only (fun a s R => RqDataIs W a s (Ret R) (Err R)) (rqData W) := by same_n rqData RqDataIs

/-- `Request.data=`: If `data != _data`, `_data` is set, and a header Content-length is removed if there is one, as its length need not be right any more; else nothing changes. -/
def RqSetDataIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1;
  let data := a.2;
  after x2 := W.attr "_data" self;
  after c1 := W.test "_ != _" [data, x2];
  if c1 = true then
    put "_data" self data;
    Join (fun (r3 : Unit) s =>
      gives W.none) fun k =>
      after x4 := W.call "_.has_header(_)" [self, (W.s "Content-length")];
      after c5 := W.truth x4;
      if c5 = true then
        then! W.call "_.remove_header(_)" [self, (W.s "Content-length")];
        k () s
      else
        k () s
  else
    gives W.none
theorem rqSetData_only : Only (fun a s R => RqSetDataIs W a s (Ret R) (Err R)) (rqSetData W) := by same_n rqSetData RqSetDataIs

/-- `Request.data$`: `data` becomes None by its setter. -/
def RqDelDataIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a;
  put "data" self W.none;
  gives W.none
theorem rqDelData_only : Only (fun a s R => RqDelDataIs W a s (Ret R) (Err R)) (rqDelData W) := by same_n rqDelData RqDelDataIs

/-- `Request._parse`: `type` and the rest by `_splittype`; a type None is a ValueError with `full_url`; `host` and `selector` by `_splithost`, a true host is unquoted. -/
def RqParseIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a;
  after x1 := W.attr "_full_url" self;
  after x2 := W.call "_splittype(_)" [x1];
  after l3 := unp W 2 x2;
  put "type" self (l3.getD 0 W.none);
  let rest := l3.getD 1 W.none;
  after x4 := W.attr "type" self;
  if (W.isNone x4) = true then
    after x5 := W.attr "full_url" self;
    after x6 := W.call "'unknown url type: %r' % _" [x5];
    h (W.exc "ValueError" [x6]) s
  else
    after x7 := W.call "_splithost(_)" [rest];
    after l8 := unp W 2 x7;
    put "host" self (l8.getD 0 W.none);
    put "selector" self (l8.getD 1 W.none);
    after x9 := W.attr "host" self;
    after c10 := W.truth x9;
    if c10 = true then
      after x11 := W.attr "host" self;
      after x12 := W.call "unquote(_)" [x11];
      put "host" self x12;
      gives W.none
    else
      gives W.none
theorem rqParse_only : Only (fun a s R => RqParseIs W a s (Ret R) (Err R)) (rqParse W) := by same_n rqParse RqParseIs

/-- `Request.get_method`: `self.method`, or without one 'POST' if `data` is not None, else 'GET'. -/
def RqMethodIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a;
  Join (fun (x1 : O) s =>
    let default_method := x1;
    after x2 := W.call "getattr(_, _, _)" [self, (W.s "method"), default_method];
    gives x2) fun k =>
    after x3 := W.attr "data" self;
    if (!W.isNone x3) = true then
      k (W.s "POST") s
    else
      k (W.s "GET") s
theorem rqMethod_only : Only (fun a s R => RqMethodIs W a s (Ret R) (Err R)) (rqMethod W) := by same_n rqMethod RqMethodIs

/-- `Request.get_full_url`: `full_url`. -/
def RqGetFullUrlIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a;
  after x1 := W.attr "full_url" self;
  gives x1
theorem rqGetFullUrl_only : Only (fun a s R => RqGetFullUrlIs W a s (Ret R) (Err R)) (rqGetFullUrl W) := by same_n rqGetFullUrl RqGetFullUrlIs

/-- `Request.set_proxy`: For 'https' without a true `_tunnel_host`: `_tunnel_host` is `host`. Else `type` is the given one and `selector` is `full_url`. Then `host` is the given one. -/
def RqSetProxyIs (a : O × O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1;
  let host := a.2.1;
  let type' := a.2.2;
  Join (fun (r1 : Unit) s =>
    put "host" self host;
    gives W.none) fun k =>
    Join (fun (b2 : Bool) s =>
      if b2 = true then
        after x3 := W.attr "host" self;
        put "_tunnel_host" self x3;
        k () s
      else
        put "type" self type';
        after x4 := W.attr "full_url" self;
        put "selector" self x4;
        k () s) fun k =>
      after x6 := W.attr "type" self;
      after c5 := W.test "_ == _" [x6, (W.s "https")];
      if c5 = true then
        after x7 := W.attr "_tunnel_host" self;
        after c8 := W.truth x7;
        k (!c8) s
      else
        k false s
theorem rqSetProxy_only : Only (fun a s R => RqSetProxyIs W a s (Ret R) (Err R)) (rqSetProxy W) := by same_n rqSetProxy RqSetProxyIs

/-- `Request.has_proxy`: `selector == full_url`. -/
def RqHasProxyIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a;
  after x1 := W.attr "selector" self;
  after x2 := W.attr "full_url" self;
  after x3 := W.call "_ == _" [x1, x2];
  gives x3
theorem rqHasProxy_only : Only (fun a s R => RqHasProxyIs W a s (Ret R) (Err R)) (rqHasProxy W) := by same_n rqHasProxy RqHasProxyIs

/-- `Request.add_header`: `headers[key.capitalize()] = val`. -/
def RqAddHeaderIs (a : O × O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1;
  let key := a.2.1;
  let val := a.2.2;
  after x1 := W.attr "headers" self;
  after x2 := W.call "_.capitalize()" [key];
  then! W.call "_[_] = _" [x1, x2, val];
  gives W.none
theorem rqAddHeader_only : Only (fun a s R => RqAddHeaderIs W a s (Ret R) (Err R)) (rqAddHeader W) := by same_n rqAddHeader RqAddHeaderIs

/-- `Request.add_unredirected_header`: `unredirected_hdrs[key.capitalize()] = val`. -/
def RqAddUnredirectedIs (a : O × O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1;
  let key := a.2.1;
  let val := a.2.2;
  after x1 := W.attr "unredirected_hdrs" self;
  after x2 := W.call "_.capitalize()" [key];
  then! W.call "_[_] = _" [x1, x2, val];
  gives W.none
theorem rqAddUnredirected_only : Only (fun a s R => RqAddUnredirectedIs W a s (Ret R) (Err R)) (rqAddUnredirected W) := by same_n rqAddUnredirected RqAddUnredirectedIs

/-- `Request.has_header`: Whether the name, as it is given, is in `headers` or in `unredirected_hdrs`. -/
def RqHasHeaderIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1;
  let header_name := a.2;
  Join (fun (x1 : O) s =>
    gives x1) fun k =>
    after x3 := W.attr "headers" self;
    after c2 := W.test "_ in _" [header_name, x3];
    after c4 := W.truth (W.bool c2);
    if c4 = true then
      k (W.bool c2) s
    else
      after x6 := W.attr "unredirected_hdrs" self;
      after c5 := W.test "_ in _" [header_name, x6];
      k (W.bool c5) s
theorem rqHasHeader_only : Only (fun a s R => RqHasHeaderIs W a s (Ret R) (Err R)) (rqHasHeader W) := by same_n rqHasHeader RqHasHeaderIs

/-- `Request.get_header`: The value of the name, as it is given, in `headers`, else in `unredirected_hdrs`, else the default, None if left out. -/
def RqGetHeaderIs (a : O × O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1;
  let header_name := a.2.1;
  let default := a.2.2.getD W.none;
  after x1 := W.attr "headers" self;
  after x2 := W.attr "unredirected_hdrs" self;
  after x3 := W.call "_.get(_, _)" [x2, header_name, default];
  after x4 := W.call "_.get(_, _)" [x1, header_name, x3];
  gives x4
theorem rqGetHeader_only : Only (fun a s R => RqGetHeaderIs W a s (Ret R) (Err R)) (rqGetHeader W) := by same_n rqGetHeader RqGetHeaderIs

/-- `Request.remove_header`: The name is taken out of both dicts, if it is there. -/
def RqRemoveHeaderIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1;
  let header_name := a.2;
  after x1 := W.attr "headers" self;
  then! W.call "_.pop(_, _)" [x1, header_name, W.none];
  after x2 := W.attr "unredirected_hdrs" self;
  then! W.call "_.pop(_, _)" [x2, header_name, W.none];
  gives W.none
theorem rqRemoveHeader_only : Only (fun a s R => RqRemoveHeaderIs W a s (Ret R) (Err R)) (rqRemoveHeader W) := by same_n rqRemoveHeader RqRemoveHeaderIs

/-- `Request.header_items`: The list of the items of both dicts; for a name in both the value is that of `headers`. -/
def RqHeaderItemsIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a;
  after x1 := W.attr "unredirected_hdrs" self;
  after x2 := W.attr "headers" self;
  after x3 := W.call "{**_, **_}" [x1, x2];
  let hdrs := x3;
  after x4 := W.call "_.items()" [hdrs];
  after x5 := W.call "list(_)" [x4];
  gives x5
theorem rqHeaderItems_only : Only (fun a s R => RqHeaderItemsIs W a s (Ret R) (Err R)) (rqHeaderItems W) := by same_n rqHeaderItems RqHeaderItemsIs
end
end PyLean.CoreLibs.NetMod
