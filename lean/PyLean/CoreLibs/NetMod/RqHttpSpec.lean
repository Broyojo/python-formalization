import PyLean.CoreLibs.NetMod.RqHttp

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

/-- `AbstractHTTPHandler.__init__`: `_debuglevel` is the given level, or that of HTTPConnection for None. -/
def HhInitIs (a : O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1;
  let debuglevel := a.2.getD W.none;
  Join (fun (x1 : O) s =>
    put "_debuglevel" self x1;
    gives W.none) fun k =>
    if (!W.isNone debuglevel) = true then
      k debuglevel s
    else
      after x2 := W.attr "debuglevel" (W.glob "http.client.HTTPConnection");
      k x2 s
theorem hhInit_only : Only (fun a s R => HhInitIs W a s (Ret R) (Err R)) (hhInit W) := by same_n hhInit HhInitIs

/-- `AbstractHTTPHandler.set_http_debuglevel`: `_debuglevel` is the argument. -/
def HhSetDebugIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1;
  let level := a.2;
  put "_debuglevel" self level;
  gives W.none
theorem hhSetDebug_only : Only (fun a s R => HhSetDebugIs W a s (Ret R) (Err R)) (hhSetDebug W) := by same_n hhSetDebug HhSetDebugIs

/-- `AbstractHTTPHandler._get_content_length`: What `HTTPConnection._get_content_length` gives for data and method of the request. -/
def HhLengthIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1;
  let request := a.2;
  after x1 := W.attr "data" request;
  after x2 := W.call "_.get_method()" [request];
  after x3 := W.call "http.client.HTTPConnection._get_content_length(_, _)" [x1, x2];
  gives x3
theorem hhLength_only : Only (fun a s R => HhLengthIs W a s (Ret R) (Err R)) (hhLength W) := by same_n hhLength HhLengthIs

/-- `AbstractHTTPHandler.do_request_`: URLError without a host. With data: a text is a TypeError; Content-type is set to the form type if there is none; without Content-length and Transfer-encoding the length is set if it is known, else 'chunked'. Host is set if there is none: the host, or through a proxy that of the selector. Then each of `addheaders` of the parent that is not there. The request is given. -/
def HhRequestIs (n : Nat) (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1;
  let request := a.2;
  after x1 := W.attr "host" request;
  let host := x1;
  after c2 := W.truth host;
  if (!c2) = true then
    h (W.exc "URLError" [(W.s "no host given")]) s
  else
    Join (fun (r3 : Unit) s =>
      let sel_host := host;
      Join (fun (r4 : O) s =>
        let sel_host := r4;
        Join (fun (r5 : Unit) s =>
          after x6 := W.attr "parent" self;
          after x7 := W.attr "addheaders" x6;
          Join (fun (r9 : Unit) s =>
            gives request) fun k =>
            OverE W h n x7 () (fun (st : Unit) i8 s k =>
              after l10 := unp W 2 i8;
              let name := l10.getD 0 W.none;
              let value := l10.getD 1 W.none;
              after x11 := W.call "_.capitalize()" [name];
              let name := x11;
              Join (fun (r12 : Unit) s =>
                k (.inl ()) s) fun k =>
                after x13 := W.call "_.has_header(_)" [request, name];
                after c14 := W.truth x13;
                if (!c14) = true then
                  then! W.call "_.add_unredirected_header(_, _)" [request, name, value];
                  k () s
                else
                  k () s) (fun st => st) s k) fun k =>
          after x15 := W.call "_.has_header(_)" [request, (W.s "Host")];
          after c16 := W.truth x15;
          if (!c16) = true then
            then! W.call "_.add_unredirected_header(_, _)" [request, (W.s "Host"), sel_host];
            k () s
          else
            k () s) fun k =>
        after x17 := W.call "_.has_proxy()" [request];
        after c18 := W.truth x17;
        if c18 = true then
          after x19 := W.attr "selector" request;
          after x20 := W.call "_splittype(_)" [x19];
          after l21 := unp W 2 x20;
          let scheme := l21.getD 0 W.none;
          let sel := l21.getD 1 W.none;
          after x22 := W.call "_splithost(_)" [sel];
          after l23 := unp W 2 x22;
          let sel_host := l23.getD 0 W.none;
          let sel_path := l23.getD 1 W.none;
          k sel_host s
        else
          k sel_host s) fun k =>
      after x24 := W.attr "data" request;
      if (!W.isNone x24) = true then
        after x25 := W.attr "data" request;
        let data := x25;
        after c26 := W.test "isinstance(_, str)" [data];
        if c26 = true then
          let msg := (W.s "POST data should be bytes, an iterable of bytes, or a file object. It cannot be of type str.");
          h (W.exc "TypeError" [msg]) s
        else
          Join (fun (r27 : Unit) s =>
            Join (fun (r28 : Unit) s =>
              k () s) fun k =>
              Join (fun (b29 : Bool) s =>
                if b29 = true then
                  after x30 := W.call "_._get_content_length(_)" [self, request];
                  let content_length := x30;
                  Join (fun (r31 : Unit) s =>
                    k () s) fun k =>
                    if (!W.isNone content_length) = true then
                      after x32 := W.call "str(_)" [content_length];
                      then! W.call "_.add_unredirected_header(_, _)" [request, (W.s "Content-length"), x32];
                      k () s
                    else
                      then! W.call "_.add_unredirected_header(_, _)" [request, (W.s "Transfer-encoding"), (W.s "chunked")];
                      k () s
                else
                  k () s) fun k =>
                after x33 := W.call "_.has_header(_)" [request, (W.s "Content-length")];
                after c34 := W.truth x33;
                if (!c34) = true then
                  after x35 := W.call "_.has_header(_)" [request, (W.s "Transfer-encoding")];
                  after c36 := W.truth x35;
                  k (!c36) s
                else
                  k false s) fun k =>
            after x37 := W.call "_.has_header(_)" [request, (W.s "Content-type")];
            after c38 := W.truth x37;
            if (!c38) = true then
              then! W.call "_.add_unredirected_header(_, _)" [request, (W.s "Content-type"), (W.s "application/x-www-form-urlencoded")];
              k () s
            else
              k () s
      else
        k () s
theorem hhRequest_only (n : Nat) : Only (fun a s R => HhRequestIs W n a s (Ret R) (Err R)) (hhRequest W n) := by same_n hhRequest HhRequestIs

/-- `AbstractHTTPHandler.do_open`: URLError without a host. A new connection to it with the timeout. The headers are the unredirected ones, over them the others, 'Connection: close', all names in title letters; for a tunnel Proxy-Authorization goes only to the proxy. An OSError of the request is an URLError; after any exception, also of `getresponse`, the connection is closed. Else the socket is closed and forgotten, and the response gets `url`, and `msg` from its reason. -/
def HhOpenIs (n : Nat) (a : O × O × O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1;
  let http_class := a.2.1;
  let req := a.2.2.1;
  let http_conn_args := a.2.2.2;
  after x1 := W.attr "host" req;
  let host := x1;
  after c2 := W.truth host;
  if (!c2) = true then
    h (W.exc "URLError" [(W.s "no host given")]) s
  else
    after x3 := W.attr "timeout" req;
    after x4 := W.call "_(_, timeout=_, **_)" [http_class, host, x3, http_conn_args];
    let h' := x4;
    after x5 := W.attr "_debuglevel" self;
    then! W.call "_.set_debuglevel(_)" [h', x5];
    after x6 := W.attr "unredirected_hdrs" req;
    after x7 := W.call "dict(_)" [x6];
    let headers := x7;
    after x8 := W.attr "headers" req;
    then! W.call "_.update(_)" [headers, x8];
    then! W.call "_[_] = _" [headers, (W.s "Connection"), (W.s "close")];
    after x9 := W.call "_.items()" [headers];
    OverE W h n x9 ([] : List O) (fun acc i10 s k =>
      after l35 := unp W 2 i10;
      let name := l35.getD 0 W.none;
      let val := l35.getD 1 W.none;
      after x36 := W.call "_.title()" [name];
      k (.inl (acc ++ [(W.tup [x36, val])])) s) (fun acc => W.clo "dict" acc) s fun x11 s =>
      let headers := x11;
      Join (fun (r12 : Unit) s =>
        Join (fun (r13 : O) s =>
          let r' := r13;
          Join (fun (r14 : Unit) s =>
            after x15 := W.call "_.get_full_url()" [req];
            put "url" r' x15;
            after x16 := W.attr "reason" r';
            put "msg" r' x16;
            gives r') fun k =>
            after x17 := W.attr "sock" h';
            after c18 := W.truth x17;
            if c18 = true then
              after x19 := W.attr "sock" h';
              then! W.call "_.close()" [x19];
              put "sock" h' W.none;
              k () s
            else
              k () s) fun k =>
          Handle (fun (e20 : O) s =>
            then! W.call "_.close()" [h'];
            h e20 s) fun h =>
            Join (fun (r21 : Unit) s =>
              after x22 := W.call "_.getresponse()" [h'];
              let r' := x22;
              k r' s) fun k =>
              Handle (fun (e23 : O) s =>
                if (W.isExc "OSError" e23) = true then
                  let err := e23;
                  h (W.exc "URLError" [err]) s
                else
                  h e23 s) fun h =>
                after x24 := W.call "_.get_method()" [req];
                after x25 := W.attr "selector" req;
                after x26 := W.attr "data" req;
                after x27 := W.call "_.has_header(_)" [req, (W.s "Transfer-encoding")];
                then! W.call "_.request(_, _, _, _, encode_chunked=_)" [h', x24, x25, x26, headers, x27];
                k () s) fun k =>
        after x28 := W.attr "_tunnel_host" req;
        after c29 := W.truth x28;
        if c29 = true then
          after x30 := W.call "{}" [];
          let tunnel_headers := x30;
          let proxy_auth_hdr := (W.s "Proxy-Authorization");
          Join (fun (r31 : Unit) s =>
            after x32 := W.attr "_tunnel_host" req;
            then! W.call "_.set_tunnel(_, headers=_)" [h', x32, tunnel_headers];
            k () s) fun k =>
            after c33 := W.test "_ in _" [proxy_auth_hdr, headers];
            if c33 = true then
              after x34 := W.call "_[_]" [headers, proxy_auth_hdr];
              then! W.call "_[_] = _" [tunnel_headers, proxy_auth_hdr, x34];
              then! W.call "del _[_]" [headers, proxy_auth_hdr];
              k () s
            else
              k () s
        else
          k () s
theorem hhOpen_only (n : Nat) : Only (fun a s R => HhOpenIs W n a s (Ret R) (Err R)) (hhOpen W n) := by same_n hhOpen HhOpenIs

/-- `HTTPHandler.http_open`: `do_open` with HTTPConnection. -/
def HhHttpOpenIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1;
  let req := a.2;
  after x1 := W.call "_.do_open(_, _)" [self, (W.glob "http.client.HTTPConnection"), req];
  gives x1
theorem hhHttpOpen_only : Only (fun a s R => HhHttpOpenIs W a s (Ret R) (Err R)) (hhHttpOpen W) := by same_n hhHttpOpen HhHttpOpenIs

/-- `HTTPSHandler.__init__`: The level as for http, by that of HTTPSConnection; the context is the given one, or for None that of http.client; `check_hostname` is set in it if it is not None; it is kept. -/
def HsInitIs (a : O × Option O × Option O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1;
  let debuglevel := a.2.1.getD W.none;
  let context := a.2.2.1.getD W.none;
  let check_hostname := a.2.2.2.getD W.none;
  Join (fun (x1 : O) s =>
    let debuglevel := x1;
    then! W.call "AbstractHTTPHandler.__init__(_, _)" [self, debuglevel];
    Join (fun (r2 : O) s =>
      let context := r2;
      Join (fun (r3 : Unit) s =>
        put "_context" self context;
        gives W.none) fun k =>
        if (!W.isNone check_hostname) = true then
          put "check_hostname" context check_hostname;
          k () s
        else
          k () s) fun k =>
      if (W.isNone context) = true then
        let http_version := (W.glob "http.client.HTTPSConnection._http_vsn");
        after x4 := W.call "http.client._create_https_context(_)" [http_version];
        let context := x4;
        k context s
      else
        k context s) fun k =>
    if (!W.isNone debuglevel) = true then
      k debuglevel s
    else
      after x5 := W.attr "debuglevel" (W.glob "http.client.HTTPSConnection");
      k x5 s
theorem hsInit_only : Only (fun a s R => HsInitIs W a s (Ret R) (Err R)) (hsInit W) := by same_n hsInit HsInitIs

/-- `HTTPSHandler.https_open`: `do_open` with HTTPSConnection and the context. -/
def HsOpenIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1;
  let req := a.2;
  after x1 := W.attr "_context" self;
  after x2 := W.call "_.do_open(_, _, context=_)" [self, (W.glob "http.client.HTTPSConnection"), req, x1];
  gives x2
theorem hsOpen_only : Only (fun a s R => HsOpenIs W a s (Ret R) (Err R)) (hsOpen W) := by same_n hsOpen HsOpenIs

/-- `HTTPCookieProcessor.__init__`: `cookiejar` is the given one, or a new CookieJar() for None. -/
def CpInitIs (a : O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1;
  let cookiejar := a.2.getD W.none;
  after http := W.call "import http.cookiejar" [];
  Join (fun (r1 : O) s =>
    let cookiejar := r1;
    put "cookiejar" self cookiejar;
    gives W.none) fun k =>
    if (W.isNone cookiejar) = true then
      after x2 := W.attr "cookiejar" http;
      after x3 := W.call "_.CookieJar()" [x2];
      let cookiejar := x3;
      k cookiejar s
    else
      k cookiejar s
theorem cpInit_only : Only (fun a s R => CpInitIs W a s (Ret R) (Err R)) (cpInit W) := by same_n cpInit CpInitIs

/-- `HTTPCookieProcessor.http_request`: `add_cookie_header(request)` of the jar; the request. -/
def CpRequestIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1;
  let request := a.2;
  after x1 := W.attr "cookiejar" self;
  then! W.call "_.add_cookie_header(_)" [x1, request];
  gives request
theorem cpRequest_only : Only (fun a s R => CpRequestIs W a s (Ret R) (Err R)) (cpRequest W) := by same_n cpRequest CpRequestIs

/-- `HTTPCookieProcessor.http_response`: `extract_cookies(response, request)` of the jar; the response. -/
def CpResponseIs (a : O × O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1;
  let request := a.2.1;
  let response := a.2.2;
  after x1 := W.attr "cookiejar" self;
  then! W.call "_.extract_cookies(_, _)" [x1, response, request];
  gives response
theorem cpResponse_only : Only (fun a s R => CpResponseIs W a s (Ret R) (Err R)) (cpResponse W) := by same_n cpResponse CpResponseIs

/-- `UnknownHandler.unknown_open`: URLError 'unknown url type: ' and the type. -/
def UhOpenIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1;
  let req := a.2;
  after x1 := W.attr "type" req;
  let type' := x1;
  after x2 := W.call "'unknown url type: %s' % _" [type'];
  h (W.exc "URLError" [x2]) s
theorem uhOpen_only : Only (fun a s R => UhOpenIs W a s (Ret R) (Err R)) (uhOpen W) := by same_n uhOpen UhOpenIs

/-- `parse_keqv_list`: A dict of the items, each split at its first '='; a value whose first and last characters are quotes loses them; the last of equal keys counts. A value '' is an IndexError, an item without '=' a ValueError. -/
def RqKeqvIs (n : Nat) (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let l' := a;
  after x1 := W.call "{}" [];
  let parsed := x1;
  Join (fun (r3 : Unit) s =>
    gives parsed) fun k =>
    OverE W h n l' () (fun (st : Unit) i2 s k =>
      let elt := i2;
      after x4 := W.call "_.split(_, _)" [elt, (W.s "="), (W.int 1)];
      after l5 := unp W 2 x4;
      let k' := l5.getD 0 W.none;
      let v := l5.getD 1 W.none;
      Join (fun (r6 : O) s =>
        let v := r6;
        then! W.call "_[_] = _" [parsed, k', v];
        k (.inl ()) s) fun k =>
        Join (fun (b7 : Bool) s =>
          if b7 = true then
            after x8 := W.call "_[_:_]" [v, (W.int 1), (W.int (-1))];
            let v := x8;
            k v s
          else
            k v s) fun k =>
          after x10 := W.call "_[_]" [v, (W.int 0)];
          after c9 := W.test "_ == _" [x10, (W.s "\"")];
          if c9 = true then
            after x12 := W.call "_[_]" [v, (W.int (-1))];
            after c11 := W.test "_ == _" [x12, (W.s "\"")];
            k c11 s
          else
            k false s) (fun st => st) s k
theorem rqKeqv_only (n : Nat) : Only (fun a s R => RqKeqvIs W n a s (Ret R) (Err R)) (rqKeqv W n) := by same_n rqKeqv RqKeqvIs

/-- `parse_http_list`: The parts between ',' that are not inside quotes, each stripped, an empty last one left out. The quotes stay; inside them a backslash is dropped and the character after it kept. -/
def RqHttpListIs (n : Nat) (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let s' := a;
  after x1 := W.call "[]" [];
  let res := x1;
  let part := (W.s "");
  let escape := (W.bool false);
  let quote := (W.bool false);
  Join (fun (r3 : O × O × O) s =>
    let part := r3.1;
    let escape := r3.2.1;
    let quote := r3.2.2;
    Join (fun (r4 : Unit) s =>
      OverE W h n res ([] : List O) (fun acc part s k =>
        after x6 := W.call "_.strip()" [part];
        k (.inl (acc ++ [x6])) s) (fun acc => W.lst acc) s fun x5 s =>
        gives x5) fun k =>
      after c7 := W.truth part;
      if c7 = true then
        then! W.call "_.append(_)" [res, part];
        k () s
      else
        k () s) fun k =>
    OverE W h n s' (part, escape, quote) (fun (st : O × O × O) i2 s k =>
      let part := st.1;
      let escape := st.2.1;
      let quote := st.2.2;
      let cur := i2;
      after c8 := W.truth escape;
      if c8 = true then
        after x9 := W.call "_ += _" [part, cur];
        let part := x9;
        let escape := (W.bool false);
        k (.inl (part, escape, quote)) s
      else
        after c10 := W.truth quote;
        if c10 = true then
          Join (fun (r11 : (O × O) ⊕ (O × O)) s =>
            SumE r11 (fun v12 s =>
              let escape := v12.1;
              let quote := v12.2;
              after x14 := W.call "_ += _" [part, cur];
              let part := x14;
              k (.inl (part, escape, quote)) s) (fun v13 s =>
              let escape := v13.1;
              let quote := v13.2;
              k (.inl (part, escape, quote)) s) s) fun k =>
            after c15 := W.test "_ == _" [cur, (W.s "\\")];
            if c15 = true then
              let escape := (W.bool true);
              k (.inr (escape, quote)) s
            else
              Join (fun (r16 : O) s =>
                let quote := r16;
                k (.inl (escape, quote)) s) fun k =>
                after c17 := W.test "_ == _" [cur, (W.s "\"")];
                if c17 = true then
                  let quote := (W.bool false);
                  k quote s
                else
                  k quote s
        else
          after c18 := W.test "_ == _" [cur, (W.s ",")];
          if c18 = true then
            then! W.call "_.append(_)" [res, part];
            let part := (W.s "");
            k (.inl (part, escape, quote)) s
          else
            Join (fun (r19 : O) s =>
              let quote := r19;
              after x20 := W.call "_ += _" [part, cur];
              let part := x20;
              k (.inl (part, escape, quote)) s) fun k =>
              after c21 := W.test "_ == _" [cur, (W.s "\"")];
              if c21 = true then
                let quote := (W.bool true);
                k quote s
              else
                k quote s) (fun st => st) s k
theorem rqHttpList_only (n : Nat) : Only (fun a s R => RqHttpListIs W n a s (Ret R) (Err R)) (rqHttpList W n) := by same_n rqHttpList RqHttpListIs
end
end PyLean.CoreLibs.NetMod
