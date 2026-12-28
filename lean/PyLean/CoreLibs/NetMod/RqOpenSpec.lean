import PyLean.CoreLibs.NetMod.RqOpen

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

/-- `OpenerDirector.__init__`: `addheaders` is one User-agent 'Python-urllib/' and the version; `handlers` a new list; four new dicts. -/
def OdInitIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a;
  after x1 := W.call "'Python-urllib/%s' % _" [(W.glob "__version__")];
  let client_version := x1;
  after x2 := W.call "[_]" [(W.tup [(W.s "User-agent"), client_version])];
  put "addheaders" self x2;
  after x3 := W.call "[]" [];
  put "handlers" self x3;
  after x4 := W.call "{}" [];
  put "handle_open" self x4;
  after x5 := W.call "{}" [];
  put "handle_error" self x5;
  after x6 := W.call "{}" [];
  put "process_response" self x6;
  after x7 := W.call "{}" [];
  put "process_request" self x7;
  gives W.none
theorem odInit_only : Only (fun a s R => OdInitIs W a s (Ret R) (Err R)) (odInit W) := by same_n odInit OdInitIs

/-- `OpenerDirector.add_handler`: TypeError if it has no `add_parent`. For each name of `dir(handler)`, without redirect_request, do_open and proxy_open, that has a '_' after its first character: protocol and condition are before and after it. 'open', 'response' and 'request' go to `handle_open`, `process_response`, `process_request` under the protocol; 'error...' to `handle_error[protocol]` under what is after its next '_', as an int if it is one. There the handler is put by `bisect.insort`, or into a new list. If there was one such name, it is also put into `handlers` by `bisect.insort` and gets the opener as parent. -/
def OdAddHandlerIs (n : Nat) (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1;
  let handler := a.2;
  after c1 := W.test "hasattr(_, 'add_parent')" [handler];
  if (!c1) = true then
    after x2 := W.call "type(_)" [handler];
    after x3 := W.call "'expected BaseHandler instance, got %r' % _" [x2];
    h (W.exc "TypeError" [x3]) s
  else
    let added := (W.bool false);
    after x4 := W.call "dir(_)" [handler];
    Join (fun (r6 : O) s =>
      let added := r6;
      after c7 := W.truth added;
      if c7 = true then
        after x8 := W.attr "handlers" self;
        then! W.call "bisect.insort(_, _)" [x8, handler];
        then! W.call "_.add_parent(_)" [handler, self];
        gives W.none
      else
        gives W.none) fun k =>
      OverE W h n x4 added (fun (st : O) i5 s k =>
        let added := st;
        let meth := i5;
        after x10 := W.call "[_, _, _]" [(W.s "redirect_request"), (W.s "do_open"), (W.s "proxy_open")];
        after c9 := W.test "_ in _" [meth, x10];
        if c9 = true then
          k (.inl added) s
        else
          after x11 := W.call "_.find(_)" [meth, (W.s "_")];
          let i := x11;
          after c12 := W.test "_ < _" [i, (W.int 1)];
          if c12 = true then
            k (.inl added) s
          else
            after x13 := W.call "_[:_]" [meth, i];
            let protocol := x13;
            after x14 := W.call "_ + _" [i, (W.int 1)];
            after x15 := W.call "_[_:]" [meth, x14];
            let condition := x15;
            Join (fun (r16 : (O × O × O) ⊕ (O × O × O)) s =>
              SumE r16 (fun v17 s =>
                let j := v17.1;
                let kind := v17.2.1;
                let lookup := v17.2.2;
                after x19 := W.call "[]" [];
                after x20 := W.call "_.setdefault(_, _)" [lookup, kind, x19];
                let handlers := x20;
                Join (fun (r21 : Unit) s =>
                  let added := (W.bool true);
                  k (.inl added) s) fun k =>
                  after c22 := W.truth handlers;
                  if c22 = true then
                    then! W.call "bisect.insort(_, _)" [handlers, handler];
                    k () s
                  else
                    then! W.call "_.append(_)" [handlers, handler];
                    k () s) (fun v18 s =>
                let j := v18.1;
                let kind := v18.2.1;
                let lookup := v18.2.2;
                k (.inl added) s) s) fun k =>
              after x23 := W.call "_.startswith(_)" [condition, (W.s "error")];
              after c24 := W.truth x23;
              if c24 = true then
                after x25 := W.call "_.find(_)" [condition, (W.s "_")];
                after x26 := W.call "_ + _" [x25, i];
                after x27 := W.call "_ + _" [x26, (W.int 1)];
                let j := x27;
                after x28 := W.call "_ + _" [j, (W.int 1)];
                after x29 := W.call "_[_:]" [meth, x28];
                let kind := x29;
                Join (fun (r30 : O) s =>
                  let kind := r30;
                  after x31 := W.attr "handle_error" self;
                  after x32 := W.call "{}" [];
                  after x33 := W.call "_.get(_, _)" [x31, protocol, x32];
                  let lookup := x33;
                  after x34 := W.attr "handle_error" self;
                  then! W.call "_[_] = _" [x34, protocol, lookup];
                  k (.inl (j, kind, lookup)) s) fun k =>
                  Handle (fun (e35 : O) s =>
                    if (W.isExc "ValueError" e35) = true then
                      k kind s
                    else
                      h e35 s) fun h =>
                    after x36 := W.call "int(_)" [kind];
                    let kind := x36;
                    k kind s
              else
                Join (fun (r37 : (O × O) ⊕ (O × O)) s =>
                  SumE r37 (fun v38 s =>
                    let kind := v38.1;
                    let lookup := v38.2;
                    k (.inl (W.none, kind, lookup)) s) (fun v39 s =>
                    let kind := v39.1;
                    let lookup := v39.2;
                    k (.inr (W.none, kind, lookup)) s) s) fun k =>
                  after c40 := W.test "_ == _" [condition, (W.s "open")];
                  if c40 = true then
                    let kind := protocol;
                    after x41 := W.attr "handle_open" self;
                    let lookup := x41;
                    k (.inl (kind, lookup)) s
                  else
                    Join (fun (r42 : (O × O) ⊕ (O × O)) s =>
                      SumE r42 (fun v43 s =>
                        let kind := v43.1;
                        let lookup := v43.2;
                        k (.inl (kind, lookup)) s) (fun v44 s =>
                        let kind := v44.1;
                        let lookup := v44.2;
                        k (.inr (kind, lookup)) s) s) fun k =>
                      after c45 := W.test "_ == _" [condition, (W.s "response")];
                      if c45 = true then
                        let kind := protocol;
                        after x46 := W.attr "process_response" self;
                        let lookup := x46;
                        k (.inl (kind, lookup)) s
                      else
                        after c47 := W.test "_ == _" [condition, (W.s "request")];
                        if c47 = true then
                          let kind := protocol;
                          after x48 := W.attr "process_request" self;
                          let lookup := x48;
                          k (.inl (kind, lookup)) s
                        else
                          k (.inr (W.none, W.none)) s) (fun st => st) s k
theorem odAddHandler_only (n : Nat) : Only (fun a s R => OdAddHandlerIs W n a s (Ret R) (Err R)) (odAddHandler W n) := by same_n odAddHandler OdAddHandlerIs

/-- `OpenerDirector.close`: Constant body: None, without a step. -/
def OdCloseIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a;
  gives W.none
theorem odClose_only : Only (fun a s R => OdCloseIs W a s (Ret R) (Err R)) (odClose W) := by same_n odClose OdCloseIs

/-- `OpenerDirector._call_chain`: The method of each handler in `chain[kind]`, in their order, is called with the arguments; the first result that is not None is given, else None. -/
def OdCallChainIs (n : Nat) (a : O × O × O × O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1;
  let chain := a.2.1;
  let kind := a.2.2.1;
  let meth_name := a.2.2.2.1;
  let args := a.2.2.2.2;
  after x1 := W.call "_.get(_, _)" [chain, kind, (W.tup [])];
  let handlers := x1;
  Join (fun (r3 : Unit ⊕ O) s =>
    SumE r3 (fun v4 s =>
      gives W.none) (fun v5 s =>
      gives v5) s) fun k =>
    OverE W h n handlers () (fun (st : Unit) i2 s k =>
      let handler := i2;
      after x6 := W.call "getattr(_, _)" [handler, meth_name];
      let func := x6;
      after x7 := W.call "_(*_)" [func, args];
      let result := x7;
      if (!W.isNone result) = true then
        k (.inr (.inr result)) s
      else
        k (.inl ()) s) (fun st => (.inl st)) s k
theorem odCallChain_only (n : Nat) : Only (fun a s R => OdCallChainIs W n a s (Ret R) (Err R)) (odCallChain W n) := by same_n odCallChain OdCallChainIs

/-- `OpenerDirector.open`: A text becomes `Request(fullurl, data)`; of another object `data` is set if it is not None. `timeout` is set. `<type>_request` of each processor for the type gives the next request; then the audit event 'urllib.Request'; `_open`; then `<type>_response` of each processor gives the next response. The type is that of before the processors. -/
def OdOpenIs (n : Nat) (a : O × O × Option O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1;
  let fullurl := a.2.1;
  let data := a.2.2.1.getD W.none;
  let timeout := a.2.2.2.getD (W.glob "socket._GLOBAL_DEFAULT_TIMEOUT");
  Join (fun (r1 : O) s =>
    let req := r1;
    put "timeout" req timeout;
    after x2 := W.attr "type" req;
    let protocol := x2;
    after x3 := W.call "_ + _" [protocol, (W.s "_request")];
    let meth_name := x3;
    after x4 := W.attr "process_request" self;
    after x5 := W.call "[]" [];
    after x6 := W.call "_.get(_, _)" [x4, protocol, x5];
    Join (fun (r8 : O × O × O) s =>
      let processor := r8.1;
      let meth := r8.2.1;
      let req := r8.2.2;
      after x9 := W.attr "full_url" req;
      after x10 := W.attr "data" req;
      after x11 := W.attr "headers" req;
      after x12 := W.call "_.get_method()" [req];
      then! W.call "sys.audit(_, _, _, _, _)" [(W.s "urllib.Request"), x9, x10, x11, x12];
      after x13 := W.call "_._open(_, _)" [self, req, data];
      let response := x13;
      after x14 := W.call "_ + _" [protocol, (W.s "_response")];
      let meth_name := x14;
      after x15 := W.attr "process_response" self;
      after x16 := W.call "[]" [];
      after x17 := W.call "_.get(_, _)" [x15, protocol, x16];
      Join (fun (r19 : O × O × O) s =>
        let processor := r19.1;
        let meth := r19.2.1;
        let response := r19.2.2;
        gives response) fun k =>
        OverE W h n x17 (processor, meth, response) (fun (st : O × O × O) i18 s k =>
          let processor := st.1;
          let meth := st.2.1;
          let response := st.2.2;
          let processor := i18;
          after x20 := W.call "getattr(_, _)" [processor, meth_name];
          let meth := x20;
          after x21 := W.call "_(_, _)" [meth, req, response];
          let response := x21;
          k (.inl (processor, meth, response)) s) (fun st => st) s k) fun k =>
      OverE W h n x6 (W.none, W.none, req) (fun (st : O × O × O) i7 s k =>
        let processor := st.1;
        let meth := st.2.1;
        let req := st.2.2;
        let processor := i7;
        after x22 := W.call "getattr(_, _)" [processor, meth_name];
        let meth := x22;
        after x23 := W.call "_(_)" [meth, req];
        let req := x23;
        k (.inl (processor, meth, req)) s) (fun st => st) s k) fun k =>
    after c24 := W.test "isinstance(_, str)" [fullurl];
    if c24 = true then
      after x25 := W.call "Request(_, _)" [fullurl, data];
      let req := x25;
      k req s
    else
      let req := fullurl;
      Join (fun (r26 : Unit) s =>
        k req s) fun k =>
        if (!W.isNone data) = true then
          put "data" req data;
          k () s
        else
          k () s
theorem odOpen_only (n : Nat) : Only (fun a s R => OdOpenIs W n a s (Ret R) (Err R)) (odOpen W n) := by same_n odOpen OdOpenIs

/-- `OpenerDirector._open`: The chain 'default', then that of the type, then 'unknown': the first true result of the first two is given, else the result of the third. -/
def OdOpenInnerIs (a : O × O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1;
  let req := a.2.1;
  let data := a.2.2.getD W.none;
  after x1 := W.attr "handle_open" self;
  after x2 := W.call "_._call_chain(_, _, _, _)" [self, x1, (W.s "default"), (W.s "default_open"), req];
  let result := x2;
  after c3 := W.truth result;
  if c3 = true then
    gives result
  else
    after x4 := W.attr "type" req;
    let protocol := x4;
    after x5 := W.attr "handle_open" self;
    after x6 := W.call "_ + _" [protocol, (W.s "_open")];
    after x7 := W.call "_._call_chain(_, _, _, _)" [self, x5, protocol, x6, req];
    let result := x7;
    after c8 := W.truth result;
    if c8 = true then
      gives result
    else
      after x9 := W.attr "handle_open" self;
      after x10 := W.call "_._call_chain(_, _, _, _)" [self, x9, (W.s "unknown"), (W.s "unknown_open"), req];
      gives x10
theorem odOpenInner_only : Only (fun a s R => OdOpenInnerIs W a s (Ret R) (Err R)) (odOpenInner W) := by same_n odOpenInner OdOpenInnerIs

/-- `OpenerDirector.error`: For 'http' and 'https' the chain of `handle_error['http']` for the code, which is the third argument, with 'http_error_<code>'; without a true result that of 'default' with 'http_error_default'. For another protocol `<proto>_error` in `handle_error`, and None without a true result. -/
def OdErrorIs (a : O × O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1;
  let proto := a.2.1;
  let args := a.2.2;
  Join (fun (r1 : O × O × O × O × O) s =>
    let dict := r1.1;
    let proto := r1.2.1;
    let meth_name := r1.2.2.1;
    let http_err := r1.2.2.2.1;
    let orig_args := r1.2.2.2.2;
    after x2 := W.call "_ + _" [(W.tup [dict, proto, meth_name]), args];
    let args := x2;
    after x3 := W.call "_._call_chain(*_)" [self, args];
    let result := x3;
    after c4 := W.truth result;
    if c4 = true then
      gives result
    else
      after c5 := W.truth http_err;
      if c5 = true then
        after x6 := W.call "_ + _" [(W.tup [dict, (W.s "default"), (W.s "http_error_default")]), orig_args];
        let args := x6;
        after x7 := W.call "_._call_chain(*_)" [self, args];
        gives x7
      else
        gives W.none) fun k =>
    after c8 := W.test "_ in _" [proto, (W.tup [(W.s "http"), (W.s "https")])];
    if c8 = true then
      after x9 := W.attr "handle_error" self;
      after x10 := W.call "_[_]" [x9, (W.s "http")];
      let dict := x10;
      after x11 := W.call "_[_]" [args, (W.int 2)];
      let proto := x11;
      after x12 := W.call "'http_error_%s' % _" [proto];
      let meth_name := x12;
      let http_err := (W.int 1);
      let orig_args := args;
      k (dict, proto, meth_name, http_err, orig_args) s
    else
      after x13 := W.attr "handle_error" self;
      let dict := x13;
      after x14 := W.call "_ + _" [proto, (W.s "_error")];
      let meth_name := x14;
      let http_err := (W.int 0);
      k (dict, proto, meth_name, http_err, W.none) s
theorem odError_only : Only (fun a s R => OdErrorIs W a s (Ret R) (Err R)) (odError W) := by same_n odError OdErrorIs

/-- `build_opener`: A new OpenerDirector gets one new handler of each of the nine default classes, and HTTPSHandler if there is ssl, without those of which a given class is a subclass or a given handler an instance; then the given handlers in their order, a class is called first. -/
def OdBuildIs (n : Nat) (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let handlers := a;
  after x1 := W.call "OpenerDirector()" [];
  let opener := x1;
  after x2 := W.call "[_, _, _, _, _, _, _, _, _]" [(W.glob "ProxyHandler"), (W.glob "UnknownHandler"), (W.glob "HTTPHandler"), (W.glob "HTTPDefaultErrorHandler"), (W.glob "HTTPRedirectHandler"), (W.glob "FTPHandler"), (W.glob "FileHandler"), (W.glob "HTTPErrorProcessor"), (W.glob "DataHandler")];
  let default_classes := x2;
  Join (fun (r3 : Unit) s =>
    after x4 := W.call "set()" [];
    let skip' := x4;
    Join (fun (r6 : O) s =>
      let klass := r6;
      Join (fun (r8 : O) s =>
        let klass := r8;
        Join (fun (r10 : O) s =>
          let klass := r10;
          Join (fun (r12 : Unit) s =>
            gives opener) fun k =>
            OverE W h n handlers () (fun (st : Unit) i11 s k =>
              let h' := i11;
              Join (fun (r13 : O) s =>
                let h' := r13;
                then! W.call "_.add_handler(_)" [opener, h'];
                k (.inl ()) s) fun k =>
                after c14 := W.test "isinstance(_, type)" [h'];
                if c14 = true then
                  after x15 := W.call "_()" [h'];
                  let h' := x15;
                  k h' s
                else
                  k h' s) (fun st => st) s k) fun k =>
          OverE W h n default_classes klass (fun (st : O) i9 s k =>
            let klass := st;
            let klass := i9;
            after x16 := W.call "_()" [klass];
            then! W.call "_.add_handler(_)" [opener, x16];
            k (.inl klass) s) (fun st => st) s k) fun k =>
        OverE W h n skip' klass (fun (st : O) i7 s k =>
          let klass := st;
          let klass := i7;
          then! W.call "_.remove(_)" [default_classes, klass];
          k (.inl klass) s) (fun st => st) s k) fun k =>
      OverE W h n default_classes W.none (fun (st : O) i5 s k =>
        let klass := st;
        let klass := i5;
        Join (fun (r18 : O) s =>
          let check := r18;
          k (.inl klass) s) fun k =>
          OverE W h n handlers W.none (fun (st : O) i17 s k =>
            let check := st;
            let check := i17;
            Join (fun (r19 : Unit) s =>
              k (.inl check) s) fun k =>
              after c20 := W.test "isinstance(_, type)" [check];
              if c20 = true then
                Join (fun (r21 : Unit) s =>
                  k () s) fun k =>
                  after c22 := W.test "issubclass(_, _)" [check, klass];
                  if c22 = true then
                    then! W.call "_.add(_)" [skip', klass];
                    k () s
                  else
                    k () s
              else
                Join (fun (r23 : Unit) s =>
                  k () s) fun k =>
                  after c24 := W.test "isinstance(_, _)" [check, klass];
                  if c24 = true then
                    then! W.call "_.add(_)" [skip', klass];
                    k () s
                  else
                    k () s) (fun st => st) s k) (fun st => st) s k) fun k =>
    after c25 := W.test "hasattr(_, 'HTTPSConnection')" [(W.glob "http.client")];
    if c25 = true then
      then! W.call "_.append(_)" [default_classes, (W.glob "HTTPSHandler")];
      k () s
    else
      k () s
theorem odBuild_only (n : Nat) : Only (fun a s R => OdBuildIs W n a s (Ret R) (Err R)) (odBuild W n) := by same_n odBuild OdBuildIs

/-- `BaseHandler.add_parent`: `parent` is set; None. -/
def BhAddParentIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1;
  let parent := a.2;
  put "parent" self parent;
  gives W.none
theorem bhAddParent_only : Only (fun a s R => BhAddParentIs W a s (Ret R) (Err R)) (bhAddParent W) := by same_n bhAddParent BhAddParentIs

/-- `BaseHandler.close`: Constant body: None, without a step. -/
def BhCloseIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a;
  gives W.none
theorem bhClose_only : Only (fun a s R => BhCloseIs W a s (Ret R) (Err R)) (bhClose W) := by same_n bhClose BhCloseIs

/-- `BaseHandler.__lt__`: True if the other has no `handler_order`, else whether that of self is less. -/
def BhLtIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1;
  let other := a.2;
  after c1 := W.test "hasattr(_, 'handler_order')" [other];
  if (!c1) = true then
    gives (W.bool true)
  else
    after x2 := W.attr "handler_order" self;
    after x3 := W.attr "handler_order" other;
    after x4 := W.call "_ < _" [x2, x3];
    gives x4
theorem bhLt_only : Only (fun a s R => BhLtIs W a s (Ret R) (Err R)) (bhLt W) := by same_n bhLt BhLtIs

/-- `HTTPErrorProcessor.http_response`: The response itself for a code from 200 to 299, else what `parent.error('http', request, response, code, msg, hdrs)` gives. -/
def EpResponseIs (a : O × O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1;
  let request := a.2.1;
  let response := a.2.2;
  after x1 := W.attr "code" response;
  after x2 := W.attr "msg" response;
  after x3 := W.call "_.info()" [response];
  after l4 := unp W 3 (W.tup [x1, x2, x3]);
  let code := l4.getD 0 W.none;
  let msg := l4.getD 1 W.none;
  let hdrs := l4.getD 2 W.none;
  Join (fun (r5 : O) s =>
    let response := r5;
    gives response) fun k =>
    Join (fun (b6 : Bool) s =>
      if (!b6) = true then
        after x7 := W.attr "parent" self;
        after x8 := W.call "_.error(_, _, _, _, _, _)" [x7, (W.s "http"), request, response, code, msg, hdrs];
        let response := x8;
        k response s
      else
        k response s) fun k =>
      after c9 := W.test "_ <= _" [(W.int 200), code];
      if c9 = true then
        after c10 := W.test "_ < _" [code, (W.int 300)];
        k c10 s
      else
        k false s
theorem epResponse_only : Only (fun a s R => EpResponseIs W a s (Ret R) (Err R)) (epResponse W) := by same_n epResponse EpResponseIs

/-- `HTTPDefaultErrorHandler.http_error_default`: HTTPError with the full url, code, message, headers and file. -/
def DhDefaultIs (a : O × O × O × O × O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1;
  let req := a.2.1;
  let fp := a.2.2.1;
  let code := a.2.2.2.1;
  let msg := a.2.2.2.2.1;
  let hdrs := a.2.2.2.2.2;
  after x1 := W.attr "full_url" req;
  h (W.exc "HTTPError" [x1, code, msg, hdrs, fp]) s
theorem dhDefault_only : Only (fun a s R => DhDefaultIs W a s (Ret R) (Err R)) (dhDefault W) := by same_n dhDefault DhDefaultIs

/-- `HTTPRedirectHandler.redirect_request`: HTTPError unless the code is 301, 302, 303, 307 or 308 and the method GET or HEAD, or 301, 302 or 303 and POST. Else a new Request to the url with its spaces quoted: HEAD for HEAD, else GET, without data, with the headers but content-length and content-type, the same `origin_req_host`, unverifiable. -/
def RhRequestIs (n : Nat) (a : O × O × O × O × O × O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1;
  let req := a.2.1;
  let fp := a.2.2.1;
  let code := a.2.2.2.1;
  let msg := a.2.2.2.2.1;
  let headers := a.2.2.2.2.2.1;
  let newurl := a.2.2.2.2.2.2;
  after x1 := W.call "_.get_method()" [req];
  let m := x1;
  Join (fun (b2 : Bool) s =>
    if (!b2) = true then
      after x3 := W.attr "full_url" req;
      h (W.exc "HTTPError" [x3, code, msg, headers, fp]) s
    else
      after x4 := W.call "_.replace(_, _)" [newurl, (W.s " "), (W.s "%20")];
      let newurl := x4;
      let CONTENT_HEADERS := (W.tup [(W.s "content-length"), (W.s "content-type")]);
      after x5 := W.attr "headers" req;
      after x6 := W.call "_.items()" [x5];
      OverE W h n x6 ([] : List O) (fun acc i7 s k =>
        after l13 := unp W 2 i7;
        let k' := l13.getD 0 W.none;
        let v := l13.getD 1 W.none;
        after x15 := W.call "_.lower()" [k'];
        after c14 := W.test "_ in _" [x15, CONTENT_HEADERS];
        if (!c14) = true then
          k (.inl (acc ++ [(W.tup [k', v])])) s
        else
          k (.inl acc) s) (fun acc => W.clo "dict" acc) s fun x8 s =>
        let newheaders := x8;
        Join (fun (x9 : O) s =>
          after x10 := W.attr "origin_req_host" req;
          after x11 := W.call "Request(_, method=_, headers=_, origin_req_host=_, unverifiable=_)" [newurl, x9, newheaders, x10, (W.bool true)];
          gives x11) fun k =>
          after c12 := W.test "_ == _" [m, (W.s "HEAD")];
          if c12 = true then
            k (W.s "HEAD") s
          else
            k (W.s "GET") s) fun k =>
    Join (fun (b16 : Bool) s =>
      if b16 = true then
        k true s
      else
        Join (fun (b17 : Bool) s =>
          k b17 s) fun k =>
          after c18 := W.test "_ in _" [code, (W.tup [(W.int 301), (W.int 302), (W.int 303)])];
          if c18 = true then
            after c19 := W.test "_ == _" [m, (W.s "POST")];
            k c19 s
          else
            k false s) fun k =>
      after c20 := W.test "_ in _" [code, (W.tup [(W.int 301), (W.int 302), (W.int 303), (W.int 307), (W.int 308)])];
      if c20 = true then
        after c21 := W.test "_ in _" [m, (W.tup [(W.s "GET"), (W.s "HEAD")])];
        k c21 s
      else
        k false s
theorem rhRequest_only (n : Nat) : Only (fun a s R => RhRequestIs W n a s (Ret R) (Err R)) (rhRequest W n) := by same_n rhRequest RhRequestIs

/-- `HTTPRedirectHandler.http_error_302`: None without a header location or, else, uri. Another scheme than http, https, ftp or '' is an HTTPError. An empty path after a host becomes '/'; the url is quoted and joined with that of the request; None if `redirect_request` gives None. The dict of the visited urls goes from request to request: HTTPError with `inf_msg` if this url was visited `max_repeats` times or the dict has `max_redirections` urls; else it is counted, the response is read and closed, and the new request is opened with the same timeout. -/
def RhError302Is (a : O × O × O × O × O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1;
  let req := a.2.1;
  let fp := a.2.2.1;
  let code := a.2.2.2.1;
  let msg := a.2.2.2.2.1;
  let headers := a.2.2.2.2.2;
  Join (fun (r1 : O ⊕ O) s =>
    SumE r1 (fun v2 s =>
      let newurl := v2;
      after x4 := W.call "urlparse(_)" [newurl];
      let urlparts := x4;
      after x6 := W.attr "scheme" urlparts;
      after c5 := W.test "_ in _" [x6, (W.tup [(W.s "http"), (W.s "https"), (W.s "ftp"), (W.s "")])];
      if (!c5) = true then
        after x7 := W.call "\"%s - Redirection to url '%s' is not allowed\" % (_, _)" [msg, newurl];
        h (W.exc "HTTPError" [newurl, code, x7, headers, fp]) s
      else
        Join (fun (r8 : O) s =>
          let urlparts := r8;
          after x9 := W.call "urlunparse(_)" [urlparts];
          let newurl := x9;
          after x10 := W.call "quote(_, encoding=_, safe=_)" [newurl, (W.s "iso-8859-1"), (W.glob "string.punctuation")];
          let newurl := x10;
          after x11 := W.attr "full_url" req;
          after x12 := W.call "urljoin(_, _)" [x11, newurl];
          let newurl := x12;
          after x13 := W.call "_.redirect_request(_, _, _, _, _, _)" [self, req, fp, code, msg, headers, newurl];
          let new := x13;
          if (W.isNone new) = true then
            gives W.none
          else
            Join (fun (r14 : O) s =>
              let visited := r14;
              after x15 := W.call "_.get(_, _)" [visited, newurl, (W.int 0)];
              after x16 := W.call "_ + _" [x15, (W.int 1)];
              then! W.call "_[_] = _" [visited, newurl, x16];
              then! W.call "_.read()" [fp];
              then! W.call "_.close()" [fp];
              after x17 := W.attr "parent" self;
              after x18 := W.attr "timeout" req;
              after x19 := W.call "_.open(_, timeout=_)" [x17, new, x18];
              gives x19) fun k =>
              after c20 := W.test "hasattr(_, 'redirect_dict')" [req];
              if c20 = true then
                after x21 := W.attr "redirect_dict" req;
                let visited := x21;
                put "redirect_dict" new x21;
                Join (fun (b22 : Bool) s =>
                  if b22 = true then
                    after x23 := W.attr "full_url" req;
                    after x24 := W.attr "inf_msg" self;
                    after x25 := W.call "_ + _" [x24, msg];
                    h (W.exc "HTTPError" [x23, code, x25, headers, fp]) s
                  else
                    k visited s) fun k =>
                  after x27 := W.call "_.get(_, _)" [visited, newurl, (W.int 0)];
                  after x28 := W.attr "max_repeats" self;
                  after c26 := W.test "_ >= _" [x27, x28];
                  if c26 = true then
                    k true s
                  else
                    after x30 := W.call "len(_)" [visited];
                    after x31 := W.attr "max_redirections" self;
                    after c29 := W.test "_ >= _" [x30, x31];
                    k c29 s
              else
                after x32 := W.call "{}" [];
                let visited := x32;
                put "redirect_dict" new x32;
                put "redirect_dict" req x32;
                k visited s) fun k =>
          Join (fun (b33 : Bool) s =>
            if b33 = true then
              after x34 := W.call "list(_)" [urlparts];
              let urlparts := x34;
              then! W.call "_[_] = _" [urlparts, (W.int 2), (W.s "/")];
              k urlparts s
            else
              k urlparts s) fun k =>
            after x35 := W.attr "path" urlparts;
            after c36 := W.truth x35;
            if (!c36) = true then
              after x37 := W.attr "netloc" urlparts;
              after c38 := W.truth x37;
              k c38 s
            else
              k false s) (fun v3 s =>
      gives v3) s) fun k =>
    after c39 := W.test "_ in _" [(W.s "location"), headers];
    if c39 = true then
      after x40 := W.call "_[_]" [headers, (W.s "location")];
      let newurl := x40;
      k (.inl newurl) s
    else
      after c41 := W.test "_ in _" [(W.s "uri"), headers];
      if c41 = true then
        after x42 := W.call "_[_]" [headers, (W.s "uri")];
        let newurl := x42;
        k (.inl newurl) s
      else
        k (.inr W.none) s
theorem rhError302_only : Only (fun a s R => RhError302Is W a s (Ret R) (Err R)) (rhError302 W) := by same_n rhError302 RhError302Is

/-- `_parse_proxy`: Scheme, user, password and host with port. What does not have '/' after its scheme has none, and all of it is the authority; '/' without '//' is a ValueError; else the authority ends at the first '/' after the host, which is after the first '@' if there is one. Without user information user and password are None. -/
def RqParseProxyIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let proxy := a;
  after x1 := W.call "_splittype(_)" [proxy];
  after l2 := unp W 2 x1;
  let scheme := l2.getD 0 W.none;
  let r_scheme := l2.getD 1 W.none;
  Join (fun (r3 : O × O) s =>
    let scheme := r3.1;
    let authority := r3.2;
    after x4 := W.call "_splituser(_)" [authority];
    after l5 := unp W 2 x4;
    let userinfo := l5.getD 0 W.none;
    let hostport := l5.getD 1 W.none;
    Join (fun (r6 : O × O) s =>
      let user := r6.1;
      let password := r6.2;
      gives (W.tup [scheme, user, password, hostport])) fun k =>
      if (!W.isNone userinfo) = true then
        after x7 := W.call "_splitpasswd(_)" [userinfo];
        after l8 := unp W 2 x7;
        let user := l8.getD 0 W.none;
        let password := l8.getD 1 W.none;
        k (user, password) s
      else
        let user := W.none;
        let password := W.none;
        k (user, password) s) fun k =>
    after x9 := W.call "_.startswith(_)" [r_scheme, (W.s "/")];
    after c10 := W.truth x9;
    if (!c10) = true then
      let scheme := W.none;
      let authority := proxy;
      k (scheme, authority) s
    else
      after x11 := W.call "_.startswith(_)" [r_scheme, (W.s "//")];
      after c12 := W.truth x11;
      if (!c12) = true then
        after x13 := W.call "'proxy URL with no authority: %r' % _" [proxy];
        h (W.exc "ValueError" [x13]) s
      else
        Join (fun (r14 : O) s =>
          let end' := r14;
          Join (fun (r15 : O) s =>
            let end' := r15;
            after x16 := W.call "_[_:_]" [r_scheme, (W.int 2), end'];
            let authority := x16;
            k (scheme, authority) s) fun k =>
            after c17 := W.test "_ == _" [end', (W.int (-1))];
            if c17 = true then
              let end' := W.none;
              k end' s
            else
              k end' s) fun k =>
          after c18 := W.test "_ in _" [(W.s "@"), r_scheme];
          if c18 = true then
            after x19 := W.call "_.find(_)" [r_scheme, (W.s "@")];
            let host_separator := x19;
            after x20 := W.call "_.find(_, _)" [r_scheme, (W.s "/"), host_separator];
            let end' := x20;
            k end' s
          else
            after x21 := W.call "_.find(_, _)" [r_scheme, (W.s "/"), (W.int 2)];
            let end' := x21;
            k end' s
theorem rqParseProxy_only : Only (fun a s R => RqParseProxyIs W a s (Ret R) (Err R)) (rqParseProxy W) := by same_n rqParseProxy RqParseProxyIs

/-- `ProxyHandler.__init__`: The given proxies, or `getproxies()` for None; an AssertionError without `keys`; `proxies` is set, and for each `<type>_open`, with the type in lower case, is a function that calls `proxy_open` with that url and type. -/
def PhInitIs (n : Nat) (a : O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1;
  let proxies := a.2.getD W.none;
  Join (fun (r1 : O) s =>
    let proxies := r1;
    after c2 := W.test "hasattr(_, 'keys')" [proxies];
    if (!c2) = true then
      h (W.exc "AssertionError" [(W.s "proxies must be a mapping")]) s
    else
      put "proxies" self proxies;
      after x3 := W.call "_.items()" [proxies];
      Join (fun (r5 : Unit) s =>
        gives W.none) fun k =>
        OverE W h n x3 () (fun (st : Unit) i4 s k =>
          after l6 := unp W 2 i4;
          let type' := l6.getD 0 W.none;
          let url := l6.getD 1 W.none;
          after x7 := W.call "_.lower()" [type'];
          let type' := x7;
          after x8 := W.call "'%s_open' % _" [type'];
          after x9 := W.attr "proxy_open" self;
          then! W.call "setattr(_, _, _)" [self, x8, (W.clo "lambda r, proxy=url, type=type, meth=self.proxy_open: meth(r, proxy, type)" [url, type', x9, self, url])];
          k (.inl ()) s) (fun st => st) s k) fun k =>
    if (W.isNone proxies) = true then
      after x10 := W.call "getproxies()" [];
      let proxies := x10;
      k proxies s
    else
      k proxies s
theorem phInit_only (n : Nat) : Only (fun a s R => PhInitIs W n a s (Ret R) (Err R)) (phInit W n) := by same_n phInit PhInitIs

/-- `ProxyHandler.proxy_open`: The parts of the proxy, its type being that of the request if it has none. None if the host is true and `proxy_bypass` of it. With user and password the header Proxy-authorization is Basic with both unquoted. The proxy is set in the request; None if its type is the old type of the request or that is https, so that the next handler goes on; else the request is opened again with its timeout. -/
def PhOpenIs (a : O × O × O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let self := a.1;
  let req := a.2.1;
  let proxy := a.2.2.1;
  let type' := a.2.2.2;
  after x1 := W.attr "type" req;
  let orig_type := x1;
  after x2 := W.call "_parse_proxy(_)" [proxy];
  after l3 := unp W 4 x2;
  let proxy_type := l3.getD 0 W.none;
  let user := l3.getD 1 W.none;
  let password := l3.getD 2 W.none;
  let hostport := l3.getD 3 W.none;
  Join (fun (r4 : O) s =>
    let proxy_type := r4;
    Join (fun (b5 : Bool) s =>
      if b5 = true then
        gives W.none
      else
        Join (fun (r6 : Unit) s =>
          after x7 := W.call "unquote(_)" [hostport];
          let hostport := x7;
          then! W.call "_.set_proxy(_, _)" [req, hostport, proxy_type];
          Join (fun (b8 : Bool) s =>
            if b8 = true then
              gives W.none
            else
              after x9 := W.attr "parent" self;
              after x10 := W.attr "timeout" req;
              after x11 := W.call "_.open(_, timeout=_)" [x9, req, x10];
              gives x11) fun k =>
            after c12 := W.test "_ == _" [orig_type, proxy_type];
            if c12 = true then
              k true s
            else
              after c13 := W.test "_ == _" [orig_type, (W.s "https")];
              k c13 s) fun k =>
          Join (fun (b14 : Bool) s =>
            if b14 = true then
              after x15 := W.call "unquote(_)" [user];
              after x16 := W.call "unquote(_)" [password];
              after x17 := W.call "'%s:%s' % (_, _)" [x15, x16];
              let user_pass := x17;
              after x18 := W.call "_.encode()" [user_pass];
              after x19 := W.call "base64.b64encode(_)" [x18];
              after x20 := W.call "_.decode(_)" [x19, (W.s "ascii")];
              let creds := x20;
              after x21 := W.call "_ + _" [(W.s "Basic "), creds];
              then! W.call "_.add_header(_, _)" [req, (W.s "Proxy-authorization"), x21];
              k () s
            else
              k () s) fun k =>
            after c22 := W.truth user;
            if c22 = true then
              after c23 := W.truth password;
              k c23 s
            else
              k false s) fun k =>
      after x24 := W.attr "host" req;
      after c25 := W.truth x24;
      if c25 = true then
        after x26 := W.attr "host" req;
        after x27 := W.call "proxy_bypass(_)" [x26];
        after c28 := W.truth x27;
        k c28 s
      else
        k false s) fun k =>
    if (W.isNone proxy_type) = true then
      let proxy_type := orig_type;
      k proxy_type s
    else
      k proxy_type s
theorem phOpen_only : Only (fun a s R => PhOpenIs W a s (Ret R) (Err R)) (phOpen W) := by same_n phOpen PhOpenIs
end
end PyLean.CoreLibs.NetMod
