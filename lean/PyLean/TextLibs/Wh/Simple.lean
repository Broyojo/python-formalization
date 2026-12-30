import PyLean.TextLibs.Wh.Util

/-! Lib/wsgiref/simple_server.py, CPython 3.15.2, with its laws. The first argument of a method is self. -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-! ### ServerHandler.close (:31-37), and the methods of WSGIServer (:47-66) -/
def shutLog (o : V) : M V := finalM (do let f ← readP (← readP o "request_handler") "log_request"; let c ← Hs.headAt 32 (← readP o "status"); let _ ← callV f [c, ← readP o "bytes_sent"]; return .none) (call "SimpleHandler.close" [o])
def ShutLogAt (o : V) (w : World) (s : S) (y : R V) : Prop := Final (fun r => ReadP o "request_handler" w s r fun h s => ReadP h "log_request" w s r fun f s => ReadP o "status" w s r fun c s => Hs.HeadAt 32 c w s r fun c s => ReadP o "bytes_sent" w s r fun n s => Called f [c, n] [] w s r fun _ s => r = (.ok .none, s)) y
  fun s K => On (w.ask "SimpleHandler.close" [o] s) y fun _ s => K s
theorem shutLog_iff {o w s y} : ShutLogAt o w s y ↔ y = shutLog o w s := by
  unfold ShutLogAt shutLog; refine final_iff (fun _ => ?_) fun _ _ => on_iff fun _ _ => Iff.rfl
  simp only [bind_run]; exact readP_iff fun _ _ => readP_iff fun _ _ => readP_iff fun _ _ => Hs.headAt_iff fun _ _ => readP_iff fun _ _ => called_iff fun _ _ => Iff.rfl
def bindM (o : V) : M V := do let _ ← call "HTTPServer.server_bind" [o]; let _ ← meth o "setup_environ"; return .none
def BindAt (o : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "HTTPServer.server_bind" [o] s) y fun _ s => Meth o "setup_environ" [] w s y fun _ s => y = (.ok .none, s)
theorem bind_iff {o w s y} : BindAt o w s y ↔ y = bindM o w s := by unfold BindAt bindM; simp only [bind_run]; exact on_iff fun _ _ => meth_iff fun _ _ => Iff.rfl
/-- The new dict is in self.base_environ before its first item is set. -/
def baseEnv (o : V) : M V := do
  let e ← newM 0 (.dict .nil); let _ ← setV o "base_environ" e; let _ ← setAt e "SERVER_NAME" (← readP o "server_name"); let _ ← setAt e "GATEWAY_INTERFACE" (st "CGI/1.1"); let _ ← setAt e "SERVER_PORT" (.str (← strB (← readP o "server_port")))
  let _ ← setAt e "REMOTE_HOST" (st ""); let _ ← setAt e "CONTENT_LENGTH" (st ""); let _ ← setAt e "SCRIPT_NAME" (st ""); return .none
def BaseEnvAt (o : V) (w : World) (s : S) (y : R V) : Prop := ∀ e, e = newV s 0 (.dict .nil) → Put o "base_environ" e w s y fun s => ReadP o "server_name" w s y fun n s => SetAt e "SERVER_NAME" n w s y fun s => SetAt e "GATEWAY_INTERFACE" (.str (cs "CGI/1.1")) w s y fun s =>
  ReadP o "server_port" w s y fun p s => StrB p w s y fun p s => SetAt e "SERVER_PORT" (.str p) w s y fun s => SetAt e "REMOTE_HOST" (.str []) w s y fun s => SetAt e "CONTENT_LENGTH" (.str []) w s y fun s => SetAt e "SCRIPT_NAME" (.str []) w s y fun s => y = (.ok .none, s)
theorem baseEnv_iff {o w s y} : BaseEnvAt o w s y ↔ y = baseEnv o w s := by
  unfold BaseEnvAt baseEnv; rw [forall_eq]; simp only [bind_run, newM_run, then_ok]
  exact put_iff fun _ _ => readP_iff fun _ _ => setAt_iff fun _ _ => setAt_iff fun _ _ => readP_iff fun _ _ => strB_iff fun _ _ => setAt_iff fun _ _ => setAt_iff fun _ _ => setAt_iff fun _ _ => setAt_iff fun _ _ => Iff.rfl
def getApp (o : V) : M V := readP o "application"
def GetAppAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "application" w s y fun v s => y = (.ok v, s)
theorem getApp_iff {o w s y} : GetAppAt o w s y ↔ y = getApp o w s := readP_end
def setApp (a : V × V) : M V := do let _ ← setV a.1 "application" a.2; return .none
def SetAppAt (a : V × V) (w : World) (s : S) (y : R V) : Prop := Put a.1 "application" a.2 w s y fun s => y = (.ok .none, s)
theorem setApp_iff {a w s y} : SetAppAt a w s y ↔ y = setApp a w s := by unfold SetAppAt setApp; steps2

/-! ### WSGIRequestHandler (:74-129) -/
def fewX : X := valueX (cs "not enough values to unpack (expected 2, got 1)")
/-- `a, b = v.split('?', 1)` -/
def cutQ (v : V) : M (V × V) := textOr v (fun t => if 63 ∈ t then return (.str (t.takeWhile (· ≠ 63)), .str ((t.dropWhile (· ≠ 63)).drop 1)) else raise fewX) do unpackTwo (← meth v "split" [st "?", .int 1])
def CutQ {β : Type} (v : V) (w : World) (s : S) (y : R β) (K : V → V → S → Prop) : Prop := TextOr v
  (fun t => (∀ a b, t = a ++ 63 :: b → 63 ∉ a → K (.str a) (.str b) s) ∧ (63 ∉ t → y = (.error (valueX (cs "not enough values to unpack (expected 2, got 1)")), s))) (Meth v "split" [.str (cs "?"), .int 1] w s y fun l s => UnpackTwo l w s y K)
theorem cut_unique {c : Nat} {a b : T} (h : c ∉ a) : (a ++ c :: b).takeWhile (· ≠ c) = a ∧ ((a ++ c :: b).dropWhile (· ≠ c)).drop 1 = b := by
  have g : ∀ x ∈ a, (decide (x ≠ c)) = true := fun x m => by simp; rintro rfl; exact h m
  rw [List.takeWhile_append_of_pos g, List.dropWhile_append_of_pos g]; simp
theorem cut_there {c : Nat} : ∀ {t : T}, c ∈ t → ∃ a b, t = a ++ c :: b ∧ c ∉ a
  | x :: t, h => by
    by_cases e : x = c
    · exact ⟨[], t, by simp [e], by simp⟩
    · obtain ⟨a, b, p, q⟩ := cut_there (t := t) (by simpa [Ne.symm e] using h); exact ⟨x :: a, b, by simp [p], by simp [q, Ne.symm e]⟩
theorem cutQ_iff {β : Type} {v w s} {y : R β} {K} {k : V × V → S → R β} (h : ∀ a b s, K a b s ↔ y = k (a, b) s) : CutQ v w s y K ↔ y = Then (cutQ v w s) k := by
  unfold CutQ cutQ; refine textOr_then (fun t => ?_) (by rw [bind_run, then_then]; exact meth_iff fun _ _ => unpackTwo_iff h)
  rw [ite_run, then_ite]; by_cases m : 63 ∈ t
  · rw [if_pos m, pure_run, then_ok, ← h]; obtain ⟨a, b, p, q⟩ := cut_there m
    subst p; rw [(cut_unique q).1, (cut_unique q).2]
    refine ⟨fun g => g.1 a b rfl q, fun g => ⟨fun a' b' e q' => ?_, fun n => absurd m n⟩⟩
    have x := cut_unique (b := b') q'; rw [← e, (cut_unique q).1, (cut_unique q).2] at x; rw [← x.1, ← x.2]; exact g
  · rw [if_neg m]; exact ⟨fun g => g.2 m, fun g => ⟨fun a b e => absurd (e ▸ by simp) m, fun _ => g⟩⟩
/-- One header: k is the name, v the value. -/
def headerOne (e x : V) : M Unit := do
  let (k, v) ← unpackTwo x; let k ← upperM (← swapV k 45 [95]); let v ← stripM v
  if (← inM k e) = true then return () else do
    if (← inM (← plusM "+" (st "HTTP_") k) e) = true then do
      let h ← plusM "+" (st "HTTP_") k; let u ← itemGet e h; let u ← plusM "+=" u (← plusM "+" (st ",") v); let _ ← itemSet e h u; return ()
    else do let _ ← itemSet e (← plusM "+" (st "HTTP_") k) v; return ()
def HeaderOne {β : Type} (e : V) (w : World) (y : R β) (x : V) (s : S) (K : S → Prop) : Prop := UnpackTwo x w s y fun k v s => Swap k 45 [95] w s y fun k s => Upper k w s y fun k s => Strip v w s y fun v s => InAt k e w s y fun b s => (b = true → K s) ∧
  (¬b = true → PlusAt "+" (.str (cs "HTTP_")) k w s y fun h s => InAt h e w s y fun b s =>
    (b = true → PlusAt "+" (.str (cs "HTTP_")) k w s y fun h s => ItemGet e h w s y fun u s => PlusAt "+" (.str (cs ",")) v w s y fun c s => PlusAt "+=" u c w s y fun u s => ItemSet e h u w s y K) ∧
    (¬b = true → PlusAt "+" (.str (cs "HTTP_")) k w s y fun h s => ItemSet e h v w s y K))
theorem headerOne_iff {β : Type} {e w} {y : R β} (x : V) (s : S) (K : S → Prop) (k : Unit → S → R β) (h : ∀ s, K s ↔ y = k () s) : HeaderOne e w y x s K ↔ y = Then (headerOne e x w s) k := by
  unfold HeaderOne headerOne; simp only [bind_run, ite_run, pure_run, then_then, then_ite, then_ok]
  exact unpackTwo_iff fun _ _ _ => swap_iff fun _ _ => upper_iff fun _ _ => strip_iff fun _ _ => in_iff fun _ _ => if_iff (h _) (plusAt_iff fun _ _ => in_iff fun _ _ =>
    if_iff (plusAt_iff fun _ _ => itemGet_iff fun _ _ => plusAt_iff fun _ _ => plusAt_iff fun _ _ => itemSet_iff fun _ _ => h _) (plusAt_iff fun _ _ => itemSet_iff fun _ _ => h _))
def envLast (o e : V) : M V := do let l ← iterM (← meth (← readP o "headers") "items"); let _ ← Ut.eachM (headerOne e) l; return e
def envLength (o e : V) : M V := do let n ← meth (← readP o "headers") "get" [st "content-length"]; if (← truthM n) = true then do let _ ← setAt e "CONTENT_LENGTH" n; envLast o e else envLast o e
/-- From `env['PATH_INFO']` on -/
def envFrom (o e p q : V) : M V := do
  let _ ← setAt e "PATH_INFO" (← call "urllib.parse.unquote" [p, st "iso-8859-1"]); let _ ← setAt e "QUERY_STRING" q; let _ ← setAt e "REMOTE_ADDR" (← itemAt (← readP o "client_address") 0)
  if (← meth (← readP o "headers") "get" [st "content-type"]) = .none then do let _ ← setAt e "CONTENT_TYPE" (← meth (← readP o "headers") "get_content_type"); envLength o e
  else do let _ ← setAt e "CONTENT_TYPE" (← itemGet (← readP o "headers") (st "content-type")); envLength o e
def getEnviron (o : V) : M V := do
  let e ← meth (← readP (← readP o "server") "base_environ") "copy"; let _ ← setAt e "SERVER_PROTOCOL" (← readP o "request_version"); let _ ← setAt e "SERVER_SOFTWARE" (← readP o "server_version"); let _ ← setAt e "REQUEST_METHOD" (← readP o "command")
  if (← inM (st "?") (← readP o "path")) = true then do let (p, q) ← cutQ (← readP o "path"); envFrom o e p q else envFrom o e (← readP o "path") (st "")
def EnvLast (o e : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "headers" w s y fun h s => Meth h "items" [] w s y fun l s => Iter l w s y fun l s => Ut.Each (HeaderOne e w y) l s fun s => y = (.ok e, s)
def EnvLength (o e : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "headers" w s y fun h s => Meth h "get" [.str (cs "content-length")] w s y fun n s => Truth n w s y fun b s => (b = true → SetAt e "CONTENT_LENGTH" n w s y fun s => EnvLast o e w s y) ∧ (¬b = true → EnvLast o e w s y)
def EnvFrom (o e p q : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "urllib.parse.unquote" [p, .str (cs "iso-8859-1")] s) y fun p s => SetAt e "PATH_INFO" p w s y fun s => SetAt e "QUERY_STRING" q w s y fun s =>
  ReadP o "client_address" w s y fun a s => ItemAt a 0 w s y fun a s => SetAt e "REMOTE_ADDR" a w s y fun s => ReadP o "headers" w s y fun h s => Meth h "get" [.str (cs "content-type")] w s y fun c s =>
  (c = .none → ReadP o "headers" w s y fun h s => Meth h "get_content_type" [] w s y fun c s => SetAt e "CONTENT_TYPE" c w s y fun s => EnvLength o e w s y) ∧
  (¬c = .none → ReadP o "headers" w s y fun h s => ItemGet h (.str (cs "content-type")) w s y fun c s => SetAt e "CONTENT_TYPE" c w s y fun s => EnvLength o e w s y)
def GetEnvironAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "server" w s y fun v s => ReadP v "base_environ" w s y fun b s => Meth b "copy" [] w s y fun e s => ReadP o "request_version" w s y fun v s => SetAt e "SERVER_PROTOCOL" v w s y fun s =>
  ReadP o "server_version" w s y fun v s => SetAt e "SERVER_SOFTWARE" v w s y fun s => ReadP o "command" w s y fun v s => SetAt e "REQUEST_METHOD" v w s y fun s => ReadP o "path" w s y fun p s => InAt (.str (cs "?")) p w s y fun b s =>
  (b = true → ReadP o "path" w s y fun p s => CutQ p w s y fun p q s => EnvFrom o e p q w s y) ∧ (¬b = true → ReadP o "path" w s y fun p s => EnvFrom o e p (.str []) w s y)
theorem envLast_iff {o e w s y} : EnvLast o e w s y ↔ y = envLast o e w s := by
  unfold EnvLast envLast; simp only [bind_run]; exact readP_iff fun _ _ => meth_iff fun _ _ => iter_iff fun _ _ => Ut.each_iff (fun x s K k h => headerOne_iff x s K k h) fun _ => Iff.rfl
theorem envLength_iff {o e w s y} : EnvLength o e w s y ↔ y = envLength o e w s := by
  unfold EnvLength envLength; simp only [bind_run, ite_run]; exact readP_iff fun _ _ => meth_iff fun _ _ => truth_iff fun _ _ => if_iff (setAt_iff fun _ _ => envLast_iff) envLast_iff
theorem envFrom_iff {o e p q w s y} : EnvFrom o e p q w s y ↔ y = envFrom o e p q w s := by
  unfold EnvFrom envFrom; simp only [bind_run, ite_run]
  exact on_iff fun _ _ => setAt_iff fun _ _ => setAt_iff fun _ _ => readP_iff fun _ _ => itemAt_iff fun _ _ => setAt_iff fun _ _ => readP_iff fun _ _ => meth_iff fun _ _ =>
    if_iff (readP_iff fun _ _ => meth_iff fun _ _ => setAt_iff fun _ _ => envLength_iff) (readP_iff fun _ _ => itemGet_iff fun _ _ => setAt_iff fun _ _ => envLength_iff)
theorem getEnviron_iff {o w s y} : GetEnvironAt o w s y ↔ y = getEnviron o w s := by
  unfold GetEnvironAt getEnviron; simp only [bind_run, ite_run]
  exact readP_iff fun _ _ => readP_iff fun _ _ => meth_iff fun _ _ => readP_iff fun _ _ => setAt_iff fun _ _ => readP_iff fun _ _ => setAt_iff fun _ _ => readP_iff fun _ _ => setAt_iff fun _ _ => readP_iff fun _ _ => in_iff fun _ _ =>
    if_iff (readP_iff fun _ _ => cutQ_iff fun _ _ _ => envFrom_iff) (readP_iff fun _ _ => envFrom_iff)
/-- The argument is self, which is not looked at. -/
def sysStderr (_ : V) : M V := readP (cls "sys") "stderr"
def SysStderrAt (_ : V) (w : World) (s : S) (y : R V) : Prop := ReadP (.meth (cs "sys")) "stderr" w s y fun v s => y = (.ok v, s)
theorem sysStderr_iff {o w s y} : SysStderrAt o w s y ↔ y = sysStderr o w s := readP_end
def handleOne (o : V) : M V := do
  let _ ← setV o "raw_requestline" (← meth (← readP o "rfile") "readline" [.int 65537])
  if 65536 < (← lenB (← readP o "raw_requestline")) then do
    let _ ← setV o "requestline" (st ""); let _ ← setV o "request_version" (st ""); let _ ← setV o "command" (st ""); let _ ← meth o "send_error" [.int 414]; return .none
  else if (← truthM (← meth o "parse_request")) = true then do
    let i ← readP o "rfile"; let u ← readP o "wfile"; let e ← meth o "get_stderr"; let v ← meth o "get_environ"
    let h ← call "ServerHandler" [i, u, e, v] [(cs "multithread", .bool false)]; let _ ← setV h "request_handler" o
    let r ← readP h "run"; let _ ← callV r [← meth (← readP o "server") "get_app"]; return .none
  else return .none
def HandleOneAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "rfile" w s y fun f s => Meth f "readline" [.int 65537] w s y fun l s => Put o "raw_requestline" l w s y fun s => ReadP o "raw_requestline" w s y fun l s => LenB l w s y fun n s =>
  (65536 < n → Put o "requestline" (.str []) w s y fun s => Put o "request_version" (.str []) w s y fun s => Put o "command" (.str []) w s y fun s => Meth o "send_error" [.int 414] w s y fun _ s => y = (.ok .none, s)) ∧
  (¬65536 < n → Meth o "parse_request" [] w s y fun b s => Truth b w s y fun b s => (b = true → ReadP o "rfile" w s y fun i s => ReadP o "wfile" w s y fun u s => Meth o "get_stderr" [] w s y fun e s => Meth o "get_environ" [] w s y fun v s =>
    On (w.ask "ServerHandler" [i, u, e, v] s [(cs "multithread", .bool false)]) y fun h s => Put h "request_handler" o w s y fun s => ReadP h "run" w s y fun r s => ReadP o "server" w s y fun q s => Meth q "get_app" [] w s y fun a s => Called r [a] [] w s y fun _ s => y = (.ok .none, s)) ∧
    (¬b = true → y = (.ok .none, s)))
theorem handleOne_iff {o w s y} : HandleOneAt o w s y ↔ y = handleOne o w s := by
  unfold HandleOneAt handleOne; simp only [bind_run, ite_run]
  exact readP_iff fun _ _ => meth_iff fun _ _ => put_iff fun _ _ => readP_iff fun _ _ => lenB_iff fun _ _ => if_iff (put_iff fun _ _ => put_iff fun _ _ => put_iff fun _ _ => meth_iff fun _ _ => Iff.rfl)
    (meth_iff fun _ _ => truth_iff fun _ _ => if_iff (readP_iff fun _ _ => readP_iff fun _ _ => meth_iff fun _ _ => meth_iff fun _ _ => on_iff fun _ _ => put_iff fun _ _ => readP_iff fun _ _ => readP_iff fun _ _ => meth_iff fun _ _ => called_iff fun _ _ => Iff.rfl) Iff.rfl)

/-! ### demo_app, make_server and __getattr__ of the module (:133-160) -/
def lineOf (u x : V) : M Unit := do let (k, v) ← unpackTwo x; let r ← reprB v; let _ ← call "print" [k, st "=", .str r] [(cs "file", u)]; return ()
def LineOf {β : Type} (u : V) (w : World) (y : R β) (x : V) (s : S) (K : S → Prop) : Prop := UnpackTwo x w s y fun k v s => ReprB v w s y fun r s => On (w.ask "print" [k, .str (cs "="), .str r] s [(cs "file", u)]) y fun _ s => K s
theorem lineOf_iff {β : Type} {u w} {y : R β} (x : V) (s : S) (K : S → Prop) (k : Unit → S → R β) (h : ∀ s, K s ↔ y = k () s) : LineOf u w y x s K ↔ y = Then (lineOf u x w s) k := by
  unfold LineOf lineOf; simp only [bind_run, pure_run, then_then, then_ok]; exact unpackTwo_iff fun _ _ _ => reprB_iff fun _ _ => on_iff fun _ _ => h _
def demoApp (a : V × V) : M V := do
  let _ ← call "import" [st "io"]; let u ← call "StringIO"; let _ ← call "print" [st "Hello world!"] [(cs "file", u)]; let _ ← call "print" [] [(cs "file", u)]
  let l ← iterM (← call "sorted" [← meth a.1 "items"]); let _ ← Ut.eachM (lineOf u) l
  let h ← newM 0 (V.list [V.list [st "Content-Type", st "text/plain; charset=utf-8"]]); let _ ← callV a.2 [st "200 OK", h]
  let t ← meth u "getvalue"; let b ← textOr t (fun t => do return bytesV (← encodeM (st "utf-8") t)) (meth t "encode" [st "utf-8"]); newM 0 (V.list [b])
def DemoAppAt (a : V × V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "import" [.str (cs "io")] s) y fun _ s => On (w.ask "StringIO" [] s) y fun u s => On (w.ask "print" [.str (cs "Hello world!")] s [(cs "file", u)]) y fun _ s => On (w.ask "print" [] s [(cs "file", u)]) y fun _ s =>
  Meth a.1 "items" [] w s y fun l s => On (w.ask "sorted" [l] s) y fun l s => Iter l w s y fun l s => Ut.Each (LineOf u w y) l s fun s =>
  Called a.2 [.str (cs "200 OK"), newV s 0 (V.list [V.list [.str (cs "Content-Type"), .str (cs "text/plain; charset=utf-8")]])] [] w s y fun _ s => Meth u "getvalue" [] w s y fun t s => TextOr t (fun t => Encode (.str (cs "utf-8")) t s y fun b => y = (.ok (newV s 0 (V.list [bytesV b])), s)) (Meth t "encode" [.str (cs "utf-8")] w s y fun b s => y = (.ok (newV s 0 (V.list [b])), s))
theorem demoApp_iff {a w s y} : DemoAppAt a w s y ↔ y = demoApp a w s := by
  unfold DemoAppAt demoApp; simp only [bind_run, newM_run, then_ok]
  exact on_iff fun _ _ => on_iff fun _ _ => on_iff fun _ _ => on_iff fun _ _ => meth_iff fun _ _ => on_iff fun _ _ => iter_iff fun _ _ => Ut.each_iff (fun x s K k h => lineOf_iff x s K k h) fun _ => called_iff fun _ _ => meth_iff fun _ _ => textOr_then (fun _ => by rw [bind_run, then_then]; exact encode_iff fun _ => Iff.rfl) (meth_iff fun _ _ => Iff.rfl)
structure MakeArgs where
  host : V
  port : V
  app : V
  server : Option V := none
  handler : Option V := none
def makeServer (a : MakeArgs) : M V := do let v ← callV (dflt a.server (cls "WSGIServer")) [V.list [a.host, a.port], dflt a.handler (cls "WSGIRequestHandler")]; let _ ← meth v "set_app" [a.app]; return v
def MakeServerAt (a : MakeArgs) (w : World) (s : S) (y : R V) : Prop := ∀ c, Arg a.server (.meth (cs "WSGIServer")) c → ∀ h, Arg a.handler (.meth (cs "WSGIRequestHandler")) h → Called c [V.list [a.host, a.port], h] [] w s y fun v s => Meth v "set_app" [a.app] w s y fun _ s => y = (.ok v, s)
theorem makeServer_iff {a w s y} : MakeServerAt a w s y ↔ y = makeServer a w s := by unfold MakeServerAt makeServer; rw [one_iff fun _ => arg_iff, one_iff fun _ => arg_iff]; simp only [bind_run]; exact called_iff fun _ _ => meth_iff fun _ _ => Iff.rfl
def moduleGet (n : V) : M V := do
  if (← eqT n "__version__") = true then do
    let _ ← call "import" [st "warnings"]; let _ ← call "_deprecated" [st "__version__"] [(cs "remove", V.list [.int 3, .int 20])]; return st "0.2"
  else do let r ← reprB n; raise (builtinX "AttributeError" [] (cs "module 'wsgiref.simple_server' has no attribute " ++ r))
def ModuleGetAt (n : V) (w : World) (s : S) (y : R V) : Prop := EqT n "__version__" w s y fun b s =>
  (b = true → On (w.ask "import" [.str (cs "warnings")] s) y fun _ s => On (w.ask "_deprecated" [.str (cs "__version__")] s [(cs "remove", V.list [.int 3, .int 20])]) y fun _ s => y = (.ok (.str (cs "0.2")), s)) ∧
  (¬b = true → ReprB n w s y fun r s => y = (.error (builtinX "AttributeError" [] (cs "module 'wsgiref.simple_server' has no attribute " ++ r)), s))
theorem moduleGet_iff {n w s y} : ModuleGetAt n w s y ↔ y = moduleGet n w s := by
  unfold ModuleGetAt moduleGet; simp only [bind_run, ite_run]; exact eqT_iff fun _ _ => if_iff (on_iff fun _ _ => on_iff fun _ _ => Iff.rfl) (reprB_iff fun _ _ => Iff.rfl)
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh
