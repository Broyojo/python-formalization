import PyLean.TextLibs.Hs.Files
import PyLean.TextLibs.Ut.Main

/-! Lib/http/server.py: HTTPServer, HTTPSServer (:115-166), nobody_uid, executable, _get_best_family, _make_server, test, _main and __getattr__ (:1004-1173), with their laws. socketserver, socket, ssl, pwd, os, argparse and open are calls of the outside. -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Hs

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-! ### HTTPServer, HTTPSServer (:115-166) -/
/-- `v[:2]` of a tuple, which is a tuple, and of a list, which is a new list -/
def firstTwo (v : V) : Option V := (inner v).members.map fun l => if isTuple v = true then V.list (l.take 2) else listV (l.take 2)
/-- `v[:2]` -/
def front (v : V) : M V := match firstTwo v with | some r => return r | none => textOr v (fun t => return .str (t.take 2)) (if plain v = true then raise (noKeyX v) else call "[]" [v, cls "slice(None, 2, None)"])
def Front {β : Type} (v : V) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop := (∀ l, (inner v).members = some l → (isTuple v = true → K (V.list (l.take 2)) s) ∧ (¬isTuple v = true → K (listV (l.take 2)) s)) ∧ ((inner v).members = none → TextOr v (fun t => K (.str (t.take 2)) s)
  ((plain v = true → y = (.error (typeX (cs "'" ++ (typeName v ++ cs "' object is not subscriptable"))), s)) ∧ (¬plain v = true → On (w.ask "[]" [v, .meth (cs "slice(None, 2, None)")] s) y K)))
theorem front_iff {β : Type} {v w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : Front v w s y K ↔ y = Then (front v w s) k := by
  unfold Front front firstTwo
  cases e : (inner v).members with
  | some l =>
    refine Iff.trans ⟨fun g => g.1 l rfl, fun g => ⟨fun _ q => (by cases q; exact g), fun q => by cases q⟩⟩ ?_
    refine (if_iff (h _ _) (h _ _)).trans ?_
    show _ ↔ y = k (if isTuple v = true then _ else _) s; split <;> exact Iff.rfl
  | none =>
  refine Iff.trans ⟨fun g => g.2 rfl, fun g => ⟨fun _ q => (by cases q), fun _ => g⟩⟩ ?_
  clear e; dsimp only [Option.map]
  cases v with
  | str t => exact Iff.trans ⟨fun l => l.1 t rfl, fun l => ⟨fun _ q => (by cases q; exact l), fun n => absurd rfl (n t)⟩⟩ (h _ _)
  | _ => exact Iff.trans ⟨fun l => l.2 fun _ q => (by cases q), fun l => ⟨fun _ q => (by cases q), fun _ => l⟩⟩ (by unfold textOr; dsimp only; rw [ite_run, then_ite]; exact if_iff Iff.rfl (on_iff h))
def serverBind (o : V) : M V := do
  let _ ← call "socketserver.TCPServer.server_bind" [o]
  let (host, port) ← unpackTwo (← front (← readP o "server_address"))
  let _ ← setV o "server_name" (← call "socket.getfqdn" [host]); let _ ← setV o "server_port" port
  return .none
def ServerBindAt (o : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "socketserver.TCPServer.server_bind" [o] s) y fun _ s => ReadP o "server_address" w s y fun a s => Front a w s y fun a s => UnpackTwo a w s y fun host port s =>
  On (w.ask "socket.getfqdn" [host] s) y fun n s => Put o "server_name" n w s y fun s => Put o "server_port" port w s y fun s => y = (.ok .none, s)
theorem serverBind_iff {o w s y} : ServerBindAt o w s y ↔ y = serverBind o w s := by
  unfold ServerBindAt serverBind; sl0
  exact on_iff fun _ _ => readP_iff fun _ _ => front_iff fun _ _ => unpackTwo_iff fun _ _ _ => on_iff fun _ _ => put_iff fun _ _ => put_iff fun _ _ => Iff.rfl
structure HttpsArgs where
  addr : V
  handler : V
  bind : Option V := none
  certfile : V
  keyfile : Option V := none
  password : Option V := none
  alpn : Option V := none
def noSslX : X := builtinX "RuntimeError" [] (cs "SSL module is missing; HTTPS support is unavailable")
def httpsInit (a : V × HttpsArgs) : M V := do
  let (o, b) := a
  match ← tryE (call "import" [st "ssl"]) ["ImportError"] with
  | .inl _ => raise noSslX
  | .inr m => do
    let _ ← setV o "ssl" m; let _ ← setV o "certfile" b.certfile; let _ ← setV o "keyfile" (dflt b.keyfile .none); let _ ← setV o "password" (dflt b.password .none)
    let l ← (if dflt b.alpn .none = .none then newM 0 (V.list [st "http/1.1"]) else return dflt b.alpn .none : M V)
    let _ ← setV o "alpn_protocols" l
    let _ ← call "super().__init__" [o, b.addr, b.handler, dflt b.bind (.bool true)]
    return .none
def HttpsInitAt (a : V × HttpsArgs) (w : World) (s : S) (y : R V) : Prop := ∀ bind, Arg a.2.bind (.bool true) bind → ∀ key, Arg a.2.keyfile .none key → ∀ pass, Arg a.2.password .none pass → ∀ alpn, Arg a.2.alpn .none alpn →
  Or (w.ask "import" [.str (cs "ssl")] s) ["ImportError"] y (fun _ s => y = (.error (builtinX "RuntimeError" [] (cs "SSL module is missing; HTTPS support is unavailable")), s)) fun m s =>
  Put a.1 "ssl" m w s y fun s => Put a.1 "certfile" a.2.certfile w s y fun s => Put a.1 "keyfile" key w s y fun s => Put a.1 "password" pass w s y fun s =>
  let Go : V → S → Prop := fun l s => Put a.1 "alpn_protocols" l w s y fun s => On (w.ask "super().__init__" [a.1, a.2.addr, a.2.handler, bind] s) y fun _ s => y = (.ok .none, s)
  (alpn = .none → Go (newV s 0 (V.list [.str (cs "http/1.1")])) s) ∧ (¬alpn = .none → Go alpn s)
theorem httpsInit_iff {a w s y} : HttpsInitAt a w s y ↔ y = httpsInit a w s := by
  unfold HttpsInitAt httpsInit; rw [one_iff fun _ => arg_iff, one_iff fun _ => arg_iff, one_iff fun _ => arg_iff, one_iff fun _ => arg_iff]
  simp only [bind_run, tryE_run]
  refine or_iff (fun _ _ => Iff.rfl) fun _ _ => ?_
  sl
def serverActivate (o : V) : M V := do
  let _ ← call "super().server_activate" [o]
  let c ← meth o "_create_context"
  let f ← readP c "wrap_socket"; let r ← callV f [← readP o "socket"] [(cs "server_side", .bool true)]
  let _ ← setV o "socket" r
  return .none
def ServerActivateAt (o : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "super().server_activate" [o] s) y fun _ s => Meth o "_create_context" [] w s y fun c s => ReadP c "wrap_socket" w s y fun f s => ReadP o "socket" w s y fun x s =>
  Called f [x] [(cs "server_side", .bool true)] w s y fun r s => Put o "socket" r w s y fun s => y = (.ok .none, s)
theorem serverActivate_iff {o w s y} : ServerActivateAt o w s y ↔ y = serverActivate o w s := by unfold ServerActivateAt serverActivate; sl
def createContext (o : V) : M V := do
  let f ← readP (← readP o "ssl") "create_default_context"; let a ← readP (← readP (← readP o "ssl") "Purpose") "CLIENT_AUTH"
  let c ← callV f [a]
  let g ← readP c "load_cert_chain"; let x ← readP o "certfile"; let k ← readP o "keyfile"; let p ← readP o "password"; let _ ← callV g [x, k, p]
  let h ← readP c "set_alpn_protocols"; let _ ← callV h [← readP o "alpn_protocols"]
  return c
def CreateContextAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "ssl" w s y fun m s => ReadP m "create_default_context" w s y fun f s => ReadP o "ssl" w s y fun m s => ReadP m "Purpose" w s y fun p s => ReadP p "CLIENT_AUTH" w s y fun a s =>
  Called f [a] [] w s y fun c s => ReadP c "load_cert_chain" w s y fun g s => ReadP o "certfile" w s y fun x s => ReadP o "keyfile" w s y fun k s => ReadP o "password" w s y fun p s => Called g [x, k, p] [] w s y fun _ s =>
  ReadP c "set_alpn_protocols" w s y fun h s => ReadP o "alpn_protocols" w s y fun l s => Called h [l] [] w s y fun _ s => y = (.ok c, s)
theorem createContext_iff {o w s y} : CreateContextAt o w s y ↔ y = createContext o w s := by unfold CreateContextAt createContext; sl

/-! ### nobody_uid, executable, _get_best_family (:1004-1034) -/
def noNobody : X := builtinX "NameError" [] (cs "name 'nobody' is not defined")
/-- `x[2] for x in l`, in a generator expression: a StopIteration of x[2] is a RuntimeError there. -/
def thirds : List V → M (List Int) | [] => return [] | x :: l => do let v ← noStopM (itemGet x (.int 2)); let n ← anInt v; let r ← thirds l; return n :: r
def Thirds {β : Type} (w : World) (y : R β) : List V → S → (List Int → S → Prop) → Prop
  | [], s, K => K [] s
  | x :: l, s, K => ∀ r : R V, ItemGet x (.int 2) w s r (fun v s => r = (.ok v, s)) → ∀ z, NoStop r z → On z y fun v s => AnInt v s y fun n => Thirds w y l s fun r s => K (n :: r) s
theorem thirds_iff {β : Type} {w} {y : R β} : ∀ {l s K} {k : List Int → S → R β}, (∀ v s, K v s ↔ y = k v s) → (Thirds w y l s K ↔ y = Then (thirds l w s) k)
  | [], _, _, _, h => h _ _
  | x :: l, s, _, _, h => by
    unfold Thirds thirds; simp only [bind_run, then_then]
    rw [one_iff (c := itemGet x (.int 2) w s) fun r => itemGet_last, one_iff fun _ => noStop_iff]
    exact on_iff fun _ _ => anInt_iff fun _ => thirds_iff fun _ _ => h _ _
/-- The greatest of the numbers -/
def top : Int → List Int → Int | m, [] => m | m, x :: l => top (if m < x then x else m) l
def Top (l : List Int) (m : Int) : Prop := m ∈ l ∧ ∀ x ∈ l, x ≤ m
theorem top_has : ∀ {l : List Int} {m}, Top (m :: l) (top m l)
  | [], m => ⟨by simp [top], fun x h => by simp at h; subst h; exact Int.le_refl _⟩
  | x :: l, m => by
    obtain ⟨a, b⟩ := top_has (l := l) (m := if m < x then x else m)
    unfold top; refine ⟨?_, fun z hz => ?_⟩
    · rcases List.mem_cons.1 a with e | a
      · rw [e]; split <;> simp
      · simp [a]
    · have h0 := b _ (List.mem_cons_self)
      rcases List.mem_cons.1 hz with rfl | hz
      · split at h0 <;> split <;> omega
      · rcases List.mem_cons.1 hz with rfl | hz
        · split at h0 <;> split <;> omega
        · exact b z (by simp [hz])
theorem top_iff {l m n} : Top (m :: l) n ↔ n = top m l := ⟨fun h => Int.le_antisymm (top_has.2 _ h.1) (h.2 _ top_has.1), fun h => h ▸ top_has⟩
def emptyMaxX : X := builtinX "ValueError" [] (cs "max() iterable argument is empty")
def maxOf : List Int → M Int | [] => raise emptyMaxX | m :: l => return top m l
def MaxOf {β : Type} (l : List Int) (s : S) (y : R β) (K : Int → Prop) : Prop := (l = [] → y = (.error emptyMaxX, s)) ∧ (l ≠ [] → ∀ m, Top l m → K m)
theorem maxOf_iff {β : Type} {l w s} {y : R β} {K} {k : Int → S → R β} (h : ∀ m, K m ↔ y = k m s) : MaxOf l s y K ↔ y = Then (maxOf l w s) k := by
  unfold MaxOf; cases l with
  | nil => exact ⟨fun l => l.1 rfl, fun l => ⟨fun _ => l, fun n => absurd rfl n⟩⟩
  | cons m l => rw [one_iff fun _ => top_iff]; exact Iff.trans ⟨fun l => l.2 (by simp), fun l => ⟨fun q => (by cases q), fun _ => l⟩⟩ (h _)
def lookUp (m : V) : M V := do
  let v ← (do match ← tryE (do itemGet (← meth m "getpwnam" [st "nobody"]) (.int 2)) ["KeyError"] with
    | .inr v => return v
    | .inl _ => do return .int (1 + (← maxOf (← thirds (← iterM (← meth m "getpwall"))))) : M V)
  set "server.nobody" v; return v
def nobodyUid (_ : Unit) : M V := do
  if (← truthM (← heldM "server.nobody" noNobody)) = true then heldM "server.nobody" noNobody
  else do
    match ← tryE (call "import" [st "pwd"]) ["ImportError"] with
    | .inl _ => return .int (-1)
    | .inr m => lookUp m
def LookUp (m : V) (w : World) (s : S) (y : R V) : Prop :=
  let Go : V → S → Prop := fun v s => y = (.ok v, s.put [(cs "server.nobody", v)])
  Attempt (fun r : R V => Meth m "getpwnam" [.str (cs "nobody")] w s r fun p s => ItemGet p (.int 2) w s r fun v s => r = (.ok v, s)) ["KeyError"] y
    (fun _ s => Meth m "getpwall" [] w s y fun l s => Iter l w s y fun l s => Thirds w y l s fun l s => MaxOf l s y fun n => Go (.int (1 + n)) s) Go
def NobodyUidAt (_ : Unit) (w : World) (s : S) (y : R V) : Prop := Held s "server.nobody" noNobody y fun v => Truth v w s y fun b s => (b = true → Held s "server.nobody" noNobody y fun v => y = (.ok v, s)) ∧
  (¬b = true → Or (w.ask "import" [.str (cs "pwd")] s) ["ImportError"] y (fun _ s => y = (.ok (.int (-1)), s)) fun m s => LookUp m w s y)
theorem lookUp_iff {m w s y} : LookUp m w s y ↔ y = lookUp m w s := by
  unfold LookUp lookUp; simp only [bind_run, then_then, tryE_run, then_else]
  refine attempt_iff (fun r => ?_) (fun _ _ => ?_) fun _ _ => Iff.rfl
  · exact meth_iff fun _ _ => itemGet_last
  · try simp only [bind_run, then_then]
    exact meth_iff fun _ _ => iter_iff fun _ _ => thirds_iff fun _ _ => maxOf_iff fun _ => Iff.rfl
theorem nobodyUid_iff {a w s y} : NobodyUidAt a w s y ↔ y = nobodyUid a w s := by
  unfold NobodyUidAt nobodyUid; simp only [bind_run, ite_run, tryE_run]
  refine held_iff fun _ => truth_iff fun _ _ => if_iff ?_ (or_iff (fun _ _ => Iff.rfl) fun _ _ => lookUp_iff)
  exact (held_iff (k := fun v s => (.ok v, s)) fun _ => Iff.rfl).trans (by rw [then_pure])
def executable (path : V) : M V := call "os.access" [path, cls "os.X_OK"]
def ExecutableAt (path : V) (w : World) (s : S) (y : R V) : Prop := y = w.ask "os.access" [path, .meth (cs "os.X_OK")] s
theorem executable_iff {p w s y} : ExecutableAt p w s y ↔ y = executable p w s := Iff.rfl
/-- `a, b, c, d, e = v`: the first and the last -/
def few5 (n : Nat) : X := valueX (cs "not enough values to unpack (expected 5, got " ++ (Bd.num n ++ cs ")"))
def many5 (v : V) (n : Nat) : X := valueX (cs "too many values to unpack (expected 5" ++ ((match v with | .dict (.cons (.meth _) _) => [] | .cons _ _ | .dict _ => cs ", got " ++ Bd.num n | _ => []) ++ cs ")"))
def unpackFive (v : V) : M (V × V) := do
  if plain v = true ∧ itemsU v = none then raise (unpackX v) else do
    let l ← iterM v
    match l with | [a, _, _, _, e] => return (a, e) | l => raise (if l.length < 5 then few5 l.length else many5 v l.length)
def UnpackFive {β : Type} (v : V) (w : World) (s : S) (y : R β) (K : V → V → S → Prop) : Prop := (plain v = true ∧ itemsU v = none → y = (.error (unpackX v), s)) ∧ (¬(plain v = true ∧ itemsU v = none) → Iter v w s y fun l s =>
  (∀ a b c d e, l = [a, b, c, d, e] → K a e s) ∧ (l.length < 5 → y = (.error (few5 l.length), s)) ∧ (5 < l.length → y = (.error (many5 v l.length), s)))
theorem unpackFive_iff {β : Type} {v w s} {y : R β} {K} {k : V × V → S → R β} (h : ∀ a b s, K a b s ↔ y = k (a, b) s) : UnpackFive v w s y K ↔ y = Then (unpackFive v w s) k := by
  unfold UnpackFive unpackFive; rw [ite_run, then_ite]; refine if_iff Iff.rfl ?_
  rw [bind_run, then_then]; refine iter_iff fun l s => ?_
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, l⟩⟩⟩⟩⟩⟩
  case cons.cons.cons.cons.cons.nil => exact ⟨fun l => (h _ _ _).1 (l.1 a b c d e rfl), fun l => ⟨fun _ _ _ _ _ q => (by cases q; exact (h _ _ _).2 l), fun q => (by simp at q), fun q => by simp at q⟩⟩
  case cons.cons.cons.cons.cons.cons =>
    refine Iff.trans ⟨fun l => l.2.2 (by simp), fun l => ⟨fun _ _ _ _ _ q => (by cases q), fun q => (by simp at q; omega), fun _ => l⟩⟩ ?_
    show _ ↔ y = (.error (if (a :: b :: c :: d :: e :: f :: l).length < 5 then _ else _), s); rw [if_neg (by simp)]
  all_goals exact ⟨fun l => l.2.1 (by simp), fun l => ⟨fun _ _ _ _ _ q => (by cases q), fun _ => l, fun q => by simp at q⟩⟩
def stopIt : X := builtinX "StopIteration" []
def bestFamily (address : List V) : M V := do
  let l ← iterM (← call "socket.getaddrinfo" address [(cs "type", cls "socket.SOCK_STREAM"), (cs "flags", cls "socket.AI_PASSIVE")])
  match l with
  | [] => raise stopIt
  | x :: _ => do let (f, a) ← unpackFive x; return V.list [f, a]
def BestFamilyAt (address : List V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "socket.getaddrinfo" address s [(cs "type", .meth (cs "socket.SOCK_STREAM")), (cs "flags", .meth (cs "socket.AI_PASSIVE"))]) y fun l s => Iter l w s y fun l s =>
  (l = [] → y = (.error (builtinX "StopIteration" []), s)) ∧ ∀ x r, l = x :: r → UnpackFive x w s y fun f a s => y = (.ok (V.list [f, a]), s)
theorem bestFamily_iff {a w s y} : BestFamilyAt a w s y ↔ y = bestFamily a w s := by
  unfold BestFamilyAt bestFamily; simp only [bind_run]
  refine on_iff fun _ _ => iter_iff fun l _ => ?_
  cases l with
  | nil => exact ⟨fun l => l.1 rfl, fun l => ⟨fun _ => l, fun _ _ q => by cases q⟩⟩
  | cons x l => exact Iff.trans ⟨fun k => k.2 x l rfl, fun k => ⟨fun q => (by cases q), fun _ _ q => by cases q; exact k⟩⟩ (unpackFive_iff fun _ _ _ => Iff.rfl)

/-! ### _make_server and test (:1037-1081) -/
structure MakeArgs where
  handler : Option V := none
  server : Option V := none
  protocol : Option V := none
  port : Option V := none
  bind : Option V := none
  cert : Option V := none
  key : Option V := none
  password : Option V := none
  content : Option V := none
def makeServer (a : MakeArgs) : M V := do
  let S := dflt a.server (cls "ThreadingHTTPServer"); let H := dflt a.handler (cls "BaseHTTPRequestHandler")
  let (f, addr) ← unpackTwo (← call "_get_best_family" [dflt a.bind .none, dflt a.port (.int 8000)])
  let _ ← setV S "address_family" f
  let _ ← setV H "protocol_version" (dflt a.protocol (st "HTTP/1.0")); let _ ← setV H "default_content_type" (dflt a.content (st "application/octet-stream"))
  if (← truthM (dflt a.cert .none)) = true then callV S [addr, H] [(cs "certfile", dflt a.cert .none), (cs "keyfile", dflt a.key .none), (cs "password", dflt a.password .none)]
  else callV S [addr, H]
def MakeServerAt (a : MakeArgs) (w : World) (s : S) (y : R V) : Prop := ∀ H, Arg a.handler (.meth (cs "BaseHTTPRequestHandler")) H → ∀ S', Arg a.server (.meth (cs "ThreadingHTTPServer")) S' → ∀ protocol, Arg a.protocol (.str (cs "HTTP/1.0")) protocol →
  ∀ port, Arg a.port (.int 8000) port → ∀ bind, Arg a.bind .none bind → ∀ cert, Arg a.cert .none cert → ∀ key, Arg a.key .none key → ∀ password, Arg a.password .none password → ∀ content, Arg a.content (.str (cs "application/octet-stream")) content →
  On (w.ask "_get_best_family" [bind, port] s) y fun r s => UnpackTwo r w s y fun f addr s => Put S' "address_family" f w s y fun s => Put H "protocol_version" protocol w s y fun s => Put H "default_content_type" content w s y fun s => Truth cert w s y fun b s =>
  (b = true → Called S' [addr, H] [(cs "certfile", cert), (cs "keyfile", key), (cs "password", password)] w s y fun v s => y = (.ok v, s)) ∧ (¬b = true → Called S' [addr, H] [] w s y fun v s => y = (.ok v, s))
theorem called_lastK {f a k w s} {y : R V} : (Called f a k w s y fun v s => y = (.ok v, s)) ↔ y = callV f a k w s := (called_iff (k := fun v s => (.ok v, s)) fun _ _ => Iff.rfl).trans (by rw [then_pure])
theorem makeServer_iff {a w s y} : MakeServerAt a w s y ↔ y = makeServer a w s := by
  unfold MakeServerAt makeServer
  rw [one_iff fun _ => arg_iff, one_iff fun _ => arg_iff, one_iff fun _ => arg_iff, one_iff fun _ => arg_iff, one_iff fun _ => arg_iff, one_iff fun _ => arg_iff, one_iff fun _ => arg_iff, one_iff fun _ => arg_iff, one_iff fun _ => arg_iff]
  simp only [bind_run, ite_run]
  exact on_iff fun _ _ => unpackTwo_iff fun _ _ _ => put_iff fun _ _ => put_iff fun _ _ => put_iff fun _ _ => truth_iff fun _ _ => if_iff called_lastK called_lastK
/-- `with cm as f: x = m`: what x is when m came to its end, and the exception that leaves the statement. __exit__ is told the exception of m, and it is gone when this answers something true. -/
def withM (cm : V) (m : V → M V) : World → S → Option V × Option X × S := fun w s => match call "__enter__" [cm] [] w s with
  | (.error e, s) => (none, some e, s)
  | (.ok f, s) => match m f w s with
    | (.ok v, s) => (match call "__exit__" [cm, .none, .none, .none] [] w s with | (.error e, s) => (some v, some e, s) | (.ok _, s) => (some v, none, s))
    | (.error e, s) => match isA "__exit__" (cm :: excArgs e) w s with | (.error e', s) => (none, some e', s) | (.ok b, s) => (none, if b = true then none else some e, s)
def With (cm : V) (Body : V → S → R V → Prop) (w : World) (s : S) (K : Option V → Option X → S → Prop) : Prop := ∀ r, r = w.ask "__enter__" [cm] s → (∀ e s, r = (.error e, s) → K none (some e) s) ∧ ∀ f s, r = (.ok f, s) → ∀ z, Body f s z →
  (∀ v s, z = (.ok v, s) → ∀ x, x = w.ask "__exit__" [cm, .none, .none, .none] s → (∀ e s, x = (.error e, s) → K (some v) (some e) s) ∧ ∀ u s, x = (.ok u, s) → K (some v) none s) ∧
  (∀ e s, z = (.error e, s) → ∀ x : R Bool, IsA "__exit__" [cm, .meth (e.mro.headD []), excObj e, .meth (cs "traceback")] w s x (fun b s => x = (.ok b, s)) →
    (∀ e' s, x = (.error e', s) → K none (some e') s) ∧ (∀ s, x = (.ok true, s) → K none none s) ∧ (∀ s, x = (.ok false, s) → K none (some e) s))
theorem isA_last {f l w s} {x : R Bool} : (IsA f l w s x fun b s => x = (.ok b, s)) ↔ x = isA f l w s := (isA_iff (k := fun b s => (.ok b, s)) fun _ _ => Iff.rfl).trans (by rw [then_pure])
theorem with_iff {cm Body w s K} {m : V → M V} (h : ∀ f s z, Body f s z ↔ z = m f w s) : With cm Body w s K ↔ K (withM cm m w s).1 (withM cm m w s).2.1 (withM cm m w s).2.2 := by
  unfold With withM; rw [forall_eq, show call "__enter__" [cm] [] w s = w.ask "__enter__" [cm] s from rfl]
  rcases w.ask "__enter__" [cm] s with ⟨e | f, s⟩
  · exact ⟨fun l => l.1 e s rfl, fun l => ⟨fun _ _ q => (by cases q; exact l), fun _ _ q => by cases q⟩⟩
  refine Iff.trans ⟨fun l => l.2 f s rfl, fun l => ⟨fun _ _ q => (by cases q), fun _ _ q => by cases q; exact l⟩⟩ ?_
  rw [one_iff fun _ => h _ _ _]; dsimp only
  rcases m f w s with ⟨e | v, s⟩
  · refine Iff.trans ⟨fun l => l.2 e s rfl, fun l => ⟨fun _ _ q => (by cases q), fun _ _ q => by cases q; exact l⟩⟩ ?_
    refine (one_iff (P := fun x : R Bool => IsA "__exit__" [cm, .meth (e.mro.headD []), excObj e, .meth (cs "traceback")] w s x fun b s => x = (.ok b, s)) (c := isA "__exit__" (cm :: excArgs e) w s) fun x => isA_last).trans ?_
    dsimp only
    rcases isA "__exit__" (cm :: excArgs e) w s with ⟨e' | b, s⟩
    · exact ⟨fun l => l.1 e' s rfl, fun l => ⟨fun _ _ q => (by cases q; exact l), fun _ q => (by cases q), fun _ q => by cases q⟩⟩
    · cases b
      · exact ⟨fun l => l.2.2 s rfl, fun l => ⟨fun _ _ q => (by cases q), fun _ q => (by cases q), fun _ q => by cases q; exact l⟩⟩
      · exact ⟨fun l => l.2.1 s rfl, fun l => ⟨fun _ _ q => (by cases q), fun _ q => (by cases q; exact l), fun _ q => by cases q⟩⟩
  · refine Iff.trans ⟨fun l => l.1 v s rfl, fun l => ⟨fun _ _ q => (by cases q; exact l), fun _ _ q => by cases q⟩⟩ ?_
    dsimp only; rw [forall_eq, show call "__exit__" [cm, .none, .none, .none] [] w s = w.ask "__exit__" [cm, .none, .none, .none] s from rfl]
    rcases w.ask "__exit__" [cm, .none, .none, .none] s with ⟨e | u, s⟩
    · exact ⟨fun l => l.1 e s rfl, fun l => ⟨fun _ _ q => (by cases q; exact l), fun _ _ q => by cases q⟩⟩
    · exact ⟨fun l => l.2 u s rfl, fun l => ⟨fun _ _ q => (by cases q), fun _ _ q => by cases q; exact l⟩⟩
/-- What test does with the server -/
def serving (cert httpd : V) : M V := do
  let (host, port) ← unpackTwo (← front (← meth (← readP httpd "socket") "getsockname"))
  let shown ← (do if (← inM (st ":") host) = true then do let h ← fmtM host; return .str (91 :: (h ++ [93])) else return host : M V)
  let b ← truthM cert
  let t ← readP (← call "_colorize.get_theme") "http_server"
  let u ← fmtM shown; let p ← fmtM port
  let url := (if b = true then cs "https" else cs "http") ++ (cs "://" ++ (u ++ 58 :: (p ++ [47])))
  let c1 ← fmtM (← readP t "serving"); let h ← fmtM host; let p ← fmtM port; let c2 ← fmtM (← readP t "reset"); let c3 ← fmtM (← readP t "url"); let c4 ← fmtM (← readP t "reset")
  let _ ← call "print" [.str (c1 ++ (cs "Serving " ++ ((if b = true then cs "HTTPS" else cs "HTTP") ++ (cs " on " ++ (h ++ (cs " port " ++ (p ++ (c2 ++ (cs " (" ++ (c3 ++ (url ++ (c4 ++ cs ") ..."))))))))))))]
  tryX (do let _ ← meth httpd "serve_forever"; return .none) ["KeyboardInterrupt"] fun _ => do let _ ← call "print" [st "\nKeyboard interrupt received, exiting."]; let _ ← call "sys.exit" [.int 0]; return .none
def Serving (cert httpd : V) (w : World) (s : S) (y : R V) : Prop := ReadP httpd "socket" w s y fun k s => Meth k "getsockname" [] w s y fun a s => Front a w s y fun a s => UnpackTwo a w s y fun host port s =>
  let Go : V → S → Prop := fun shown s => Truth cert w s y fun b s => ∀ big small, ((b = true → big = cs "HTTPS" ∧ small = cs "https") ∧ (¬b = true → big = cs "HTTP" ∧ small = cs "http")) →
    On (w.ask "_colorize.get_theme" [] s) y fun g s => ReadP g "http_server" w s y fun t s => Fmt shown w s y fun u s => Fmt port w s y fun p s => ReadP t "serving" w s y fun c1 s => Fmt c1 w s y fun c1 s => Fmt host w s y fun h s => Fmt port w s y fun p' s =>
    ReadP t "reset" w s y fun c2 s => Fmt c2 w s y fun c2 s => ReadP t "url" w s y fun c3 s => Fmt c3 w s y fun c3 s => ReadP t "reset" w s y fun c4 s => Fmt c4 w s y fun c4 s =>
    On (w.ask "print" [.str (c1 ++ (cs "Serving " ++ (big ++ (cs " on " ++ (h ++ (cs " port " ++ (p' ++ (c2 ++ (cs " (" ++ (c3 ++ ((small ++ (cs "://" ++ (u ++ cs ":" ++ p ++ cs "/"))) ++ (c4 ++ cs ") ..."))))))))))))] s) y fun _ s =>
    Attempt (fun r : R V => Meth httpd "serve_forever" [] w s r fun _ s => r = (.ok .none, s)) ["KeyboardInterrupt"] y (fun _ s => On (w.ask "print" [.str (cs "\nKeyboard interrupt received, exiting.")] s) y fun _ s => On (w.ask "sys.exit" [.int 0] s) y fun _ s => y = (.ok .none, s)) fun v s => y = (.ok v, s)
  InAt (.str (cs ":")) host w s y fun b s => (b = true → Fmt host w s y fun h s => Go (.str (cs "[" ++ (h ++ cs "]"))) s) ∧ (¬b = true → Go host s)
theorem serving_iff {c h w s y} : Serving c h w s y ↔ y = serving c h w s := by
  unfold Serving serving; simp only [bind_run, then_then]
  refine readP_iff fun _ _ => meth_iff fun _ _ => front_iff fun _ _ => unpackTwo_iff fun host port s => ?_
  have names : ∀ (b : Bool) (P : T → T → Prop), (∀ big small, ((b = true → big = cs "HTTPS" ∧ small = cs "https") ∧ (¬b = true → big = cs "HTTP" ∧ small = cs "http")) → P big small) ↔ P (if b = true then cs "HTTPS" else cs "HTTP") (if b = true then cs "https" else cs "http") := fun b P => by
    cases b
    · exact ⟨fun h => h _ _ ⟨fun q => (by cases q), fun _ => ⟨rfl, rfl⟩⟩, fun h a c q => by obtain ⟨rfl, rfl⟩ := q.2 (by simp); exact h⟩
    · exact ⟨fun h => h _ _ ⟨fun _ => ⟨rfl, rfl⟩, fun n => absurd rfl n⟩, fun h a c q => by obtain ⟨rfl, rfl⟩ := q.1 rfl; exact h⟩
  simp only [names, ite_run, then_ite, bind_run, then_then, pure_run, then_ok, try_run]
  have u : ∀ u p : T, u ++ cs ":" ++ p ++ cs "/" = u ++ 58 :: (p ++ [47]) := fun u p => by simp [cs]
  simp only [u]
  refine in_iff fun _ _ => if_iff (fmt_iff fun _ _ => ?_) ?_ <;>
  · refine truth_iff fun _ _ => on_iff fun _ _ => readP_iff fun _ _ => fmt_iff fun _ _ => fmt_iff fun _ _ => readP_iff fun _ _ => fmt_iff fun _ _ => fmt_iff fun _ _ => fmt_iff fun _ _ => readP_iff fun _ _ => fmt_iff fun _ _ => readP_iff fun _ _ => fmt_iff fun _ _ => readP_iff fun _ _ => fmt_iff fun _ _ => on_iff fun _ _ => ?_
    exact attempt_iff (fun _ => meth_iff fun _ _ => Iff.rfl) (fun _ _ => on_iff fun _ _ => on_iff fun _ _ => Iff.rfl) fun _ _ => Iff.rfl
def leave (r : Option V × Option X × S) : R V := match r.2.1 with | some e => (.error e, r.2.2) | none => (.ok .none, r.2.2)
def testServer (a : MakeArgs) : M V := do
  let cm ← call "_make_server" [] [(cs "HandlerClass", dflt a.handler (cls "SimpleHTTPRequestHandler")), (cs "ServerClass", dflt a.server (cls "ThreadingHTTPServer")), (cs "protocol", dflt a.protocol (st "HTTP/1.0")), (cs "port", dflt a.port (.int 8000)), (cs "bind", dflt a.bind .none),
    (cs "tls_cert", dflt a.cert .none), (cs "tls_key", dflt a.key .none), (cs "tls_password", dflt a.password .none), (cs "default_content_type", dflt a.content (st "application/octet-stream"))]
  fun w s => leave (withM cm (serving (dflt a.cert .none)) w s)
def TestServerAt (a : MakeArgs) (w : World) (s : S) (y : R V) : Prop := ∀ H, Arg a.handler (.meth (cs "SimpleHTTPRequestHandler")) H → ∀ S', Arg a.server (.meth (cs "ThreadingHTTPServer")) S' → ∀ protocol, Arg a.protocol (.str (cs "HTTP/1.0")) protocol →
  ∀ port, Arg a.port (.int 8000) port → ∀ bind, Arg a.bind .none bind → ∀ cert, Arg a.cert .none cert → ∀ key, Arg a.key .none key → ∀ password, Arg a.password .none password → ∀ content, Arg a.content (.str (cs "application/octet-stream")) content →
  On (w.ask "_make_server" [] s [(cs "HandlerClass", H), (cs "ServerClass", S'), (cs "protocol", protocol), (cs "port", port), (cs "bind", bind), (cs "tls_cert", cert), (cs "tls_key", key), (cs "tls_password", password), (cs "default_content_type", content)]) y fun cm s =>
  With cm (fun f s z => Serving cert f w s z) w s fun _ e s => (∀ x, e = some x → y = (.error x, s)) ∧ (e = none → y = (.ok .none, s))
theorem leave_iff {r : Option V × Option X × S} {y : R V} : ((∀ x, r.2.1 = some x → y = (.error x, r.2.2)) ∧ (r.2.1 = none → y = (.ok .none, r.2.2))) ↔ y = leave r := by
  obtain ⟨a, _ | e, s⟩ := r
  · exact ⟨fun l => l.2 rfl, fun l => ⟨fun _ q => (by cases q), fun _ => l⟩⟩
  · exact ⟨fun l => l.1 e rfl, fun l => ⟨fun _ q => (by cases q; exact l), fun q => by cases q⟩⟩
theorem testServer_iff {a w s y} : TestServerAt a w s y ↔ y = testServer a w s := by
  unfold TestServerAt testServer
  rw [one_iff fun _ => arg_iff, one_iff fun _ => arg_iff, one_iff fun _ => arg_iff, one_iff fun _ => arg_iff, one_iff fun _ => arg_iff, one_iff fun _ => arg_iff, one_iff fun _ => arg_iff, one_iff fun _ => arg_iff, one_iff fun _ => arg_iff, bind_run]
  refine on_iff fun cm s => ?_
  rw [with_iff (m := serving (dflt a.cert .none)) fun _ _ _ => serving_iff]; exact leave_iff

/-! ### _main (:1084-1164) and __getattr__ (:1167-1173) -/
/-- The options, without that for the directory, which stands behind the first and has os.getcwd() as its default -/
def firstOpts : List (List String × List (String × V)) := [(["-b", "--bind"], [("metavar", st "ADDRESS"), ("help", st "bind to this address (default: all interfaces)")])]
def laterOpts : List (List String × List (String × V)) := [
  (["-p", "--protocol"], [("metavar", st "VERSION"), ("default", st "HTTP/1.0"), ("help", st "conform to this HTTP version (default: %(default)s)")]),
  (["--content-type"], [("default", st "application/octet-stream"), ("help", st "default content type for unknown extensions (default: %(default)s)")]),
  (["--tls-cert"], [("metavar", st "PATH"), ("help", st "path to the TLS certificate chain file")]),
  (["--tls-key"], [("metavar", st "PATH"), ("help", st "path to the TLS key file")]),
  (["--tls-password-file"], [("metavar", st "PATH"), ("help", st "path to the password file for the TLS key")]),
  (["port"], [("default", .int 8000), ("type", cls "int"), ("nargs", st "?"), ("help", st "bind to this port (default: %(default)s)")]),
  (["-H", "--header"], [("nargs", .int 2), ("action", st "append"), ("metavar", V.list [st "HEADER", st "VALUE"]), ("help", st "Add a custom response header (can be specified multiple times)")])]
def errorM (p : V) (t : T) : M Unit := do let _ ← meth p "error" [.str t]; return ()
def ErrorAt {β : Type} (p : V) (t : T) (w : World) (s : S) (y : R β) (K : S → Prop) : Prop := Meth p "error" [.str t] w s y fun _ s => K s
theorem error_iff {β : Type} {p t w s} {y : R β} {K} {k : Unit → S → R β} (h : ∀ s, K s ↔ y = k () s) : ErrorAt p t w s y K ↔ y = Then (errorM p t w s) k := by unfold ErrorAt errorM; rw [bind_run, then_then]; exact meth_iff fun _ _ => h _
def onlyWith (p args : V) (t : String) : M Unit := do if (← truthM (← readP args "tls_cert")) = true then return () else errorM p (cs t)
/-- `f.read().strip()` -/
def readPw (f : V) : M V := do let r ← meth f "read"; textOr r (fun t => return .str (strip t)) (meth r "strip")
def ReadPw (f : V) (w : World) (s : S) (y : R V) : Prop := Meth f "read" [] w s y fun r s => TextOr r (fun t => ∀ u, Trim t u → y = (.ok (.str u), s)) (Meth r "strip" [] w s y fun v s => y = (.ok v, s))
theorem readPw_iff {f w s y} : ReadPw f w s y ↔ y = readPw f w s := by
  unfold ReadPw readPw; rw [bind_run]; refine meth_iff fun r _ => textOr_iff (fun _ => ?_) meth_last
  rw [one_iff fun _ => trim_iff]; exact Iff.rfl
def openPw (args : V) : M V := do call "open" [← readP args "tls_password_file", st "r"] [(cs "encoding", st "utf-8")]
def afterRead (p : V) (v : Option V) (e : Option X) : M V := match e with
  | none => return v.getD .none
  | some e => if e.is "OSError" = true then do errorM p (cs "Failed to read TLS password file: " ++ e.text); return v.getD .none else raise e
/-- Behind the try statement: an OSError of the name of the file, of open(), of the reading or of __exit__ is told by parser.error, and another exception goes on; the password is what was read, if the reading came to its end. -/
def passwordOf (p args : V) : M V := do
  let r ← (fun w s => match openPw args w s with | (.error e, s) => (.ok (none, some e), s) | (.ok cm, s) => let r := withM cm readPw w s; (.ok (r.1, r.2.1), r.2.2) : M (Option V × Option X))
  afterRead p r.1 r.2
def PasswordOf {β : Type} (p args : V) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop := 
  let Go : Option V → Option X → S → Prop := fun v e s => ∀ pw, Arg v .none pw → (e = none → K pw s) ∧ ∀ x, e = some x → (x.is "OSError" = true → ErrorAt p (cs "Failed to read TLS password file: " ++ x.text) w s y fun s => K pw s) ∧ (¬x.is "OSError" = true → y = (.error x, s))
  ∀ r : R V, (ReadP args "tls_password_file" w s r fun g s => r = w.ask "open" [g, .str (cs "r")] s [(cs "encoding", .str (cs "utf-8"))]) → (∀ e s, r = (.error e, s) → Go none (some e) s) ∧ ∀ cm s, r = (.ok cm, s) → With cm (fun f s z => ReadPw f w s z) w s Go
theorem passwordOf_iff {β : Type} {p a w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : PasswordOf p a w s y K ↔ y = Then (passwordOf p a w s) k := by
  unfold PasswordOf passwordOf; simp only [bind_run, then_then]
  have go : ∀ (v : Option V) (e : Option X) s, (∀ pw, Arg v .none pw → (e = none → K pw s) ∧ ∀ x, e = some x → (x.is "OSError" = true → ErrorAt p (cs "Failed to read TLS password file: " ++ x.text) w s y fun s => K pw s) ∧ (¬x.is "OSError" = true → y = (.error x, s))) ↔
      y = Then (afterRead p v e w s) k := fun v e s => by
    unfold afterRead
    rw [one_iff fun _ => arg_iff, show dflt v V.none = v.getD .none by cases v <;> rfl]
    cases e with
    | none => exact Iff.trans ⟨fun l => l.1 rfl, fun l => ⟨fun _ => l, fun _ q => by cases q⟩⟩ (h _ _)
    | some x =>
      refine Iff.trans ⟨fun l => l.2 x rfl, fun l => ⟨fun q => (by cases q), fun _ q => by cases q; exact l⟩⟩ ?_
      dsimp only; rw [ite_run, then_ite]; refine if_iff ?_ Iff.rfl
      rw [bind_run, then_then]; exact error_iff fun _ => h _ _
  rw [one_iff (c := openPw a w s) fun r => by unfold openPw; rw [bind_run]; exact readP_iff fun _ _ => Iff.rfl]
  rcases openPw a w s with ⟨e | cm, s⟩
  · exact Iff.trans ⟨fun l => l.1 e s rfl, fun l => ⟨fun _ _ q => (by cases q; exact l), fun _ _ q => by cases q⟩⟩ (go none (some e) s)
  · refine Iff.trans ⟨fun l => l.2 cm s rfl, fun l => ⟨fun _ _ q => (by cases q), fun _ _ q => by cases q; exact l⟩⟩ ?_
    rw [with_iff (m := readPw) fun _ _ _ => readPw_iff]; exact go (withM cm readPw w s).1 (withM cm readPw w s).2.1 (withM cm readPw w s).2.2
/-- The class of the server, and what test gets of the arguments -/
def runTest (args pw : V) : M V := do
  let b ← truthM (← readP args "tls_cert")
  let port ← readP args "port"; let bind ← readP args "bind"; let protocol ← readP args "protocol"; let content ← readP args "content_type"; let cert ← readP args "tls_cert"; let key ← readP args "tls_key"
  let _ ← call "test" [] [(cs "HandlerClass", cls "SimpleHTTPRequestHandler"), (cs "ServerClass", if b = true then cls "HTTPSDualStackServer" else cls "HTTPDualStackServer"), (cs "port", port), (cs "bind", bind), (cs "protocol", protocol), (cs "content_type", content), (cs "tls_cert", cert), (cs "tls_key", key), (cs "tls_password", pw)]
  return .none
def RunTest (args pw : V) (w : World) (s : S) (y : R V) : Prop := ReadP args "tls_cert" w s y fun c s => Truth c w s y fun b s => ∀ S', ((b = true → S' = .meth (cs "HTTPSDualStackServer")) ∧ (¬b = true → S' = .meth (cs "HTTPDualStackServer"))) →
  ReadP args "port" w s y fun port s => ReadP args "bind" w s y fun bind s => ReadP args "protocol" w s y fun protocol s => ReadP args "content_type" w s y fun content s => ReadP args "tls_cert" w s y fun cert s => ReadP args "tls_key" w s y fun key s =>
  On (w.ask "test" [] s [(cs "HandlerClass", .meth (cs "SimpleHTTPRequestHandler")), (cs "ServerClass", S'), (cs "port", port), (cs "bind", bind), (cs "protocol", protocol), (cs "content_type", content), (cs "tls_cert", cert), (cs "tls_key", key), (cs "tls_password", pw)]) y fun _ s => y = (.ok .none, s)
theorem runTest_iff {a p w s y} : RunTest a p w s y ↔ y = runTest a p w s := by
  unfold RunTest runTest; simp only [bind_run, then_then]
  refine readP_iff fun _ _ => truth_iff fun b _ => ?_
  have pick : ∀ (P : V → Prop), (∀ S', ((b = true → S' = .meth (cs "HTTPSDualStackServer")) ∧ (¬b = true → S' = .meth (cs "HTTPDualStackServer"))) → P S') ↔ P (if b = true then cls "HTTPSDualStackServer" else cls "HTTPDualStackServer") := fun P => by
    cases b
    · exact ⟨fun h => h _ ⟨fun q => (by cases q), fun _ => rfl⟩, fun h _ q => by rw [q.2 (by simp)]; exact h⟩
    · exact ⟨fun h => h _ ⟨fun _ => rfl, fun n => absurd rfl n⟩, fun h _ q => by rw [q.1 rfl]; exact h⟩
  rw [pick]
  exact readP_iff fun _ _ => readP_iff fun _ _ => readP_iff fun _ _ => readP_iff fun _ _ => readP_iff fun _ _ => readP_iff fun _ _ => on_iff fun _ _ => Iff.rfl
def httpMain (a : Option V) : M V := do
  let p ← call "argparse.ArgumentParser"
  giveOpts p firstOpts
  let f ← readP p "add_argument"; let d ← call "os.getcwd"; let _ ← callV f [st "-d", st "--directory"] [(cs "default", d), (cs "help", st "serve this directory (default: current directory)")]
  giveOpts p laterOpts
  let args ← meth p "parse_args" [dflt a .none]
  (do if (← truthM (← readP args "tls_cert")) = true then return () else do if (← truthM (← readP args "tls_key")) = true then errorM p (cs "--tls-key requires --tls-cert to be set") else return () : M Unit)
  let pw ← (do if (← truthM (← readP args "tls_password_file")) = true then do onlyWith p args "--tls-password-file requires --tls-cert to be set"; passwordOf p args else return .none : M V)
  runTest args pw
def HttpMainAt (a : Option V) (w : World) (s : S) (y : R V) : Prop := ∀ argv, Arg a .none argv → On (w.ask "argparse.ArgumentParser" [] s) y fun p s => OptsGiven p w y (fun s =>
  ReadP p "add_argument" w s y fun f s => On (w.ask "os.getcwd" [] s) y fun d s => Called f [.str (cs "-d"), .str (cs "--directory")] [(cs "default", d), (cs "help", .str (cs "serve this directory (default: current directory)"))] w s y fun _ s =>
  OptsGiven p w y (fun s => Meth p "parse_args" [argv] w s y fun args s =>
    let Then' : S → Prop := fun s => ReadP args "tls_password_file" w s y fun f s => Truth f w s y fun b s => (b = true → ReadP args "tls_cert" w s y fun c s => Truth c w s y fun b s =>
      (b = true → PasswordOf p args w s y fun pw s => RunTest args pw w s y) ∧ (¬b = true → ErrorAt p (cs "--tls-password-file requires --tls-cert to be set") w s y fun s => PasswordOf p args w s y fun pw s => RunTest args pw w s y)) ∧ (¬b = true → RunTest args .none w s y)
    ReadP args "tls_cert" w s y fun c s => Truth c w s y fun b s => (b = true → Then' s) ∧ (¬b = true → ReadP args "tls_key" w s y fun k s => Truth k w s y fun b s => (b = true → ErrorAt p (cs "--tls-key requires --tls-cert to be set") w s y Then') ∧ (¬b = true → Then' s))) laterOpts s) firstOpts s
theorem httpMain_iff {a w s y} : HttpMainAt a w s y ↔ y = httpMain a w s := by
  unfold HttpMainAt httpMain onlyWith; rw [one_iff fun _ => arg_iff]; simp only [bind_run, then_then, ite_run, then_ite, pure_run, then_ok]
  refine on_iff fun p s => giveOpts_iff fun s => readP_iff fun _ _ => on_iff fun _ _ => called_iff fun _ _ => giveOpts_iff fun s => meth_iff fun args s => ?_
  refine readP_iff fun _ _ => truth_iff fun _ _ => if_iff ?_ (readP_iff fun _ _ => truth_iff fun _ _ => if_iff (error_iff fun _ => ?_) ?_) <;>
  · refine readP_iff fun _ _ => truth_iff fun _ _ => if_iff (readP_iff fun _ _ => truth_iff fun _ _ => if_iff (passwordOf_iff fun _ _ => runTest_iff) (error_iff fun _ => passwordOf_iff fun _ _ => runTest_iff)) runTest_iff
/-- DualStackServerMixin.server_bind, in _main: an exception of class Exception of the first part is as none. -/
def mixinBind (o : V) : M V := do
  let _ ← tryX (do meth (← readP o "socket") "setsockopt" [cls "socket.IPPROTO_IPV6", cls "socket.IPV6_V6ONLY", .int 0]) ["Exception"] fun _ => return .none
  call "super().server_bind" [o]
def MixinBindAt (o : V) (w : World) (s : S) (y : R V) : Prop := Attempt (fun r : R V => ReadP o "socket" w s r fun k s => Meth k "setsockopt" [.meth (cs "socket.IPPROTO_IPV6"), .meth (cs "socket.IPV6_V6ONLY"), .int 0] w s r fun v s => r = (.ok v, s)) ["Exception"] y
  (fun _ s => y = w.ask "super().server_bind" [o] s) fun _ s => y = w.ask "super().server_bind" [o] s
theorem mixinBind_iff {o w s y} : MixinBindAt o w s y ↔ y = mixinBind o w s := by
  unfold MixinBindAt mixinBind; rw [bind_run, try_run, then_else]
  exact attempt_iff (fun _ => by rw [bind_run]; exact readP_iff fun _ _ => meth_last) (fun _ _ => Iff.rfl) fun _ _ => Iff.rfl
/-- DualStackServerMixin.finish_request, for the args of the call of _main -/
def finishRequest (a : V × V × V × V) : M V := do
  let (args, o, request, client) := a
  let f ← readP o "RequestHandlerClass"; let d ← readP args "directory"; let h ← readP args "header"
  let _ ← callV f [request, client, o] [(cs "directory", d), (cs "extra_response_headers", h)]
  return .none
def FinishRequestAt (a : V × V × V × V) (w : World) (s : S) (y : R V) : Prop := ReadP a.2.1 "RequestHandlerClass" w s y fun f s => ReadP a.1 "directory" w s y fun d s => ReadP a.1 "header" w s y fun h s =>
  Called f [a.2.2.1, a.2.2.2, a.2.1] [(cs "directory", d), (cs "extra_response_headers", h)] w s y fun _ s => y = (.ok .none, s)
theorem finishRequest_iff {a w s y} : FinishRequestAt a w s y ↔ y = finishRequest a w s := by unfold FinishRequestAt finishRequest; sl
def noModAttr (t : T) : X := builtinX "AttributeError" [] (cs "module 'http.server' has no attribute " ++ t)
def moduleAttr (name : V) : M V := do
  if (← truthM (← eqM name (st "__version__"))) = true then do let _ ← call "warnings._deprecated" [st "__version__"] [(cs "remove", V.list [.int 3, .int 20])]; return st "0.6"
  else do let r ← reprM name; raise (noModAttr r)
def ModuleAttrAt (name : V) (w : World) (s : S) (y : R V) : Prop := Compared name (.str (cs "__version__")) w s y fun r s => Truth r w s y fun b s =>
  (b = true → On (w.ask "warnings._deprecated" [.str (cs "__version__")] s [(cs "remove", V.list [.int 3, .int 20])]) y fun _ s => y = (.ok (.str (cs "0.6")), s)) ∧
  (¬b = true → Repr name w s y fun r s => y = (.error (builtinX "AttributeError" [] (cs "module 'http.server' has no attribute " ++ r)), s))
theorem moduleAttr_iff {n w s y} : ModuleAttrAt n w s y ↔ y = moduleAttr n w s := by
  unfold ModuleAttrAt moduleAttr; simp only [bind_run, ite_run]
  exact compared_iff fun _ _ => truth_iff fun _ _ => if_iff (on_iff fun _ _ => Iff.rfl) (repr_iff fun _ _ => Iff.rfl)
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Hs
