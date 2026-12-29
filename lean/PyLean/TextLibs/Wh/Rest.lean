import PyLean.TextLibs.Wh.Base
import PyLean.TextLibs.Hs.Handler

/-! Lib/wsgiref/handlers.py, CPython 3.15.2: finish_response and SimpleHandler._write with their loops, start_response and its two helpers, send_preamble, _needs_transcode and IISCGIHandler.__init__ -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)
open Hs (latinM Latin latin_iff)

/-! ### start_response, _validate_status and _convert_string_type (:226-268) -/
def assertX (t : T) : X := builtinX "AssertionError" [] t
/-- a is self, value and title. -/
def convertM (a : V × V × T) : M V := textOr a.2.1 (fun _ => return a.2.1) do let r ← reprB a.2.1; raise (assertX (a.2.2 ++ (cs " must be of type str (got " ++ (r ++ cs ")"))))
def ConvertAt (a : V × V × T) (w : World) (s : S) (y : R V) : Prop := TextOr a.2.1 (fun _ => y = (.ok a.2.1, s)) (ReprB a.2.1 w s y fun r s => y = (.error (builtinX "AssertionError" [] (a.2.2 ++ (cs " must be of type str (got " ++ (r ++ cs ")")))), s))
theorem convert_iff {a w s y} : ConvertAt a w s y ↔ y = convertM a w s := textOr_iff (fun _ => Iff.rfl) (by rw [bind_run]; exact reprB_iff fun _ _ => Iff.rfl)
def ctrlX : X := valueX (cs "Control characters are not allowed in status")
/-- a is self and the status, a text. -/
def validM (a : V × T) : M V :=
  if ∃ c ∈ a.2, c < 32 ∨ c = 127 then raise ctrlX else if a.2.length < 4 then raise (assertT "Status must be at least 4 characters")
  else if ∀ c ∈ a.2.take 3, UnicodeObj.isDigit c = true then (if a.2[3]? = some 32 then return .none else raise (assertT "Status message must have a space after code")) else raise (assertT "Status message must begin w/3-digit code")
def ValidAt (a : V × T) (_ : World) (s : S) (y : R V) : Prop := ((∃ c ∈ a.2, c < 32 ∨ c = 127) → y = (.error (valueX (cs "Control characters are not allowed in status")), s)) ∧ (¬(∃ c ∈ a.2, c < 32 ∨ c = 127) →
  (a.2.length < 4 → y = (.error (builtinX "AssertionError" [] (cs "Status must be at least 4 characters")), s)) ∧ (¬a.2.length < 4 → ((∀ c ∈ a.2.take 3, UnicodeObj.isDigit c = true) →
    (a.2[3]? = some 32 → y = (.ok .none, s)) ∧ (¬a.2[3]? = some 32 → y = (.error (builtinX "AssertionError" [] (cs "Status message must have a space after code")), s))) ∧
    (¬(∀ c ∈ a.2.take 3, UnicodeObj.isDigit c = true) → y = (.error (builtinX "AssertionError" [] (cs "Status message must begin w/3-digit code")), s))))
theorem valid_iff {a w s y} : ValidAt a w s y ↔ y = validM a w s := by
  unfold ValidAt validM; simp only [ite_run]; exact if_iff Iff.rfl (if_iff Iff.rfl (if_iff (if_iff Iff.rfl Iff.rfl) Iff.rfl))
/-- active is the exception that is handled when the call is made. -/
structure StartArgs where
  self : V
  status : V
  headers : V
  exc : Option V := none
  active : Option X := none
def again (e : Option X) : X := match e with | some e => e | none => builtinX "RuntimeError" [] (cs "No active exception to reraise")
def headM (o : V) (v : V) : M Unit := do
  let (n, v) ← unpackTwo v; let n ← meth o "_convert_string_type" [n, st "Header name"]; let v ← meth o "_convert_string_type" [v, st "Header value"]
  if (← isA "is_hop_by_hop" [n]) = true then do let n ← fmtM n; let v ← fmtM v; raise (assertX (cs "Hop-by-hop header, '" ++ (n ++ (cs ": " ++ (v ++ cs "', not allowed"))))) else return ()
def begun (a : StartArgs) : M V := do
  let o := a.self; let _ ← setV o "status" a.status; let c ← readP o "headers_class"; let _ ← setV o "headers" (← callV c [a.headers])
  let t ← meth o "_convert_string_type" [a.status, st "Status"]; let _ ← meth o "_validate_status" [t]
  let _ ← Tm.eachM (headM o) (← iterM a.headers); readP o "write"
def startM (a : StartArgs) : M V := do
  if (← truthM (dflt a.exc .none)) = true then do if (← truthM (← readP a.self "headers_sent")) = true then raise (again a.active) else begun a
  else do if (← readP a.self "headers") = .none then begun a else raise (assertT "Headers already set!")
def Begun (a : StartArgs) (w : World) (s : S) (y : R V) : Prop := let o := a.self
  Put o "status" a.status w s y fun s => ReadP o "headers_class" w s y fun c s => Called c [a.headers] [] w s y fun h s => Put o "headers" h w s y fun s => Meth o "_convert_string_type" [a.status, .str (cs "Status")] w s y fun t s => Meth o "_validate_status" [t] w s y fun _ s =>
  Iter a.headers w s y fun l s => Tm.EachAt (fun v s K => UnpackTwo v w s y fun n v s => Meth o "_convert_string_type" [n, .str (cs "Header name")] w s y fun n s => Meth o "_convert_string_type" [v, .str (cs "Header value")] w s y fun v s => IsA "is_hop_by_hop" [n] w s y fun b s =>
    (b = true → Fmt n w s y fun n s => Fmt v w s y fun v s => y = (.error (builtinX "AssertionError" [] (cs "Hop-by-hop header, '" ++ (n ++ (cs ": " ++ (v ++ cs "', not allowed"))))), s)) ∧ (¬b = true → K () s)) l s fun _ s => ReadP o "write" w s y fun v s => y = (.ok v, s)
def StartAt (a : StartArgs) (w : World) (s : S) (y : R V) : Prop := ∀ exc, Arg a.exc .none exc → Truth exc w s y fun b s =>
  (b = true → ReadP a.self "headers_sent" w s y fun v s => Truth v w s y fun b s => (b = true → (∀ e, a.active = some e → y = (.error e, s)) ∧ (a.active = none → y = (.error (builtinX "RuntimeError" [] (cs "No active exception to reraise")), s))) ∧ (¬b = true → Begun a w s y)) ∧
  (¬b = true → ReadP a.self "headers" w s y fun h s => (h = .none → Begun a w s y) ∧ (¬h = .none → y = (.error (builtinX "AssertionError" [] (cs "Headers already set!")), s)))
theorem begun_iff {a w s y} : Begun a w s y ↔ y = begun a w s := by
  unfold Begun begun; simp only [bind_run]
  refine put_iff fun _ _ => readP_iff fun _ _ => called_iff fun _ _ => put_iff fun _ _ => meth_iff fun _ _ => meth_iff fun _ _ => iter_iff fun _ _ => Tm.each_iff (fun _ _ _ _ h => ?_) fun _ _ => Fi.readP_last
  unfold headM; simp only [bind_run, then_then, ite_run, then_ite]
  exact unpackTwo_iff fun _ _ _ => meth_iff fun _ _ => meth_iff fun _ _ => isA_iff fun _ _ => if_iff (fmt_iff fun _ _ => fmt_iff fun _ _ => Iff.rfl) (h _ _)
theorem start_iff {a w s y} : StartAt a w s y ↔ y = startM a w s := by
  unfold StartAt startM; rw [one_iff fun _ => arg_iff]; simp only [bind_run, ite_run]
  refine truth_iff fun _ _ => if_iff (readP_iff fun _ _ => truth_iff fun _ _ => if_iff ?_ begun_iff) (readP_iff fun _ _ => if_iff begun_iff Iff.rfl)
  rw [opt_two]; cases a.active <;> exact Iff.rfl

/-! ### send_preamble (:270-282); the operator % with a tuple written behind it is compiled as an f-string, so that each member is read and made a text before the next one is read. -/
/-- `self._write(t.encode('iso-8859-1'))` with f = self._write -/
def sent (f : V) (t : T) : M V := do let b ← latinM t; callV f [bytesV b]
def Sent (f : V) (t : T) (w : World) (s : S) (y : R V) (K : V → S → Prop) : Prop := Latin t s y fun b => Called f [bytesV b] [] w s y K
theorem sent_iff {f t w s} {y : R V} {K} {k : V → S → R V} (h : ∀ v s, K v s ↔ y = k v s) : Sent f t w s y K ↔ y = Then (sent f t w s) k := by unfold Sent sent; rw [bind_run, then_then]; exact latin_iff fun _ => called_iff h
/-- `'...%s...' % v`: bytes have the text of their repr. -/
def pctB (k : Kinds) (v : V) : M T := if (rawIn v).isSome = true then reprB v else pctS k v
def PctB {β : Type} (k : Kinds) (v : V) (w : World) (s : S) (y : R β) (K : T → S → Prop) : Prop := ((rawIn v).isSome = true → ReprB v w s y K) ∧ (¬(rawIn v).isSome = true → PctS k v w s y K)
theorem pctB_iff {β : Type} {q v w s} {y : R β} {K} {k : T → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : PctB q v w s y K ↔ y = Then (pctB q v w s) k := by unfold PctB pctB; rw [ite_run, then_ite]; exact if_iff (reprB_iff h) (pctS_iff h)
def software (o : V) (k : Kinds) : M V := do
  if (← truthM (← readP o "server_software")) = true then do
    if (← inM (st "Server") (← readP o "headers")) = true then return .none
    else do let f ← readP o "_write"; let t ← pctB k (← readP o "server_software"); let _ ← sent f (cs "Server: " ++ (t ++ cs "\r\n")); return .none
  else return .none
def Software (o : V) (k : Kinds) (w : World) (s : S) (y : R V) : Prop := ReadP o "server_software" w s y fun v s => Truth v w s y fun b s => (b = true → ReadP o "headers" w s y fun h s => InAt (.str (cs "Server")) h w s y fun b s => (b = true → y = (.ok .none, s)) ∧
  (¬b = true → ReadP o "_write" w s y fun f s => ReadP o "server_software" w s y fun v s => PctB k v w s y fun t s => Sent f (cs "Server: " ++ (t ++ cs "\r\n")) w s y fun _ s => y = (.ok .none, s))) ∧ (¬b = true → y = (.ok .none, s))
theorem software_iff {o k w s y} : Software o k w s y ↔ y = software o k w s := by
  unfold Software software; simp only [bind_run, ite_run]
  exact readP_iff fun _ _ => truth_iff fun _ _ => if_iff (readP_iff fun _ _ => in_iff fun _ _ => if_iff Iff.rfl (readP_iff fun _ _ => readP_iff fun _ _ => pctB_iff fun _ _ => sent_iff fun _ _ => Iff.rfl)) Iff.rfl
def preambleM (a : V × Kinds) : M V := do
  let (o, k) := a
  if (← truthM (← readP o "origin_server")) = true then do
    if (← truthM (← meth o "client_is_modern")) = true then do
      let f ← readP o "_write"; let v ← strB (← readP o "http_version"); let u ← strB (← readP o "status")
      let _ ← sent f (cs "HTTP/" ++ (v ++ (cs " " ++ (u ++ cs "\r\n"))))
      if (← inM (st "Date") (← readP o "headers")) = true then software o k
      else do let f ← readP o "_write"; let d ← text (← call "format_date_time" [← call "time.time"]); let _ ← sent f (cs "Date: " ++ (d ++ cs "\r\n")); software o k
    else return .none
  else do let f ← readP o "_write"; let t ← pctB k (← readP o "status"); let _ ← sent f (cs "Status: " ++ (t ++ cs "\r\n")); return .none
def PreambleAt (a : V × Kinds) (w : World) (s : S) (y : R V) : Prop := let o := a.1; let k := a.2
  ReadP o "origin_server" w s y fun v s => Truth v w s y fun b s => (b = true → Meth o "client_is_modern" [] w s y fun v s => Truth v w s y fun b s => (b = true → ReadP o "_write" w s y fun f s => ReadP o "http_version" w s y fun v s => StrB v w s y fun v s => ReadP o "status" w s y fun u s =>
    StrB u w s y fun u s => Sent f (cs "HTTP/" ++ (v ++ (cs " " ++ (u ++ cs "\r\n")))) w s y fun _ s => ReadP o "headers" w s y fun h s => InAt (.str (cs "Date")) h w s y fun b s => (b = true → Software o k w s y) ∧
      (¬b = true → ReadP o "_write" w s y fun f s => On (w.ask "time.time" [] s) y fun t s => On (w.ask "format_date_time" [t] s) y fun d s => IsText d s y fun d => Sent f (cs "Date: " ++ (d ++ cs "\r\n")) w s y fun _ s => Software o k w s y)) ∧ (¬b = true → y = (.ok .none, s))) ∧
  (¬b = true → ReadP o "_write" w s y fun f s => ReadP o "status" w s y fun v s => PctB k v w s y fun t s => Sent f (cs "Status: " ++ (t ++ cs "\r\n")) w s y fun _ s => y = (.ok .none, s))
theorem preamble_iff {a w s y} : PreambleAt a w s y ↔ y = preambleM a w s := by
  obtain ⟨o, k⟩ := a
  unfold PreambleAt preambleM; dsimp only; simp only [bind_run, ite_run]
  exact readP_iff fun _ _ => truth_iff fun _ _ => if_iff (meth_iff fun _ _ => truth_iff fun _ _ => if_iff (readP_iff fun _ _ => readP_iff fun _ _ => strB_iff fun _ _ => readP_iff fun _ _ => strB_iff fun _ _ => sent_iff fun _ _ => readP_iff fun _ _ => in_iff fun _ _ =>
    if_iff software_iff (readP_iff fun _ _ => on_iff fun _ _ => on_iff fun _ _ => isText_iff fun _ => sent_iff fun _ _ => software_iff)) Iff.rfl) (readP_iff fun _ _ => readP_iff fun _ _ => pctB_iff fun _ _ => sent_iff fun _ _ => Iff.rfl)

/-! ### _needs_transcode (:30-32) and IISCGIHandler.__init__ (:567-576) -/
def requestNames : List String := ["SCRIPT_NAME", "PATH_INFO", "QUERY_STRING", "REQUEST_METHOD", "AUTH_TYPE", "CONTENT_TYPE", "CONTENT_LENGTH", "HTTPS", "REMOTE_USER", "REMOTE_IDENT"]
def needsN : Nat → T → Bool
  | 0, _ => false
  | n + 1, k => requestNames.any (fun m => decide (k = cs m)) || decide (cs "HTTP_" <+: k) || decide (cs "SSL_" <+: k) || (decide (cs "REDIRECT_" <+: k) && needsN n (k.drop 9))
def needsM (k : T) : M V := return .bool (needsN (k.length + 1) k)
/-- The names that need it: one of the ten, one with HTTP_ or SSL_ in front, and REDIRECT_ in front of such a name -/
inductive Needs : T → Prop
  | name {m} : m ∈ ["SCRIPT_NAME", "PATH_INFO", "QUERY_STRING", "REQUEST_METHOD", "AUTH_TYPE", "CONTENT_TYPE", "CONTENT_LENGTH", "HTTPS", "REMOTE_USER", "REMOTE_IDENT"] → Needs (cs m)
  | http (t) : Needs (cs "HTTP_" ++ t)
  | ssl (t) : Needs (cs "SSL_" ++ t)
  | redirect {t} : Needs t → Needs (cs "REDIRECT_" ++ t)
def NeedsAt (k : T) (_ : World) (s : S) (y : R V) : Prop := (Needs k → y = (.ok (.bool true), s)) ∧ (¬Needs k → y = (.ok (.bool false), s))
theorem needsN_iff : ∀ {n k}, k.length < n → (needsN n k = true ↔ Needs k) := by
  intro n; induction n with
  | zero => intro k h; omega
  | succ n ih =>
    intro k h; unfold needsN; simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true]
    constructor
    · rintro (((⟨m, hm, e⟩ | ⟨t, e⟩) | ⟨t, e⟩) | ⟨⟨t, e⟩, g⟩)
      · exact e ▸ .name hm
      · exact e ▸ .http t
      · exact e ▸ .ssl t
      · subst e; refine .redirect ((ih ?_).1 g); rw [List.length_append, show (cs "REDIRECT_").length = 9 from rfl] at h; omega
    · intro g; cases g with
      | name hm => exact .inl (.inl (.inl ⟨_, hm, rfl⟩))
      | http t => exact .inl (.inl (.inr ⟨t, rfl⟩))
      | ssl t => exact .inl (.inr ⟨t, rfl⟩)
      | redirect g => refine .inr ⟨⟨_, rfl⟩, ?_⟩; rw [show ∀ t : T, (cs "REDIRECT_" ++ t).drop 9 = t from fun t => rfl]; refine (ih ?_).2 g
                      rw [List.length_append, show (cs "REDIRECT_").length = 9 from rfl] at h; omega
theorem needs_iff {k w s y} : NeedsAt k w s y ↔ y = needsM k w s := by
  unfold NeedsAt needsM; rw [← needsN_iff (Nat.lt_succ_self k.length)]
  show _ ↔ y = (.ok (.bool (needsN (k.length + 1) k)), s); cases needsN (k.length + 1) k <;> simp
def iisInit (o : V) : M V := do
  let go : V → M V := fun v => do
    let i ← readP (← readP (cls "sys") "stdin") "buffer"; let u ← readP (← readP (cls "sys") "stdout") "buffer"; let e ← readP (cls "sys") "stderr"
    let _ ← call "BaseCGIHandler.__init__" [o, i, u, e, v] (kws [("multithread", .bool false), ("multiprocess", .bool true)]); return .none
  let v ← call "read_environ"; let p ← text (← meth v "get" [st "PATH_INFO", st ""]); let c ← text (← meth v "get" [st "SCRIPT_NAME", st ""])
  if c ++ cs "/" <+: p ++ cs "/" then do let _ ← setAt v "PATH_INFO" (.str (p.drop c.length)); go v else go v
/-- r is what stands behind the script's own path. -/
def IisInitAt (o : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "read_environ" [] s) y fun v s =>
  let Go : S → Prop := fun s => ReadP (.meth (cs "sys")) "stdin" w s y fun i s => ReadP i "buffer" w s y fun i s => ReadP (.meth (cs "sys")) "stdout" w s y fun u s => ReadP u "buffer" w s y fun u s => ReadP (.meth (cs "sys")) "stderr" w s y fun e s =>
    On (w.ask "BaseCGIHandler.__init__" [o, i, u, e, v] s [(cs "multithread", .bool false), (cs "multiprocess", .bool true)]) y fun _ s => y = (.ok .none, s)
  Meth v "get" [.str (cs "PATH_INFO"), .str []] w s y fun p s => IsText p s y fun p => Meth v "get" [.str (cs "SCRIPT_NAME"), .str []] w s y fun c s => IsText c s y fun c =>
    (c ++ cs "/" <+: p ++ cs "/" → SetAt v "PATH_INFO" (.str (p.drop c.length)) w s y Go) ∧ (¬c ++ cs "/" <+: p ++ cs "/" → Go s)
theorem iisInit_iff {o w s y} : IisInitAt o w s y ↔ y = iisInit o w s := by
  unfold IisInitAt iisInit; simp only [bind_run, ite_run]
  refine on_iff fun _ _ => meth_iff fun _ _ => isText_iff fun _ => meth_iff fun _ _ => isText_iff fun _ => if_iff (setAt_iff fun _ _ => ?_) ?_ <;>
    exact readP_iff fun _ _ => readP_iff fun _ _ => readP_iff fun _ _ => readP_iff fun _ _ => readP_iff fun _ _ => on_iff fun _ _ => Iff.rfl

/-! ### finish_response (:174-197) -/
/-- What is left of the result: the members of a list, a tuple or a text, or an iterator -/
abbrev Left := List V ⊕ V
def iterLeft (v : V) : M Left := match itemsU v with | some l => return .inl l | none => if plain v = true then raise (iterX v) else do return .inr (← call "iter" [v])
def IterLeft {β : Type} (v : V) (w : World) (s : S) (y : R β) (K : Left → S → Prop) : Prop := (∀ l, itemsU v = some l → K (.inl l) s) ∧ (itemsU v = none → (plain v = true → y = (.error (iterX v), s)) ∧ (¬plain v = true → On (w.ask "iter" [v] s) y fun i s => K (.inr i) s))
theorem iterLeft_iff {β : Type} {v w s} {y : R β} {K} {k : Left → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : IterLeft v w s y K ↔ y = Then (iterLeft v w s) k := by
  unfold IterLeft iterLeft; rw [opt_two]; cases itemsU v with
  | some l => exact h _ _
  | none => dsimp only; rw [ite_run, then_ite, bind_run, then_then]; exact if_iff Iff.rfl (on_iff fun _ _ => h _ _)
def finished (o : V) : M (Option Left) := do let _ ← meth o "finish_content"; return none
def wrote (o v : V) (l : Left) : M (Option Left) := do let _ ← meth o "write" [v]; return some l
def bodyStep (o : V) : Option Left → M (Option Left)
  | none => do
    let go : M (Option Left) := do return some (← iterLeft (← readP o "result"))
    if (← truthM (← meth o "result_is_file")) = true then do if (← truthM (← meth o "sendfile")) = true then return none else go else go
  | some (.inl []) => finished o
  | some (.inl (v :: l)) => wrote o v (.inl l)
  | some (.inr i) => do match ← tryE (call "next" [i]) ["StopIteration"] with | .inl _ => finished o | .inr v => wrote o v (.inr i)
def Finished (o : V) (w : World) (s : S) (x : R (Option Left)) : Prop := Meth o "finish_content" [] w s x fun _ s => x = (.ok none, s)
def Wrote (o v : V) (l : Left) (w : World) (s : S) (x : R (Option Left)) : Prop := Meth o "write" [v] w s x fun _ s => x = (.ok (some l), s)
/-- A turn inside of the try -/
def BodyAt (o : V) (a : Option Left) (w : World) (s : S) (x : R (Option Left)) : Prop :=
  (a = none → let Go : S → Prop := fun s => ReadP o "result" w s x fun v s => IterLeft v w s x fun l s => x = (.ok (some l), s)
    Meth o "result_is_file" [] w s x fun v s => Truth v w s x fun b s => (b = true → Meth o "sendfile" [] w s x fun v s => Truth v w s x fun b s => (b = true → x = (.ok none, s)) ∧ (¬b = true → Go s)) ∧ (¬b = true → Go s)) ∧
  (a = some (.inl []) → Finished o w s x) ∧ (∀ v l, a = some (.inl (v :: l)) → Wrote o v (.inl l) w s x) ∧
  ∀ i, a = some (.inr i) → Or (w.ask "next" [i] s) ["StopIteration"] x (fun _ s => Finished o w s x) fun v s => Wrote o v (.inr i) w s x
theorem finished_iff {o w s x} : Finished o w s x ↔ x = finished o w s := by unfold Finished finished; rw [bind_run]; exact meth_iff fun _ _ => Iff.rfl
theorem wrote_iff {o v l w s x} : Wrote o v l w s x ↔ x = wrote o v l w s := by unfold Wrote wrote; rw [bind_run]; exact meth_iff fun _ _ => Iff.rfl
theorem body_iff {o a w s x} : BodyAt o a w s x ↔ x = bodyStep o a w s := by
  unfold BodyAt; rcases a with _ | ⟨_ | ⟨v, l⟩⟩ | i
  · refine Iff.trans ⟨fun g => g.1 rfl, fun g => ⟨fun _ => g, fun e => (by cases e), fun _ _ e => (by cases e), fun _ e => by cases e⟩⟩ ?_
    unfold bodyStep; simp only [bind_run, ite_run]
    refine meth_iff fun _ _ => truth_iff fun _ _ => if_iff (meth_iff fun _ _ => truth_iff fun _ _ => if_iff Iff.rfl ?_) ?_ <;> exact readP_iff fun _ _ => iterLeft_iff fun _ _ => Iff.rfl
  · exact Iff.trans ⟨fun g => g.2.1 rfl, fun g => ⟨fun e => (by cases e), fun _ => g, fun _ _ e => (by cases e), fun _ e => by cases e⟩⟩ finished_iff
  · exact Iff.trans ⟨fun g => g.2.2.1 v l rfl, fun g => ⟨fun e => (by cases e), fun e => (by cases e), fun _ _ e => (by cases e; exact g), fun _ e => by cases e⟩⟩ wrote_iff
  · refine Iff.trans ⟨fun g => g.2.2.2 i rfl, fun g => ⟨fun e => (by cases e), fun e => (by cases e), fun _ _ e => (by cases e), fun _ e => by cases e; exact g⟩⟩ ?_
    unfold bodyStep; dsimp only; rw [bind_run, tryE_run]; exact or_iff (fun _ _ => finished_iff) fun _ _ => wrote_iff
/-- The `except:` with its `raise`, and the `else:` -/
def finishStep (o : V) (a : Option Left) : M (Option Left ⊕ V) := do
  match ← tryE (bodyStep o a) ["BaseException"] with
  | .inr (some l) => return .inl (some l)
  | .inr none => do let _ ← meth o "close"; return .inr .none
  | .inl e => if (← closes (← readP o "result")) = true then do let _ ← shutM (← readP o "result"); raise e else raise e
def FinishAt (o : V) (w : World) (a : Option Left) (s : S) (y : R (Option Left ⊕ V)) : Prop := Attempt (BodyAt o a w s) ["BaseException"] y
  (fun e s => ReadP o "result" w s y fun v s => Closes v w s y fun b s => (b = true → ReadP o "result" w s y fun v s => Shut v w s y fun _ s => y = (.error e, s)) ∧ (¬b = true → y = (.error e, s)))
  fun l s => (∀ a, l = some a → y = (.ok (.inl (some a)), s)) ∧ (l = none → Meth o "close" [] w s y fun _ s => y = (.ok (.inr .none), s))
theorem finishStep_iff {o w a s y} : FinishAt o w a s y ↔ y = finishStep o a w s := by
  unfold FinishAt finishStep; rw [bind_run, tryE_run]; refine attempt_iff (fun _ => body_iff) (fun _ _ => ?_) fun l _ => ?_
  · dsimp only; simp only [bind_run, ite_run]; exact readP_iff fun _ _ => closes_iff fun _ _ => if_iff (readP_iff fun _ _ => shut_iff fun _ _ => Iff.rfl) Iff.rfl
  · rw [opt_two]; cases l with | some a => exact Iff.rfl | none => dsimp only; rw [bind_run]; exact meth_iff fun _ _ => Iff.rfl
def finishResponse (o : V) (n : Nat) : World → S → Option (R V) := loopM (finishStep o) n none

/-! ### SimpleHandler._write (:474-482) -/
/-- `t[r:]` for bytes t -/
def sliceX : X := typeX (cs "slice indices must be integers or have an __index__ method")
def restOf (t : T) (r : V) : M T := if r = .none then return t else match numOf r with | some i => return t.drop (if i < 0 then i + t.length else i).toNat | none => raise sliceX
def RestOf {β : Type} (t : T) (r : V) (s : S) (y : R β) (K : T → Prop) : Prop := (r = .none → K t) ∧ (¬r = .none → (∀ i, numOf r = some i → (i < 0 → K (t.drop (i + t.length).toNat)) ∧ (¬i < 0 → K (t.drop i.toNat))) ∧
  (numOf r = none → y = (.error (typeX (cs "slice indices must be integers or have an __index__ method")), s)))
theorem restOf_iff {β : Type} {t r w s} {y : R β} {K} {k : T → S → R β} (h : ∀ t, K t ↔ y = k t s) : RestOf t r s y K ↔ y = Then (restOf t r w s) k := by
  unfold RestOf restOf; rw [ite_run, then_ite, opt_two]; refine if_iff (h _) ?_; cases numOf r with
  | none => exact Iff.rfl
  | some i => dsimp only; by_cases e : i < 0 <;> simp only [e, if_true, if_false, not_true, not_false_iff, true_imp_iff, false_imp_iff, and_true, true_and] <;> exact h _
def ints : Plat := fun _ => none
def partMsg : V := st "SimpleHandler.stdout.write() should not do partial writes"
/-- The state is the data that were written last, and what write() gave for them. -/
def outStep (a : V × T) : Option (T × V) → M (Option (T × V) ⊕ V)
  | none => do
    let r ← meth (← readP a.1 "stdout") "write" [bytesV a.2]
    if r = .none then return .inr .none
    else if (← eqP ints r (.int a.2.length)) = true then return .inr .none
    else do let _ ← call "import" [st "warnings"]; let _ ← call "warn" [partMsg, cls "DeprecationWarning"]; return .inl (some (a.2, r))
  | some (t, r) => do
    let t ← restOf t r
    if t = [] then return .inr .none else do let r ← meth (← readP a.1 "stdout") "write" [bytesV t]; return .inl (some (t, r))
def OutAt (a : V × T) (w : World) (x : Option (T × V)) (s : S) (y : R (Option (T × V) ⊕ V)) : Prop :=
  (x = none → ReadP a.1 "stdout" w s y fun f s => Meth f "write" [bytesV a.2] w s y fun r s => (r = .none → y = (.ok (.inr .none), s)) ∧ (¬r = .none → EqP ints r (.int a.2.length) w s y fun b s => (b = true → y = (.ok (.inr .none), s)) ∧
    (¬b = true → On (w.ask "import" [.str (cs "warnings")] s) y fun _ s => On (w.ask "warn" [.str (cs "SimpleHandler.stdout.write() should not do partial writes"), .meth (cs "DeprecationWarning")] s) y fun _ s => y = (.ok (.inl (some (a.2, r))), s)))) ∧
  ∀ t r, x = some (t, r) → RestOf t r s y fun t => (t = [] → y = (.ok (.inr .none), s)) ∧ (¬t = [] → ReadP a.1 "stdout" w s y fun f s => Meth f "write" [bytesV t] w s y fun r s => y = (.ok (.inl (some (t, r))), s))
theorem outStep_iff {a w x s y} : OutAt a w x s y ↔ y = outStep a x w s := by
  unfold OutAt; rcases x with _ | ⟨t, r⟩
  · refine Iff.trans ⟨fun g => g.1 rfl, fun g => ⟨fun _ => g, fun _ _ e => by cases e⟩⟩ ?_
    unfold outStep; simp only [bind_run, ite_run]; exact readP_iff fun _ _ => meth_iff fun _ _ => if_iff Iff.rfl (eqP_iff fun _ _ => if_iff Iff.rfl (on_iff fun _ _ => on_iff fun _ _ => Iff.rfl))
  · refine Iff.trans ⟨fun g => g.2 t r rfl, fun g => ⟨fun e => (by cases e), fun _ _ e => by cases e; exact g⟩⟩ ?_
    unfold outStep; simp only [bind_run, ite_run]; exact restOf_iff fun _ => if_iff Iff.rfl (readP_iff fun _ _ => meth_iff fun _ _ => Iff.rfl)
def simpleWrite (a : V × T) (n : Nat) : World → S → Option (R V) := loopM (outStep a) n none
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh
