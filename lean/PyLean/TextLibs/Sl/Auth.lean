import PyLean.TextLibs.Sl.Cmds

/-! Lib/smtplib.py: auth with its mechanisms, login and starttls (:623-807) -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-! ### auth -/
def upperT (t : T) : T := match UnicodeObj.unicodeUpper t with | .ok r => r | .error _ => t
def upperM (v : V) : M V := textOr v (fun t => return .str (upperT t)) (meth v "upper")
def Upper {β : Type} (v : V) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop := TextOr v (fun t => K (.str (upperT t)) s) (Meth v "upper" [] w s y K)
theorem upper_iff {β : Type} {v w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : Upper v w s y K ↔ y = Then (upperM v w s) k := textOr_then (fun _ => h _ _) (meth_iff h)
/-- `v.encode('ascii')` -/
def encA (v : V) : M V := textOr v (fun t => do let b ← asciiM t; return bytesV b) (meth v "encode" [st "ascii"])
def EncA {β : Type} (v : V) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop := TextOr v (fun t => Ascii t s y fun b => K (bytesV b) s) (Meth v "encode" [.str (cs "ascii")] w s y K)
theorem encA_iff {β : Type} {v w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : EncA v w s y K ↔ y = Then (encA v w s) k :=
  textOr_then (fun _ => by simp only [bind_run, then_then, pure_run, then_ok]; exact ascii_iff fun _ => h _ _) (meth_iff h)
/-- `encode_base64(b, eol='')`, email.base64mime.body_encode -/
def b64 (b : V) : M V := call "encode_base64" [b] [(cs "eol", st "")]
/-- `self._auth_challenge_count += 1` -/
def incX (v : V) : X := typeX (cs "unsupported operand type(s) for +=: '" ++ (typeName v ++ cs "' and 'int'"))
def incM (v : V) : M V := match numOf v with | some i => return .int (i + 1) | none => match v with | .str _ => raise (typeX (cs "can only concatenate str (not \"int\") to str")) | v => if plain v = true then raise (incX v) else call "+=" [v, .int 1]
def Inc {β : Type} (v : V) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop := (∀ i, numOf v = some i → K (.int (i + 1)) s) ∧ (numOf v = none → TextOr v (fun _ => y = (.error (typeX (cs "can only concatenate str (not \"int\") to str")), s))
  ((plain v = true → y = (.error (incX v), s)) ∧ (¬plain v = true → On (w.ask "+=" [v, .int 1] s) y K)))
theorem inc_iff {β : Type} {v w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : Inc v w s y K ↔ y = Then (incM v w s) k := by
  unfold Inc incM
  cases numOf v with
  | some i => exact ⟨fun l => (h _ _).1 (l.1 _ rfl), fun l => ⟨fun _ q => (by cases q; exact (h _ _).2 l), fun q => by cases q⟩⟩
  | none =>
    refine Iff.trans ⟨fun l => l.2 rfl, fun l => ⟨fun _ q => (by cases q), fun _ => l⟩⟩ ?_
    refine (textOr_then (a := fun _ => (raise (typeX (cs "can only concatenate str (not \"int\") to str")) : M V)) (b := if plain v = true then raise (incX v) else call "+=" [v, .int 1]) (k := k) (w := w) (fun _ => Iff.rfl) ?_).trans ?_
    · rw [ite_run, then_ite]; exact if_iff Iff.rfl (on_iff h)
    · unfold textOr; cases v <;> rfl
abbrev AuthArgs := V × V × V × Option V
def loopX (r : T) : X := smtpX "SMTPException" (cs "Server AUTH mechanism infinite loop. Last response: " ++ r)
/-- The first command: with the answer of authobject() behind the mechanism, or without -/
def authFirst (a : AuthArgs) : M (Int × V) := do
  let (o, mech, obj, iro) := a
  let mech ← upperM mech
  let ir ← (do if (← truthM (dflt iro (.bool true))) = true then callV obj [] else return .none : M V)
  if ir ≠ .none then do
    let r ← b64 (← encA ir)
    let p ← readP o "docmd"; let x ← plusM (← plusM mech (st " ")) r
    let (c, m) ← replyM (← callV p [st "AUTH", x]); let _ ← setV o "_auth_challenge_count" (.int 1); return (c, m)
  else do let (c, m) ← replyM (← meth o "docmd" [st "AUTH", mech]); let _ ← setV o "_auth_challenge_count" (.int 0); return (c, m)
def AuthFirst (a : AuthArgs) (w : World) (s : S) (y : R (Int × V)) : Prop := ∀ iro, Arg a.2.2.2 (.bool true) iro → Upper a.2.1 w s y fun mech s => Truth iro w s y fun b s =>
  let Go : V → S → Prop := fun ir s => (ir ≠ .none → EncA ir w s y fun e s => On (w.ask "encode_base64" [e] s [(cs "eol", .str (cs ""))]) y fun r s => ReadP a.1 "docmd" w s y fun p s => Plus mech (.str (cs " ")) w s y fun x s => Plus x r w s y fun x s =>
      Called p [.str (cs "AUTH"), x] [] w s y fun r s => Reply r s y fun c m => Put a.1 "_auth_challenge_count" (.int 1) w s y fun s => y = (.ok (c, m), s)) ∧
    (¬ir ≠ .none → Meth a.1 "docmd" [.str (cs "AUTH"), mech] w s y fun r s => Reply r s y fun c m => Put a.1 "_auth_challenge_count" (.int 0) w s y fun s => y = (.ok (c, m), s))
  (b = true → Called a.2.2.1 [] [] w s y Go) ∧ (¬b = true → Go .none s)
theorem authFirst_iff {a w s y} : AuthFirst a w s y ↔ y = authFirst a w s := by
  unfold AuthFirst authFirst b64; rw [one_iff fun _ => arg_iff]; simp only [bind_run]
  refine upper_iff fun _ _ => ?_
  sl0
  refine truth_iff fun _ _ => if_iff (called_iff fun _ _ => ?_) ?_
  all_goals (refine if_iff ?_ (by sl); refine encA_iff fun _ _ => ?_; sl)
/-- One turn: with a code that is not 334 the end, else the answer of authobject to the challenge is sent. -/
def authStep (o obj : V) (r : Int × V) : M ((Int × V) ⊕ V) := do
  if r.1 = 334 then do
    let n ← incM (← readP o "_auth_challenge_count"); let _ ← setV o "_auth_challenge_count" n
    let ch ← call "base64.decodebytes" [r.2]
    let x ← b64 (← encA (← callV obj [ch]))
    let (c, m) ← replyM (← meth o "docmd" [x])
    if (← overM (← readP o "_auth_challenge_count") 5) = true then do let t ← text (← call "repr" [pair c m]); raise (loopX t) else return .inl (c, m)
  else if r.1 = 235 ∨ r.1 = 503 then return .inr (pair r.1 r.2) else raiseC "SMTPAuthenticationError" [.int r.1, r.2]
def AuthStep (o obj : V) (w : World) (r : Int × V) (s : S) (y : R ((Int × V) ⊕ V)) : Prop := (r.1 = 334 → ReadP o "_auth_challenge_count" w s y fun n s => Inc n w s y fun n s => Put o "_auth_challenge_count" n w s y fun s =>
    On (w.ask "base64.decodebytes" [r.2] s) y fun ch s => Called obj [ch] [] w s y fun a s => EncA a w s y fun e s => On (w.ask "encode_base64" [e] s [(cs "eol", .str (cs ""))]) y fun x s => Meth o "docmd" [x] w s y fun v s => Reply v s y fun c m =>
    ReadP o "_auth_challenge_count" w s y fun n s => Over n 5 w s y fun b s => (b = true → On (w.ask "repr" [V.list [.int c, m]] s) y fun t s => IsText t s y fun t => y = (.error (smtpX "SMTPException" (cs "Server AUTH mechanism infinite loop. Last response: " ++ t)), s)) ∧ (¬b = true → y = (.ok (.inl (c, m)), s))) ∧
  (¬r.1 = 334 → (r.1 = 235 ∨ r.1 = 503 → y = (.ok (.inr (V.list [.int r.1, r.2])), s)) ∧ (¬(r.1 = 235 ∨ r.1 = 503) → RaiseC "SMTPAuthenticationError" [.int r.1, r.2] w s y))
theorem authStep_iff {o j} (w r s y) : AuthStep o j w r s y ↔ y = authStep o j r w s := by
  unfold AuthStep authStep b64 loopX; sl
  refine inc_iff fun _ _ => ?_; sl
  refine encA_iff fun _ _ => ?_; sl
/-- What the method gives, with n turns at most -/
def authRun (n : Nat) (a : AuthArgs) : World → S → Option (R V) := fun w s => match authFirst a w s with | (.error e, s) => some (.error e, s) | (.ok r, s) => loopM (authStep a.1 a.2.2.1) n r w s
def AuthLaw (p : Nat → AuthArgs → World → S → Option (R V)) : Prop := ∀ a w s, ∀ f, AuthFirst a w s f → (∀ e s', f = (.error e, s') → ∀ n, p n a w s = some (.error e, s')) ∧ ∀ r s', f = (.ok r, s') → ∀ y,
  (∀ n, p n a w s = some y → Runs (AuthStep a.1 a.2.2.1 w) r s' y) ∧ (Runs (AuthStep a.1 a.2.2.1 w) r s' y → ∃ n, p n a w s = some y)
theorem auth_law : AuthLaw authRun := by
  intro a w s f hf; rw [authFirst_iff] at hf
  refine ⟨fun e s' q n => ?_, fun r s' q y => ?_⟩
  · unfold authRun; rw [← hf, q]
  · unfold authRun; rw [← hf, q]; exact loop_from (fun w r s y => authStep_iff w r s y) r w s' y

/-! ### The mechanisms -/
def cramM (a : V × Option V) : M V := do
  let ch := dflt a.2 .none
  if ch = .none then return .none
  else do
    if (← truthM (← modGlobal "_have_cram_md5_support")) = false then raise (smtpX "SMTPException" (cs "CRAM-MD5 is not supported"))
    else do
      let p ← encA (← readP a.1 "password")
      let h ← call "hmac.HMAC" [p, ch, st "md5"]
      let u ← fmtM (← readP a.1 "user"); let d ← fmtM (← meth h "hexdigest")
      return .str (u ++ 32 :: d)
def CramAt (a : V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ ch, Arg a.2 .none ch → (ch = .none → y = (.ok .none, s)) ∧ (¬ch = .none → ModGlobal "_have_cram_md5_support" s fun h => Truth h w s y fun b s =>
  (b = false → y = (.error (smtpX "SMTPException" (cs "CRAM-MD5 is not supported")), s)) ∧ (¬b = false → ReadP a.1 "password" w s y fun p s => EncA p w s y fun p s => On (w.ask "hmac.HMAC" [p, ch, .str (cs "md5")] s) y fun h s =>
    ReadP a.1 "user" w s y fun u s => Fmt u w s y fun u s => Meth h "hexdigest" [] w s y fun d s => Fmt d w s y fun d s => y = (.ok (.str (u ++ 32 :: d)), s)))
theorem cram_iff {a w s y} : CramAt a w s y ↔ y = cramM a w s := by
  unfold CramAt cramM; rw [one_iff fun _ => arg_iff]; sl
  refine modGlobal_iff fun _ => ?_; sl
  refine encA_iff fun _ _ => ?_; sl
/-- The challenge is not looked at. self.password is read behind str() of self.user: the compiler makes `'...' % (a, b)` so. -/
def plainM (a : V × Option V) : M V := do let u ← strM (← readP a.1 "user"); let p ← strM (← readP a.1 "password"); return .str (0 :: (u ++ 0 :: p))
def PlainAt (a : V × Option V) (w : World) (s : S) (y : R V) : Prop := ReadP a.1 "user" w s y fun u s => Str u w s y fun u s => ReadP a.1 "password" w s y fun p s => Str p w s y fun p s => y = (.ok (.str (0 :: (u ++ 0 :: p))), s)
theorem plain_iff {a w s y} : PlainAt a w s y ↔ y = plainM a w s := by unfold PlainAt plainM; sl
/-- `v < n` of a number; None and a text are a TypeError; an object is asked. -/
def underX (v : V) : X := typeX (cs "'<' not supported between instances of '" ++ (typeName v ++ cs "' and 'int'"))
def underM (v : V) (n : Int) : M Bool := match numOf v with | some i => return decide (i < n) | none => if plain v = true then raise (underX v) else do truthM (← call "<" [v, .int n])
def Under {β : Type} (v : V) (n : Int) (w : World) (s : S) (y : R β) (K : Bool → S → Prop) : Prop := (∀ i, numOf v = some i → (i < n → K true s) ∧ (¬i < n → K false s)) ∧
  (numOf v = none → (plain v = true → y = (.error (underX v), s)) ∧ (¬plain v = true → On (w.ask "<" [v, .int n] s) y fun b s => Truth b w s y K))
theorem under_iff {β : Type} {v n w s} {y : R β} {K} {k : Bool → S → R β} (h : ∀ b s, K b s ↔ y = k b s) : Under v n w s y K ↔ y = Then (underM v n w s) k := by
  unfold Under underM
  cases numOf v with
  | some i => exact Iff.trans ⟨fun l => l.1 i rfl, fun l => ⟨fun _ q => (by cases q; exact l), fun q => by cases q⟩⟩ (dec_iff h)
  | none =>
    refine Iff.trans ⟨fun l => l.2 rfl, fun l => ⟨fun _ q => (by cases q), fun _ => l⟩⟩ ?_
    dsimp only; rw [ite_run, then_ite, bind_run, then_then]; exact if_iff Iff.rfl (on_iff fun _ _ => truth_iff h)
def loginM (a : V × Option V) : M V := do
  if dflt a.2 .none = .none then readP a.1 "user" else do if (← underM (← readP a.1 "_auth_challenge_count") 2) = true then readP a.1 "user" else readP a.1 "password"
theorem readP_last {o n w s} {y : R V} : (ReadP o n w s y fun v s => y = (.ok v, s)) ↔ y = readP o n w s := (readP_iff (k := fun v s => (.ok v, s)) fun _ _ => Iff.rfl).trans (by rw [then_pure])
def LoginNameAt (a : V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ ch, Arg a.2 .none ch → (ch = .none → ReadP a.1 "user" w s y fun v s => y = (.ok v, s)) ∧ (¬ch = .none → ReadP a.1 "_auth_challenge_count" w s y fun n s => Under n 2 w s y fun b s =>
  (b = true → ReadP a.1 "user" w s y fun v s => y = (.ok v, s)) ∧ (¬b = true → ReadP a.1 "password" w s y fun v s => y = (.ok v, s)))
theorem loginName_iff {a w s y} : LoginNameAt a w s y ↔ y = loginM a w s := by
  unfold LoginNameAt loginM; rw [one_iff fun _ => arg_iff]; simp only [ite_run, bind_run]
  exact if_iff readP_last (readP_iff fun _ _ => under_iff fun _ _ => if_iff readP_last readP_last)

/-! ### login -/
/-- `d[k]`: None, a bool and an int have no members; of a text it is the character at the place k, for a k that is no object; an object d is asked. -/
def itemGet (d k : V) : M V := textOr d (fun t => if isObj k = true then raise badShape else textAt t k (kindName k)) (if plain d = true then raise (typeX (cs "'" ++ (typeName d ++ cs "' object is not subscriptable"))) else call "[]" [d, k])
def ItemGet {β : Type} (d k : V) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop := TextOr d (fun t => (isObj k = true → y = (.error badShape, s)) ∧ (¬isObj k = true → TextAt t k (kindName k) s y fun v => K v s))
  ((plain d = true → y = (.error (typeX (cs "'" ++ (typeName d ++ cs "' object is not subscriptable"))), s)) ∧ (¬plain d = true → On (w.ask "[]" [d, k] s) y K))
theorem itemGet_iff {β : Type} {d a w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : ItemGet d a w s y K ↔ y = Then (itemGet d a w s) k := by
  exact textOr_then (fun _ => by rw [ite_run, then_ite]; exact if_iff Iff.rfl (textAt_iff fun _ => h _ _)) (by rw [ite_run, then_ite]; exact if_iff Iff.rfl (on_iff h))
/-- The mechanisms by their names, each with its method -/
def mechs (cram : Bool) : List (T × String) := (if cram = true then [(cs "CRAM-MD5", "auth_cram_md5")] else []) ++ [(cs "PLAIN", "auth_plain"), (cs "LOGIN", "auth_login")]
/-- last: the last SMTPAuthenticationError; without one the name has no value at the end. -/
def tryAll (o iro : V) : Option X → List (T × String) → M V
  | last, [] => match last with | some e => raise e | none => raise (unboundX "last_exception")
  | last, (n, f) :: l => do
    let r ← tryE (do
      let p ← readP o "auth"; let g ← readP o f
      let (c, m) ← replyM (← callV p [.str n, g] [(cs "initial_response_ok", iro)])
      return if c = 235 ∨ c = 503 then some (pair c m) else none) ["SMTPAuthenticationError"]
    match r with | .inl e => tryAll o iro (some e) l | .inr (some v) => return v | .inr none => tryAll o iro last l
def TryAll (o iro : V) (w : World) (y : R V) : Option X → List (T × String) → S → Prop
  | last, [], s => (∀ e, last = some e → y = (.error e, s)) ∧ (last = none → y = (.error (builtinX "UnboundLocalError" ["NameError"] (cs "cannot access local variable '" ++ (cs "last_exception" ++ cs "' where it is not associated with a value"))), s))
  | last, (n, f) :: l, s => Attempt (fun r : R (Option V) => ReadP o "auth" w s r fun p s => ReadP o f w s r fun g s => Called p [.str n, g] [(cs "initial_response_ok", iro)] w s r fun v s => Reply v s r fun c m => r = (.ok (if c = 235 ∨ c = 503 then some (V.list [.int c, m]) else none), s))
    ["SMTPAuthenticationError"] y (fun e s => TryAll o iro w y (some e) l s) fun v s => (∀ x, v = some x → y = (.ok x, s)) ∧ (v = none → TryAll o iro w y last l s)
theorem tryAll_iff {o i w y} : ∀ {l last s}, TryAll o i w y last l s ↔ y = tryAll o i last l w s
  | [], last, s => by
    unfold TryAll tryAll; cases last with
    | none => exact ⟨fun l => l.2 rfl, fun l => ⟨fun _ q => (by cases q), fun _ => l⟩⟩
    | some e => exact ⟨fun l => l.1 e rfl, fun l => ⟨fun _ q => (by cases q; exact l), fun q => by cases q⟩⟩
  | (n, f) :: l, last, s => by
    unfold TryAll tryAll; rw [bind_run, tryE_run]
    refine attempt_iff (fun r => by sl) (fun _ _ => tryAll_iff) fun v s => ?_
    cases v with
    | none => exact ⟨fun q => tryAll_iff.1 (q.2 rfl), fun q => ⟨fun _ h => (by cases h), fun _ => tryAll_iff.2 q⟩⟩
    | some x => exact ⟨fun q => q.1 x rfl, fun q => ⟨fun _ h => (by cases h; exact q), fun h => by cases h⟩⟩
def noAuthX : X := smtpX "SMTPNotSupportedError" (cs "SMTP AUTH extension not supported by server.")
def noMechX : X := smtpX "SMTPException" (cs "No suitable authentication method found.")
abbrev LoginArgs := V × V × V × Option V
def loginA (a : LoginArgs) : M V := do
  let (o, user, pw, iro) := a
  let _ ← meth o "ehlo_or_helo_if_needed"
  if (← truthM (← meth o "has_extn" [st "auth"])) = false then raise noAuthX
  else do
    let t ← text (← itemGet (← readP o "esmtp_features") (st "auth"))
    let cram ← truthM (← modGlobal "_have_cram_md5_support")
    let l := (mechs cram).filter fun p => p.1 ∈ Pdb.words t
    if l = [] then raise noMechX else do let _ ← setV o "user" user; let _ ← setV o "password" pw; tryAll o (dflt iro (.bool true)) none l
/-- The mechanisms that the words of the features name, in the order of the module, without CRAM-MD5 when hmac has no md5 -/
def LoginAt (a : LoginArgs) (w : World) (s : S) (y : R V) : Prop := ∀ iro, Arg a.2.2.2 (.bool true) iro → Meth a.1 "ehlo_or_helo_if_needed" [] w s y fun _ s => Meth a.1 "has_extn" [.str (cs "auth")] w s y fun h s => Truth h w s y fun b s =>
  (b = false → y = (.error (smtpX "SMTPNotSupportedError" (cs "SMTP AUTH extension not supported by server.")), s)) ∧ (¬b = false → ReadP a.1 "esmtp_features" w s y fun f s => ItemGet f (.str (cs "auth")) w s y fun t s => IsText t s y fun t =>
    ModGlobal "_have_cram_md5_support" s fun h => Truth h w s y fun cram s => ∀ ws, Pdb.Words t ws →
      let l := (if cram = true ∧ cs "CRAM-MD5" ∈ ws then [(cs "CRAM-MD5", "auth_cram_md5")] else []) ++ ((if cs "PLAIN" ∈ ws then [(cs "PLAIN", "auth_plain")] else []) ++ (if cs "LOGIN" ∈ ws then [(cs "LOGIN", "auth_login")] else []))
      (l = [] → y = (.error (smtpX "SMTPException" (cs "No suitable authentication method found.")), s)) ∧ (¬l = [] → Put a.1 "user" a.2.1 w s y fun s => Put a.1 "password" a.2.2.1 w s y fun s => TryAll a.1 iro w y none l s))
theorem mechs_eq {cram : Bool} {ws : List T} : (mechs cram).filter (fun p => p.1 ∈ ws) = (if cram = true ∧ cs "CRAM-MD5" ∈ ws then [(cs "CRAM-MD5", "auth_cram_md5")] else []) ++ ((if cs "PLAIN" ∈ ws then [(cs "PLAIN", "auth_plain")] else []) ++ (if cs "LOGIN" ∈ ws then [(cs "LOGIN", "auth_login")] else [])) := by
  unfold mechs; by_cases h1 : cs "CRAM-MD5" ∈ ws <;> by_cases h2 : cs "PLAIN" ∈ ws <;> by_cases h3 : cs "LOGIN" ∈ ws <;> cases cram <;> simp [List.filter, h1, h2, h3]
theorem login_iff {a w s y} : LoginAt a w s y ↔ y = loginA a w s := by
  unfold LoginAt loginA noAuthX noMechX; rw [one_iff fun _ => arg_iff]
  simp only [one_iff fun _ => (Pdb.words_iff.trans eq_comm), ← mechs_eq]; sl
  refine itemGet_iff fun _ _ => ?_; sl
  refine modGlobal_iff fun _ => ?_; sl
  exact tryAll_iff

/-! ### starttls -/
def tlsA (a : V × Option V) : M V := do
  let o := a.1
  let _ ← meth o "ehlo_or_helo_if_needed"
  if (← truthM (← meth o "has_extn" [st "starttls"])) = false then raise (smtpX "SMTPNotSupportedError" (cs "STARTTLS extension not supported by server."))
  else do
    let (c, m) ← replyM (← meth o "docmd" [st "STARTTLS"])
    if c = 220 then do
      if (← truthM (← modGlobal "_have_ssl")) = false then raise (builtinX "RuntimeError" [] (cs "No SSL support included in this Python"))
      else do
        let ctx ← (do if dflt a.2 .none = .none then call "ssl._create_stdlib_context" else return dflt a.2 .none : M V)
        let p ← readP ctx "wrap_socket"; let k ← readP o "sock"; let h ← readP o "_host"
        let v ← callV p [k] [(cs "server_hostname", h)]
        let _ ← setV o "sock" v; let _ ← setV o "file" .none; let _ ← setV o "helo_resp" .none; let _ ← setV o "ehlo_resp" .none
        let e ← newM 0 (.dict .nil); let _ ← setV o "esmtp_features" e; let _ ← setV o "does_esmtp" (.bool false)
        return pair c m
    else raiseC "SMTPResponseException" [.int c, m]
def TlsAt (a : V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ ctx, Arg a.2 .none ctx → Meth a.1 "ehlo_or_helo_if_needed" [] w s y fun _ s => Meth a.1 "has_extn" [.str (cs "starttls")] w s y fun h s => Truth h w s y fun b s =>
  (b = false → y = (.error (smtpX "SMTPNotSupportedError" (cs "STARTTLS extension not supported by server.")), s)) ∧ (¬b = false → Meth a.1 "docmd" [.str (cs "STARTTLS")] w s y fun r s => Reply r s y fun c m =>
    (c = 220 → ModGlobal "_have_ssl" s fun h => Truth h w s y fun b s => (b = false → y = (.error (builtinX "RuntimeError" [] (cs "No SSL support included in this Python")), s)) ∧ (¬b = false →
      let Go : V → S → Prop := fun ctx s => ReadP ctx "wrap_socket" w s y fun p s => ReadP a.1 "sock" w s y fun k s => ReadP a.1 "_host" w s y fun h s => Called p [k] [(cs "server_hostname", h)] w s y fun v s =>
        Put a.1 "sock" v w s y fun s => Put a.1 "file" .none w s y fun s => Put a.1 "helo_resp" .none w s y fun s => Put a.1 "ehlo_resp" .none w s y fun s => Put a.1 "esmtp_features" (newV s 0 (.dict .nil)) w s y fun s => Put a.1 "does_esmtp" (.bool false) w s y fun s => y = (.ok (V.list [.int c, m]), s)
      (ctx = .none → On (w.ask "ssl._create_stdlib_context" [] s) y Go) ∧ (¬ctx = .none → Go ctx s))) ∧ (¬c = 220 → RaiseC "SMTPResponseException" [.int c, m] w s y))
theorem tls_iff {a w s y} : TlsAt a w s y ↔ y = tlsA a w s := by
  unfold TlsAt tlsA; rw [one_iff fun _ => arg_iff]; sl
  refine modGlobal_iff fun _ => ?_; sl
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl
