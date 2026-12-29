import PyLean.TextLibs.Hs.Handler

/-! Lib/http/server.py: BaseHTTPRequestHandler.parse_request (:294-413) -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Hs

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-! ### Texts -/
/-- `t.rstrip('\r\n')` -/
def lineEnd (c : Nat) : Bool := decide (c = 13) || decide (c = 10)
def cutEnd (t : T) : T := (t.reverse.dropWhile lineEnd).reverse
/-- r is t without the \r and \n at its end. -/
def CutEnd (t r : T) : Prop := ∃ b, t = r ++ b ∧ (∀ c ∈ b, c = 13 ∨ c = 10) ∧ ∀ c, r.getLast? = some c → ¬(c = 13 ∨ c = 10)
theorem lineEnd_iff {c} : lineEnd c = true ↔ c = 13 ∨ c = 10 := by simp [lineEnd]
theorem cutEnd_iff {t r} : CutEnd t r ↔ r = cutEnd t := by
  constructor
  · rintro ⟨b, rfl, hb, hr⟩
    unfold cutEnd; rw [List.reverse_append, (split_at lineEnd (a := b.reverse) (fun c hc => lineEnd_iff.2 (hb c (List.mem_reverse.1 hc))) (fun c hc => by
      cases q : lineEnd c with
      | false => rfl
      | true => exact absurd (lineEnd_iff.1 q) (hr c (by rw [← List.head?_reverse]; exact hc)))).2, List.reverse_reverse]
  · rintro rfl
    obtain ⟨b, r, e, hb, hr⟩ := split_has lineEnd t.reverse
    unfold cutEnd; rw [e, (split_at _ hb hr).2]
    refine ⟨b.reverse, by rw [← List.reverse_append, ← e, List.reverse_reverse], fun c hc => lineEnd_iff.1 (hb c (List.mem_reverse.1 hc)), fun c hc q => ?_⟩
    have := hr c (by rwa [List.getLast?_reverse] at hc); rw [lineEnd_iff.2 q] at this; cases this
def slash (c : Nat) : Bool := decide (c = 47)
/-- r is t without the slashes at its beginning. -/
def NoSlash (t r : T) : Prop := ∃ a, t = a ++ r ∧ (∀ c ∈ a, c = 47) ∧ ∀ c, r.head? = some c → c ≠ 47
theorem noSlash_iff {t r} : NoSlash t r ↔ r = t.dropWhile slash := by
  constructor
  · rintro ⟨a, rfl, ha, hr⟩; exact (split_at slash (fun c hc => decide_eq_true (ha c hc)) (fun c hc => decide_eq_false (hr c hc))).2.symm
  · rintro rfl
    obtain ⟨a, r, rfl, ha, hr⟩ := split_has slash t
    rw [(split_at _ ha hr).2]; exact ⟨a, rfl, fun c hc => of_decide_eq_true (ha c hc), fun c hc => of_decide_eq_false (hr c hc)⟩
def digit (c : Nat) : Bool := decide (48 ≤ c) && decide (c ≤ 57)
/-- The number that ascii digits write -/
def valueOf (t : T) : Nat := t.foldl (fun n c => 10 * n + (c - 48)) 0
/-- One to ten ascii digits -/
def Digits (t : T) : Prop := t ≠ [] ∧ t.length ≤ 10 ∧ ∀ c ∈ t, digit c = true
instance {t} : Decidable (Digits t) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))
/-- 'HTTP/' a '.' b: the two numbers; no other text is a version. -/
def versionOf (t : T) : Option (Nat × Nat) := if t.take 5 = cs "HTTP/" then (match (t.drop 5).dropWhile digit with
    | 46 :: b => if Digits ((t.drop 5).takeWhile digit) ∧ Digits b then some (valueOf ((t.drop 5).takeWhile digit), valueOf b) else none
    | _ => none) else none
def Version (t : T) (Is : T → T → Prop) (No : Prop) : Prop := (∀ a b, t = cs "HTTP/" ++ (a ++ 46 :: b) → Digits a → Digits b → Is a b) ∧ ((¬∃ a b, t = cs "HTTP/" ++ (a ++ 46 :: b) ∧ Digits a ∧ Digits b) → No)
theorem versionOf_some {t p} : versionOf t = some p ↔ ∃ a b, t = cs "HTTP/" ++ (a ++ 46 :: b) ∧ Digits a ∧ Digits b ∧ p = (valueOf a, valueOf b) := by
  constructor
  · intro h; unfold versionOf at h; split at h
    · next h5 =>
      split at h
      · next b hb =>
        split at h
        · next hd => cases h; exact ⟨_, b, by rw [← h5, ← hb, List.takeWhile_append_dropWhile, List.take_append_drop], hd.1, hd.2, rfl⟩
        · cases h
      · cases h
    · cases h
  · rintro ⟨a, b, rfl, ha, hb, rfl⟩
    have e := split_at digit (a := a) (b := 46 :: b) ha.2.2 (fun c hc => by cases hc; rfl)
    have h5 : (cs "HTTP/" ++ (a ++ 46 :: b)).take 5 = cs "HTTP/" := rfl
    have h6 : (cs "HTTP/" ++ (a ++ 46 :: b)).drop 5 = a ++ 46 :: b := rfl
    unfold versionOf; rw [if_pos h5, h6, e.1, e.2]; exact if_pos ⟨ha, hb⟩
theorem version_iff {β : Type} {t A N} {y : R β} {f : Nat × Nat → R β} {n : R β} (h1 : ∀ a b, A a b ↔ y = f (valueOf a, valueOf b)) (h2 : N ↔ y = n) : Version t A N ↔ y = (match versionOf t with | some p => f p | none => n) := by
  unfold Version
  cases q : versionOf t with
  | none =>
    have no : ¬∃ a b, t = cs "HTTP/" ++ (a ++ 46 :: b) ∧ Digits a ∧ Digits b := fun ⟨a, b, e, ha, hb⟩ => by rw [versionOf_some.2 ⟨a, b, e, ha, hb, rfl⟩] at q; cases q
    exact ⟨fun l => h2.1 (l.2 no), fun l => ⟨fun a b e ha hb => absurd ⟨a, b, e, ha, hb⟩ no, fun _ => h2.2 l⟩⟩
  | some p =>
    obtain ⟨a, b, e, ha, hb, rfl⟩ := versionOf_some.1 q
    refine ⟨fun l => (h1 _ _).1 (l.1 a b e ha hb), fun l => ⟨fun a' b' e' ha' hb' => (h1 _ _).2 ?_, fun n => absurd ⟨a, b, e, ha, hb⟩ n⟩⟩
    have e2 := List.append_cancel_left (e.symm.trans e')
    have s1 := split_at digit (a := a) (b := 46 :: b) ha.2.2 (fun c hc => by cases hc; rfl)
    have s2 := split_at digit (a := a') (b := 46 :: b') ha'.2.2 (fun c hc => by cases hc; rfl)
    rw [e2] at s1
    have h1 : a = a' := s1.1.symm.trans s2.1
    have h2 : b = b' := (List.cons.inj (s1.2.symm.trans s2.2)).2
    subst h1; subst h2; exact l

/-! ### Comparisons -/
def geX (v : V) : X := typeX (cs "'>=' not supported between instances of '" ++ (typeName v ++ cs "' and 'str'"))
/-- `v >= 'HTTP/1.1'`: of texts by the first character that differs -/
def geM (v : V) : M Bool := textOr v (fun t => return decide (¬t < cs "HTTP/1.1")) (do if plain v = true then raise (geX v) else truthM (← call ">=" [v, st "HTTP/1.1"]))
def AtLeast {β : Type} (o : V) (n : String) (w : World) (s : S) (y : R β) (K : Bool → S → Prop) : Prop := ReadP o n w s y fun v s => TextOr v (fun t => (Before t (cs "HTTP/1.1") → K false s) ∧ (¬Before t (cs "HTTP/1.1") → K true s))
  ((plain v = true → y = (.error (typeX (cs "'>=' not supported between instances of '" ++ (typeName v ++ cs "' and 'str'"))), s)) ∧ (¬plain v = true → On (w.ask ">=" [v, .str (cs "HTTP/1.1")] s) y fun b s => Truth b w s y K))
def atLeast (o : V) (n : String) : M Bool := do geM (← readP o n)
theorem atLeast_iff {β : Type} {o n w s} {y : R β} {K} {k : Bool → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : AtLeast o n w s y K ↔ y = Then (atLeast o n w s) k := by
  unfold AtLeast atLeast geM; sl0
  refine readP_iff fun _ _ => textOr_then (fun t => ?_) ?_
  · by_cases q : t < cs "HTTP/1.1"
    · have b := (before_iff t _).2 q
      rw [decide_eq_false (not_not_intro q)]; exact ⟨fun l => (h _ _).1 (l.1 b), fun l => ⟨fun _ => (h _ _).2 l, fun n => absurd b n⟩⟩
    · have b := fun b => q ((before_iff t _).1 b)
      rw [decide_eq_true q]; exact ⟨fun l => (h _ _).1 (l.2 b), fun l => ⟨fun n => absurd n b, fun _ => (h _ _).2 l⟩⟩
  · sl0; exact if_iff Iff.rfl (on_iff fun _ _ => truth_iff h)
def lowered (v : V) (t : String) : M Bool := do truthM (← eqM (← lowerM v) (st t))
theorem lowered_iff {β : Type} {v t w s} {y : R β} {K} {k : Bool → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : Lowered v t w s y K ↔ y = Then (lowered v t w s) k := by
  unfold Lowered lowered; sl0; exact lower_iff fun _ _ => compared_iff fun _ _ => truth_iff h

/-! ### The headers (:366-413) -/
def told431 (o : V) (msg : String) (t : T) : M V := do let _ ← meth o "send_error" [cls "HTTPStatus.REQUEST_HEADER_FIELDS_TOO_LARGE", st msg, .str t]; return .bool false
/-- What the Connection header says of close_connection; keep-alive counts from HTTP/1.1 on. -/
def connects (o c : V) : M V := do
  if (← lowered c "close") = true then setV o "close_connection" (.bool true)
  else do if (← lowered c "keep-alive") = true then do (if (← atLeast o "protocol_version") = true then setV o "close_connection" (.bool false) else return .none) else return .none
def expects (o e : V) : M V := do
  if (← lowered e "100-continue") = true then do
    if (← atLeast o "protocol_version") = true then do
      if (← atLeast o "request_version") = true then do
        if (← truthM (← meth o "handle_expect_100")) = false then return .bool false else return .bool true
      else return .bool true
    else return .bool true
  else return .bool true
def readHeaders (o : V) : M V := do let f ← readP o "rfile"; let c ← readP o "MessageClass"; let h ← call "http.client.parse_headers" [f] [(cs "_class", c)]; let _ ← setV o "headers" h; return .none
def headersM (o : V) : M V := do
  match ← tryE (readHeaders o) ["HTTPException"] with
  | .inl e => if cs "LineTooLong" ∈ e.mro then told431 o "Line too long" e.text else told431 o "Too many headers" e.text
  | .inr _ => do
    let c ← meth (← readP o "headers") "get" [st "Connection", st ""]
    let _ ← connects o c
    let e ← meth (← readP o "headers") "get" [st "Expect", st ""]
    expects o e
def Told431 (o : V) (msg : String) (t : T) (w : World) (s : S) (y : R V) : Prop := Meth o "send_error" [.meth (cs "HTTPStatus.REQUEST_HEADER_FIELDS_TOO_LARGE"), .str (cs msg), .str t] w s y fun _ s => y = (.ok (.bool false), s)
def Connects {β : Type} (o c : V) (w : World) (s : S) (y : R β) (K : S → Prop) : Prop := Lowered c "close" w s y fun b s => (b = true → Put o "close_connection" (.bool true) w s y K) ∧ (¬b = true → Lowered c "keep-alive" w s y fun b s =>
  (b = true → AtLeast o "protocol_version" w s y fun b s => (b = true → Put o "close_connection" (.bool false) w s y K) ∧ (¬b = true → K s)) ∧ (¬b = true → K s))
theorem connects_iff {β : Type} {o c w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K s ↔ y = k v s) : Connects o c w s y K ↔ y = Then (connects o c w s) k := by
  unfold Connects connects; sl0
  exact lowered_iff fun _ _ => if_iff (put_iff h) (lowered_iff fun _ _ => if_iff (atLeast_iff fun _ _ => if_iff (put_iff h) (h _ _)) (h _ _))
def Expects (o e : V) (w : World) (s : S) (y : R V) : Prop := Lowered e "100-continue" w s y fun b s => (b = true → AtLeast o "protocol_version" w s y fun b s => (b = true → AtLeast o "request_version" w s y fun b s =>
  (b = true → Meth o "handle_expect_100" [] w s y fun r s => Truth r w s y fun b s => (b = false → y = (.ok (.bool false), s)) ∧ (¬b = false → y = (.ok (.bool true), s))) ∧ (¬b = true → y = (.ok (.bool true), s))) ∧ (¬b = true → y = (.ok (.bool true), s))) ∧ (¬b = true → y = (.ok (.bool true), s))
theorem expects_iff {o e w s y} : Expects o e w s y ↔ y = expects o e w s := by
  unfold Expects expects; sl0
  exact lowered_iff fun _ _ => if_iff (atLeast_iff fun _ _ => if_iff (atLeast_iff fun _ _ => if_iff (by sl) Iff.rfl) Iff.rfl) Iff.rfl
def Headers (o : V) (w : World) (s : S) (y : R V) : Prop := Attempt (fun r : R V => ReadP o "rfile" w s r fun f s => ReadP o "MessageClass" w s r fun c s => On (w.ask "http.client.parse_headers" [f] s [(cs "_class", c)]) r fun h s => Put o "headers" h w s r fun s => r = (.ok .none, s)) ["HTTPException"] y
  (fun e s => (cs "LineTooLong" ∈ e.mro → Told431 o "Line too long" e.text w s y) ∧ (¬cs "LineTooLong" ∈ e.mro → Told431 o "Too many headers" e.text w s y)) fun _ s =>
  ReadP o "headers" w s y fun h s => Meth h "get" [.str (cs "Connection"), .str (cs "")] w s y fun c s => Connects o c w s y fun s => ReadP o "headers" w s y fun h s => Meth h "get" [.str (cs "Expect"), .str (cs "")] w s y fun e s => Expects o e w s y

/-! ### The first line (:294-365) -/
def badRequest (o : V) (pre : String) (t : T) : M V := do let _ ← setV o "request_version" (st ""); let _ ← meth o "send_error" [cls "HTTPStatus.BAD_REQUEST", .str (cs pre ++ (UnicodeObj.SubRepr.reprDoc t ++ cs ")"))]; return .bool false
def BadRequest (o : V) (pre : String) (t : T) (w : World) (s : S) (y : R V) : Prop := Put o "request_version" (.str (cs "")) w s y fun s => Meth o "send_error" [.meth (cs "HTTPStatus.BAD_REQUEST"), .str (cs pre ++ (UnicodeObj.SubRepr.reprDoc t ++ cs ")"))] w s y fun _ s => y = (.ok (.bool false), s)
theorem badRequest_iff {o p t w s y} : BadRequest o p t w s y ↔ y = badRequest o p t w s := by unfold BadRequest badRequest; sl
/-- `if self.path.startswith('//'): self.path = '/' + self.path.lstrip('/')` -/
def oneSlash (o : V) : M V := do
  let p ← readP o "path"
  if (← textOr p (fun t => return decide (t.take 2 = [47, 47])) (do truthM (← meth p "startswith" [st "//"]))) = true then do
    let q ← readP o "path"; let r ← textOr q (fun t => return .str (t.dropWhile slash)) (meth q "lstrip" [st "/"]); let v ← plusM (st "/") r; setV o "path" v
  else return .none
def OneSlash {β : Type} (o : V) (w : World) (s : S) (y : R β) (K : S → Prop) : Prop := ReadP o "path" w s y fun p s =>
  let Go : Bool → S → Prop := fun b s => (b = true → ReadP o "path" w s y fun q s =>
    let New : V → S → Prop := fun r s => Plus (.str (cs "/")) r w s y fun v s => Put o "path" v w s y K
    TextOr q (fun t => ∀ r, NoSlash t r → New (.str r) s) (Meth q "lstrip" [.str (cs "/")] w s y New)) ∧ (¬b = true → K s)
  TextOr p (fun t => ∀ b : Bool, (b = true ↔ ∃ r, t = 47 :: 47 :: r) → Go b s) (Meth p "startswith" [.str (cs "//")] w s y fun b s => Truth b w s y Go)
theorem two_iff {t : T} : t.take 2 = [47, 47] ↔ ∃ r, t = 47 :: 47 :: r := by
  constructor
  · intro h; have e := List.take_append_drop 2 t; rw [h] at e; exact ⟨t.drop 2, e.symm⟩
  · rintro ⟨r, rfl⟩; rfl
theorem two_of {t : T} {b : Bool} : (b = true ↔ ∃ r, t = 47 :: 47 :: r) ↔ b = decide (t.take 2 = [47, 47]) := by
  rw [← two_iff]; by_cases q : t.take 2 = [47, 47] <;> cases b <;> simp [q]
theorem oneSlash_iff {β : Type} {o w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K s ↔ y = k v s) : OneSlash o w s y K ↔ y = Then (oneSlash o w s) k := by
  unfold OneSlash oneSlash; simp only [one_iff fun _ => noSlash_iff, one_iff fun _ => two_of]; sl0
  refine readP_iff fun p s => ?_
  have go : ∀ (b : Bool) s, ((b = true → ReadP o "path" w s y fun q s => TextOr q (fun t => Plus (.str (cs "/")) (.str (t.dropWhile slash)) w s y fun v s => Put o "path" v w s y K) (Meth q "lstrip" [.str (cs "/")] w s y fun r s => Plus (.str (cs "/")) r w s y fun v s => Put o "path" v w s y K)) ∧ (¬b = true → K s)) ↔
      y = if b = true then Then (readP o "path" w s) fun q s => Then (textOr q (fun t => return .str (t.dropWhile slash)) (meth q "lstrip" [.str (cs "/")]) w s) fun r s => Then (plusM (.str (cs "/")) r w s) fun v s => Then (setV o "path" v w s) k else k .none s := fun b s =>
    if_iff (readP_iff fun _ _ => textOr_then (fun _ => plus_iff fun _ _ => put_iff h) (meth_iff fun _ _ => plus_iff fun _ _ => put_iff h)) (h _ _)
  refine textOr_then (fun t => ?_) ?_
  · exact go _ _
  · sl0; exact meth_iff fun _ _ => truth_iff fun _ _ => go _ _
def target (o : V) (c p : T) (old : Bool) : M V := do
  let _ ← setV o "command" (.str c); let _ ← setV o "path" (.str p)
  let _ ← oneSlash o
  if old = true then do let d ← newM 0 (.dict .nil); let _ ← setV o "headers" d; return .bool true else headersM o
def Target (o : V) (c p : T) (old : Bool) (w : World) (s : S) (y : R V) : Prop := Put o "command" (.str c) w s y fun s => Put o "path" (.str p) w s y fun s => OneSlash o w s y fun s =>
  (old = true → Put o "headers" (newV s 0 (.dict .nil)) w s y fun s => y = (.ok (.bool true), s)) ∧ (¬old = true → Headers o w s y)
theorem told431_iff {o m t w s y} : Told431 o m t w s y ↔ y = told431 o m t w s := by unfold Told431 told431; sl
theorem headers_iff {o w s y} : Headers o w s y ↔ y = headersM o w s := by
  unfold Headers headersM tryE; rw [bind_run, try_run, then_else]; simp only [bind_run, then_then, pure_run, then_ok, else_some]
  refine attempt_iff (fun r => ?_) (fun _ _ => ?_) fun _ _ => ?_
  · unfold readHeaders; sl
  · rw [ite_run]; exact if_iff told431_iff told431_iff
  · exact readP_iff fun _ _ => meth_iff fun _ _ => connects_iff fun _ _ => readP_iff fun _ _ => meth_iff fun _ _ => expects_iff
theorem target_iff {o c p b w s y} : Target o c p b w s y ↔ y = target o c p b w s := by
  unfold Target target; sl0
  exact put_iff fun _ _ => put_iff fun _ _ => oneSlash_iff fun _ _ => if_iff (put_iff fun _ _ => Iff.rfl) headers_iff
/-- The words of the line: two are a request of HTTP/0.9, which can only be GET; three have a version behind them. -/
def byWords (o : V) (line : T) (ws : List T) : M V := match ws with
  | [c, p] => do let _ ← setV o "close_connection" (.bool true); if c ≠ cs "GET" then badRequest o "Bad HTTP/0.9 request type (" c else target o c p true
  | [c, p, _] => target o c p false
  | _ => badRequest o "Bad request syntax (" line
def ByWords (o : V) (line : T) (ws : List T) (w : World) (s : S) (y : R V) : Prop :=
  (∀ c p, ws = [c, p] → Put o "close_connection" (.bool true) w s y fun s => (c ≠ cs "GET" → BadRequest o "Bad HTTP/0.9 request type (" c w s y) ∧ (¬c ≠ cs "GET" → Target o c p true w s y)) ∧
  (∀ c p v, ws = [c, p, v] → Target o c p false w s y) ∧ (ws.length ≠ 2 → ws.length ≠ 3 → BadRequest o "Bad request syntax (" line w s y)
theorem two_long {l : List T} (h : l.length = 2) : ∃ a b, l = [a, b] := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, r⟩⟩⟩ <;> first | exact ⟨_, _, rfl⟩ | (simp at h)
theorem three_long {l : List T} (h : l.length = 3) : ∃ a b c, l = [a, b, c] := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, r⟩⟩⟩⟩ <;> first | exact ⟨_, _, _, rfl⟩ | (simp at h)
theorem byWords_iff {o l ws w s y} : ByWords o l ws w s y ↔ y = byWords o l ws w s := by
  unfold ByWords
  have bad : ws.length ≠ 2 → ws.length ≠ 3 → byWords o l ws = badRequest o "Bad request syntax (" l := fun h2 h3 => by
    rcases ws with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, r⟩⟩⟩⟩ <;> first | rfl | exact absurd rfl h2 | exact absurd rfl h3
  by_cases h2 : ws.length = 2
  · obtain ⟨c, p, rfl⟩ := two_long h2
    refine Iff.trans ⟨fun l => l.1 c p rfl, fun l => ⟨fun _ _ q => (by cases q; exact l), fun _ _ _ q => (by cases q), fun n => absurd rfl n⟩⟩ ?_
    unfold byWords; sl0; exact put_iff fun _ _ => if_iff badRequest_iff target_iff
  · by_cases h3 : ws.length = 3
    · obtain ⟨c, p, v, rfl⟩ := three_long h3
      exact Iff.trans ⟨fun l => l.2.1 c p v rfl, fun l => ⟨fun _ _ q => (by cases q), fun _ _ _ q => (by cases q; exact l), fun _ n => absurd rfl n⟩⟩ target_iff
    · rw [bad h2 h3]
      exact Iff.trans ⟨fun l => l.2.2 h2 h3, fun l => ⟨fun _ _ q => absurd (by rw [q]; rfl) h2, fun _ _ _ q => absurd (by rw [q]; rfl) h3, fun _ _ => l⟩⟩ badRequest_iff
def keepOpen (o : V) (p : Nat × Nat) : M V := do if 1 < p.1 ∨ (p.1 = 1 ∧ 1 ≤ p.2) then do (if (← atLeast o "protocol_version") = true then setV o "close_connection" (.bool false) else return .none) else return .none
def newer (o : V) (v : T) (next : M V) (p : Nat × Nat) : M V := do
  let _ ← setV o "request_version" (.str v)
  let _ ← keepOpen o p
  if 2 ≤ p.1 then do let _ ← meth o "send_error" [cls "HTTPStatus.HTTP_VERSION_NOT_SUPPORTED", .str (cs "Invalid HTTP version (" ++ (v.drop 5 ++ cs ")"))]; return .bool false else next
def Newer (o : V) (v a b : T) (w : World) (s : S) (y : R V) (Next : S → Prop) : Prop := Put o "request_version" (.str v) w s y fun s =>
  let Go : S → Prop := fun s => (2 ≤ valueOf a → Meth o "send_error" [.meth (cs "HTTPStatus.HTTP_VERSION_NOT_SUPPORTED"), .str (cs "Invalid HTTP version (" ++ (v.drop 5 ++ cs ")"))] w s y fun _ s => y = (.ok (.bool false), s)) ∧ (¬2 ≤ valueOf a → Next s)
  (1 < valueOf a ∨ (valueOf a = 1 ∧ 1 ≤ valueOf b) → AtLeast o "protocol_version" w s y fun g s => (g = true → Put o "close_connection" (.bool false) w s y Go) ∧ (¬g = true → Go s)) ∧ (¬(1 < valueOf a ∨ (valueOf a = 1 ∧ 1 ≤ valueOf b)) → Go s)
theorem newer_iff {o v a b w s y N} {n : M V} (h : ∀ s, N s ↔ y = n w s) : Newer o v a b w s y N ↔ y = newer o v n (valueOf a, valueOf b) w s := by
  unfold Newer newer keepOpen; sl0
  have go : ∀ s, ((2 ≤ valueOf a → Meth o "send_error" [.meth (cs "HTTPStatus.HTTP_VERSION_NOT_SUPPORTED"), .str (cs "Invalid HTTP version (" ++ (v.drop 5 ++ cs ")"))] w s y fun _ s => y = (.ok (.bool false), s)) ∧ (¬2 ≤ valueOf a → N s)) ↔ _ := fun s => if_iff (meth_iff fun _ _ => Iff.rfl) (h s)
  exact put_iff fun _ _ => if_iff (atLeast_iff fun _ _ => if_iff (put_iff fun _ _ => go _) (go _)) (go _)
def strX (k : Kinds) (v : V) : X := match k.see v with | .str _ => typeX (cs "decoding str is not supported") | _ => typeX (cs "decoding to str: need a bytes-like object, " ++ (cut80 (k.of v) ++ cs " found"))
/-- `str(v, 'iso-8859-1')`: each byte is a character. -/
def decodeM (k : Kinds) (v : V) : M T := match rawOf k v with | some t => return t | none => raise (strX k v)
def Decoded (k : Kinds) (v : V) (s : S) (y : R V) (K : T → Prop) : Prop := (∀ t, rawOf k v = some t → K t) ∧ (rawOf k v = none → y = (.error (strX k v), s))
theorem decoded_iff {c v w s} {y : R V} {K} {k : T → S → R V} (h : ∀ t, K t ↔ y = k t s) : Decoded c v s y K ↔ y = Then (decodeM c v w s) k := by
  unfold Decoded decodeM; cases rawOf c v with
  | none => exact ⟨fun l => l.2 rfl, fun l => ⟨fun _ q => (by cases q), fun _ => l⟩⟩
  | some t => exact ⟨fun l => (h t).1 (l.1 t rfl), fun l => ⟨fun _ q => (by cases q; exact (h t).2 l), fun q => by cases q⟩⟩
def parseRequest (a : Kinds × V) : M V := do
  let o := a.2
  let _ ← setV o "command" .none
  let v ← readP o "default_request_version"; let _ ← setV o "request_version" v
  let _ ← setV o "close_connection" (.bool true)
  let line := cutEnd (← decodeM a.1 (← readP o "raw_requestline"))
  let _ ← setV o "requestline" (.str line)
  let ws := Pdb.words line
  if ws = [] then return .bool false
  else do
    if 3 ≤ ws.length then
      (match versionOf (ws.getLastD []) with | some p => newer o (ws.getLastD []) (byWords o line ws) p | none => badRequest o "Bad request version (" (ws.getLastD []))
    else byWords o line ws
def ParseRequestAt (a : Kinds × V) (w : World) (s : S) (y : R V) : Prop := Put a.2 "command" .none w s y fun s => ReadP a.2 "default_request_version" w s y fun v s => Put a.2 "request_version" v w s y fun s =>
  Put a.2 "close_connection" (.bool true) w s y fun s => ReadP a.2 "raw_requestline" w s y fun r s => Decoded a.1 r s y fun t => ∀ line, CutEnd t line → Put a.2 "requestline" (.str line) w s y fun s => ∀ ws, Pdb.Words line ws →
    (ws = [] → y = (.ok (.bool false), s)) ∧ (¬ws = [] →
      (3 ≤ ws.length → ∀ v, v = ws.getLastD [] → Version v (fun m n => Newer a.2 v m n w s y fun s => ByWords a.2 line ws w s y) (BadRequest a.2 "Bad request version (" v w s y)) ∧ (¬3 ≤ ws.length → ByWords a.2 line ws w s y))
theorem parseRequest_iff {a w s y} : ParseRequestAt a w s y ↔ y = parseRequest a w s := by
  unfold ParseRequestAt parseRequest; simp only [one_iff fun _ => cutEnd_iff, one_iff fun _ => (Pdb.words_iff.trans eq_comm), one_iff fun _ => Iff.rfl]; sl0
  refine put_iff fun _ _ => readP_iff fun _ _ => put_iff fun _ _ => put_iff fun _ _ => readP_iff fun _ _ => decoded_iff fun _ => put_iff fun _ _ => if_iff Iff.rfl (if_iff ?_ byWords_iff)
  refine (version_iff (f := fun p => newer a.2 _ (byWords a.2 _ _) p w _) (fun _ _ => newer_iff fun _ => byWords_iff) badRequest_iff).trans ?_
  generalize versionOf _ = q; cases q <;> rfl
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Hs
