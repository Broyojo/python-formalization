import PyLean.CoreLibs.HttpMod.SendLaws
import PyLean.CoreLibs.HttpMod.ReqRows

/-! The orders of calls that a connection allows, and the lines that `putrequest` and `putheader` make. -/

namespace PyLean.CoreLibs.HttpMod

open PyLean PyLean.CoreLibs.Cli
set_option linter.unusedSectionVars false

/-! ### What holds after a success -/

section
variable {E σ α β : Type}
/-- If `m` succeeds from `s`, then `P`. -/
def Post (m : XM E σ α) (s : σ) (P : α → σ → Prop) : Prop := ∀ a s', m s = (.ok a, s') → P a s'
theorem post_bind {m : XM E σ α} {f : α → XM E σ β} {s : σ} {P : β → σ → Prop} (h : Post m s fun a s1 => Post (f a) s1 P) : Post (m >>= f) s P := by
  intro b s' e; rw [bind_run] at e
  rcases g : m s with ⟨_ | a, s1⟩
  · rw [g] at e; cases e
  · rw [g] at e; exact h a s1 g b s' e
theorem post_pure {a : α} {s : σ} {P : α → σ → Prop} (h : P a s) : Post (pure a : XM E σ α) s P := by intro b s' e; cases e; exact h
theorem post_raise {x : E} {s : σ} {P : α → σ → Prop} : Post (raise x : XM E σ α) s P := by intro b s' e; cases e
theorem post_ite {c : Prop} [Decidable c] {a b : XM E σ α} {s : σ} {P : α → σ → Prop} (h1 : c → Post a s P) (h2 : ¬ c → Post b s P) : Post (if c then a else b) s P := by split <;> simp_all
theorem post_mono {m : XM E σ α} {s : σ} {P Q : α → σ → Prop} (h : Post m s P) (hq : ∀ a s, P a s → Q a s) : Post m s Q := fun a s' e => hq a s' (h a s' e)
end
section
variable {ω U α β : Type} (W : World ω U)

/-- The state and the open response of a connection are the same. -/
def Same (s s' : CS ω U) : Prop := s'.c.phase = s.c.phase ∧ s'.c.response = s.c.response
theorem Same.rfl {s : CS ω U} : Same s s := ⟨Eq.refl _, Eq.refl _⟩
theorem Same.trans {a b c : CS ω U} (h : Same a b) (g : Same b c) : Same a c := ⟨g.1.trans h.1, g.2.trans h.2⟩
def Keeps (m : C ω U α) : Prop := ∀ s, Post m s fun _ s' => Same s s'
/-- Also if it raises. -/
def Strong (m : C ω U α) : Prop := ∀ s, Same s (m s).2
theorem Strong.keeps {m : C ω U α} (h : Strong m) : Keeps m := fun s a s' e => by have := h s; rw [e] at this; exact this
theorem k_bind {m : C ω U α} {f : α → C ω U β} (h : Keeps m) (g : ∀ a, Keeps (f a)) : Keeps (m >>= f) := fun s => post_bind fun a s1 e => post_mono (g a s1) (fun _ _ x => (h s a s1 e).trans x)
theorem k_pure (a : α) : Keeps (pure a : C ω U α) := fun _ => post_pure Same.rfl
theorem k_ite {c : Prop} [Decidable c] {a b : C ω U α} (h1 : Keeps a) (h2 : Keeps b) : Keeps (if c then a else b) := by split <;> assumption
theorem k_opt {c : Prop} [Decidable c] {a : C ω U β} {f : β → C ω U α} {x : C ω U α} (h1 : Keeps a) (h2 : ∀ b, Keeps (f b)) (h3 : Keeps x) : Keeps (if c then a >>= f else x) := k_ite (k_bind h1 h2) h3
theorem k_raise (x : Exc U) : Keeps (raise x : C ω U α) := fun _ => post_raise
theorem k_errH (c : String) (t : PStr) : Keeps (errH c t : C ω U α) := fun _ => post_raise
theorem s_getH : Strong (getH : C ω U (CS ω U)) := fun _ => Same.rfl
theorem s_call (f : Op ω U α) : Strong (call f : C ω U α) := fun _ => ⟨rfl, rfl⟩
theorem s_lift (r : Except (Exc U) α) : Strong (lift r : C ω U α) := fun _ => Same.rfl
theorem k_setC (f : Conn U → Conn U) (h : ∀ c, (f c).phase = c.phase ∧ (f c).response = c.response) : Keeps (setC f : C ω U Unit) := fun s a s' e => by cases e; exact h s.c
theorem s_onResp (i : Nat) (m : M ω U α) : Strong (onResp i m) := fun _ => ⟨rfl, rfl⟩
theorem s_onSock (n : String) (f : U → Op ω U α) : Strong (onSock n f) := fun s => by
  unfold onSock; rw [bind_run]; dsimp only [getH]
  cases s.c.sock with
  | none => exact Same.rfl
  | some u => exact s_call _ _
theorem k_try {m : C ω U α} {h : Exc U → Option (C ω U α)} (hm : Strong m) (hh : ∀ e k, h e = some k → Keeps k) : Keeps (tryX m h) := by
  intro s a s' e; unfold tryX at e
  have hs := hm s
  rcases g : m s with ⟨x | b, s1⟩
  · rw [g] at e hs; dsimp only at e
    cases y : h x with
    | none => rw [y] at e; cases e
    | some k => rw [y] at e; exact hs.trans (hh x k y s1 a s' e)
  · rw [g] at e hs; cases e; exact hs
theorem k_finally {m : C ω U α} {c : C ω U Unit} (hm : Keeps m) (hc : Keeps c) : Keeps (finallyX m c) := by
  intro s a s' e; unfold finallyX at e
  rcases g : m s with ⟨x | b, s1⟩ <;> rw [g] at e <;> dsimp only at e <;> rcases g2 : c s1 with ⟨x2 | b2, s2⟩ <;> rw [g2] at e <;> cases e
  exact (hm s _ _ g).trans (hc s1 _ _ g2)
theorem k_iter {γ : Type} {next : C ω U (Option γ)} {body : γ → C ω U Unit} {x : Exc U} (h1 : Keeps next) (h2 : ∀ a, Keeps (body a)) : ∀ n, Keeps (iterX next body x n)
  | 0 => k_raise x
  | n + 1 => by
    unfold iterX; refine k_bind h1 fun a => ?_
    cases a with
    | none => exact k_pure _
    | some a => exact k_bind (h2 a) fun _ => k_iter h1 h2 n
theorem k_each {γ : Type} {f : γ → C ω U Unit} (h : ∀ a, Keeps (f a)) : ∀ l, Keeps (eachX f l)
  | [] => k_pure _
  | a :: l => k_bind (h a) fun _ => k_each h l
theorem k_map {γ : Type} {f : γ → C ω U β} (h : ∀ a, Keeps (f a)) : ∀ l, Keeps (mapX f l)
  | [] => k_pure _
  | a :: l => k_bind (h a) fun _ => k_bind (k_map h l) fun _ => k_pure _
theorem k_call (f : Op ω U α) : Keeps (call f : C ω U α) := (s_call f).keeps
theorem k_lift (r : Except (Exc U) α) : Keeps (lift r : C ω U α) := (s_lift r).keeps
theorem k_get {f : CS ω U → C ω U α} (h : ∀ s, Keeps (f s)) : Keeps (getH >>= f) := k_bind s_getH.keeps h
theorem k_debugC (t : PStr) : Keeps (debugC W t) := k_get fun _ => k_ite (k_call _) (k_pure _)
theorem k_truth (v : V U) : Keeps (truthV W v : C ω U Bool) := by cases v <;> first | exact k_pure _ | exact k_call _
theorem k_repr (v : V U) : Keeps (reprV W v : C ω U PStr) := by cases v <;> first | exact k_pure _ | exact k_call _
theorem k_str (v : V U) : Keeps (strV W v : C ω U PStr) := by cases v <;> first | exact k_pure _ | exact k_call _
theorem k_encodeV (v : V U) : Keeps (encodeV W v : C ω U (V U)) := by
  cases v <;> first | exact k_errH _ _ | exact k_call _ | exact k_bind (k_lift _) fun _ => k_pure _
theorem k_next (f : V U) : Keeps (nextBlock W f) := by
  refine k_get fun s => k_bind ?_ fun d => k_bind (k_truth W d) fun t => k_ite (k_ite (k_bind (k_encodeV W d) fun _ => k_pure _) (k_pure _)) (k_pure _)
  cases f <;> first | exact k_errH _ _ | exact k_call _
theorem k_forIn (v : V U) {body : V U → C ω U Unit} (h : ∀ a, Keeps (body a)) : Keeps (forIn W v body) := k_bind (k_call _) fun _ => k_iter (k_call _) h _
theorem k_send {connect : C ω U Unit} (hc : Keeps connect) (v : V U) : Keeps (send W connect v) := by
  have hs (n : String) (f : U → Op ω U Unit) : Keeps (onSock n f : C ω U Unit) := (s_onSock n f).keeps
  have go : Keeps (if v.hasRead W then do
      debugC W (cs "sending a readable")
      if v.isText W then debugC W (cs "encoding file using iso-8859-1") else pure ()
      iterX (nextBlock W v) (fun d => do
        call (W.auditSend d)
        onSock "sendall" fun u => W.sendall u d) (.py "modelFuel" []) W.fuel
    else do
      call (W.auditSend v)
      tryX (onSock "sendall" fun u => W.sendall u v) fun e => if isExc W e "TypeError" then some (
        if v.iterable W then forIn W v fun d => onSock "sendall" fun u => W.sendall u d
        else errH "TypeError" (cs "data should be a bytes-like object or an iterable, got " ++ typeV W v)) else none : C ω U Unit) := by
    refine k_ite (k_bind (k_debugC W _) fun _ => (have it := k_iter (k_next W v) (fun d => k_bind (k_call _) fun _ => hs _ _) _; k_opt (k_debugC W _) (fun _ => it) it)) (k_bind (k_call _) fun _ => k_try (s_onSock _ _) fun e k h => ?_)
    split at h <;> cases h
    exact k_ite (k_forIn W v fun d => hs _ _) (k_errH _ _)
  unfold send
  refine k_get fun s => ?_
  dsimp only
  repeat' first | exact go | exact hc | exact k_errH _ _ | exact k_repr W v | exact k_call _ | exact k_pure _ | refine k_ite ?_ ?_ | refine k_get fun _ => ?_ | refine k_bind ?_ fun _ => ?_
theorem k_makeResp (d : Int) : Keeps (makeResp W d) := by
  unfold makeResp
  refine k_get fun s => k_bind ?_ fun r => k_get fun s => k_bind (fun s a s' e => by cases e; exact ⟨rfl, rfl⟩) fun _ => k_pure _
  cases s.c.sock with
  | none => exact k_errH _ _
  | some u => exact k_bind (k_call _) fun _ => k_pure _
theorem s_lines {what : String} {max : Int} (u : U) : ∀ n acc, Keeps (linesLoop W (call (W.readline u (W.maxLine + 1))) what max n acc : C ω U _)
  | 0, _ => k_bind (k_call _) fun _ => k_ite (k_errH _ _) (k_ite (k_pure _) (k_errH _ _))
  | n + 1, _ => k_bind (k_call _) fun _ => k_ite (k_errH _ _) (k_ite (k_pure _) (s_lines u n _))
theorem k_answer (i : Nat) : Keeps (answer W i) := by
  unfold answer
  refine k_bind (s_onResp _ _).keeps fun q => k_get fun s => k_bind ?_ fun l => ?_
  · cases (s.rs.getD i {}).fp with
    | none => exact k_errH _ _
    | some u => exact s_lines W u _ _
  · unfold answerLines
    refine k_bind (k_setC _ fun _ => ⟨rfl, rfl⟩) fun _ => k_get fun s => ?_
    suffices tail : Keeps (if q.2.1 ≠ 200 then do
        connClose W
        errH "OSError" (cs "Tunnel connection failed: " ++ intText q.2.1 ++ cs " " ++ stripBy isWs q.2.2)
      else pure () : C ω U Unit) from k_opt (k_each (fun h => k_bind (k_call _) fun _ => k_call _) l) (fun _ => tail) tail
    split
    · -- the connection is closed, but then it raises
      intro s a s' e; rw [bind_run] at e
      rcases g : connClose W s with ⟨_ | _, _⟩ <;> rw [g] at e <;> cases e
    · exact k_pure _
theorem k_tunnel {connect : C ω U Unit} (hc : Keeps connect) : Keeps (tunnel W connect) := by
  unfold tunnel
  refine k_get fun s => k_ite (k_errH _ _) (k_bind (k_call _) fun _ => k_bind (k_lift _) fun _ => k_bind (k_map (fun q => k_bind (k_lift _) fun _ => k_bind (k_str W _) fun _ => k_bind (k_lift _) fun _ => k_ite (k_errH _ _) (k_ite (k_errH _ _) (k_pure _))) _) fun _ =>
    k_bind (k_send W hc _) fun _ => k_bind (k_makeResp W _) fun i => k_finally (k_answer W i) (s_onResp _ _).keeps)
theorem k_connect1 : Keeps (connect1 W) := by
  unfold connect1
  refine k_get fun s => k_bind (k_call _) fun _ => k_bind (k_call _) fun u => k_bind (k_setC _ fun _ => ⟨rfl, rfl⟩) fun _ => k_bind (k_try (s_call _) fun e k h => ?_) fun _ => k_get fun s => k_ite (k_tunnel W (k_errH _ _)) (k_pure _)
  split at h <;> cases h; exact k_pure _
theorem k_connect : Keeps (connect W) := by
  refine k_get fun s => k_ite (k_bind (k_connect1 W) fun _ => k_get fun s => ?_) (k_connect1 W)
  cases s.c.context <;> cases s.c.sock <;> first | exact k_errH _ _ | exact k_bind (k_call _) fun _ => k_setC _ fun _ => ⟨rfl, rfl⟩
theorem k_sendC (v : V U) : Keeps (sendC W v) := k_send W (k_connect W) v
theorem k_chunk (ch : Bool) (v : V U) : Keeps (sendChunk W ch v) := by
  refine k_bind (k_truth W v) fun t => k_ite (k_get fun s => k_bind (k_ite ?_ (k_pure _)) fun v => k_sendC W v) (k_debugC W _)
  unfold frame; refine k_bind ?_ fun _ => k_pure _
  cases v <;> first | exact k_pure _ | exact k_errH _ _ | exact k_bind (k_call _) fun _ => k_bind (k_call _) fun _ => k_pure _
theorem k_output (v : V U) (ch : Bool) : Keeps (sendOutput W v ch) := by
  have last : Keeps (getH >>= fun s => if ch ∧ s.c.vsn = 11 then sendC W (.bytes (cs "0\r\n\r\n")) else pure () : C ω U Unit) := k_get fun s => k_ite (k_sendC W _) (k_pure _)
  unfold sendOutput
  refine k_get fun s => k_bind (k_setC _ fun _ => ⟨rfl, rfl⟩) fun _ => k_bind (k_sendC W _) fun _ => k_ite (k_pure _) (k_ite ?_ (k_ite ?_ ?_))
  · exact k_bind (k_bind (k_debugC W _) fun _ => (have it := k_iter (k_next W v) (k_chunk W ch) _; k_opt (k_debugC W _) (fun _ => it) it)) fun _ => last
  · exact k_bind (k_chunk W ch v) fun _ => last
  · refine k_bind (k_try (s_call _) fun e k h => ?_) fun _ => k_bind (k_iter (k_call _) (k_chunk W ch) _) fun _ => last
    split at h <;> cases h; exact k_errH _ _

/-! ### The states -/

/-- The calls that a caller may make. -/
inductive Step (U : Type) where
  | putrequest (method url : PStr) (skipHost skipEnc : Bool) | putheader (name : PStr ⊕ Bytes) (values : List (V U)) | endheaders (body : V U) (chunked : Bool) | getresponse | close
def Step.run (W : World ω U) : Step U → C ω U Unit
  | .putrequest m u h e => HttpMod.putrequest W m u h e
  | .putheader n v => HttpMod.putheader W n v
  | .endheaders b c => HttpMod.endheaders W b c
  | .getresponse => do let _ ← HttpMod.getresponse W
  | .close => connClose W
/-- The documented order: `putrequest`, any number of `putheader`, `endheaders`, `getresponse`, and again; `close` at any time. -/
def Step.next : Step U → Phase → Option Phase
  | .putrequest .., .idle => some .started
  | .putheader .., .started => some .started
  | .endheaders .., .started => some .sent
  | .getresponse, .sent => some .idle
  | .close, _ => some .idle
  | _, _ => none
/-- The class of the exception for a wrong order, and its text. -/
def Step.refusal : Step U → Phase → String × PStr
  | .putrequest .., p => ("CannotSendRequest", p.text)
  | .getresponse, p => ("ResponseNotReady", p.text)
  | _, _ => ("CannotSendHeader", [])
/-- A success is possible only where the documented order allows the call, and leads to the state after it; everywhere else the call raises the exception for the wrong order, without a call to the outside, and leaves the connection as it is, but that a response whose file is closed is forgotten.
And `getresponse` in the right state with a response that is still open is refused too. -/
def OrderLaw : Prop := ∀ (ω U : Type) (W : World ω U) (c : Step U) (s : CS ω U),
  (∀ s', c.run W s = (.ok (), s') → c.next s.c.phase = some s'.c.phase) ∧
  (c.next s.c.phase = none → ∃ s', c.run W s = (.error (.py (c.refusal s.c.phase).1 (c.refusal s.c.phase).2), s') ∧ (s' = s ∨ s' = forgotten s)) ∧
  ((forgotten s).c.response ≠ none → s.c.phase = .sent → Step.getresponse.run W s = (.error (.py "ResponseNotReady" (cs "Request-sent")), forgotten s))
theorem forget_ev (s : CS ω U) : (forget : C ω U Unit) s = (.ok (), forgotten s) := by
  unfold forget forgotten; rw [bind_run]; dsimp only [getH]
  cases s.c.response with
  | none => rfl
  | some i =>
    by_cases h : (s.rs.getD i {}).fp = none
    · simp only [h, Option.map_some, Option.isNone_none, ite_true]; rfl
    · simp only [h, Option.map_some, Option.some.injEq, Option.isNone_iff_eq_none, ite_false]; rfl
theorem forgotten_phase (s : CS ω U) : (forgotten s).c.phase = s.c.phase := by
  unfold forgotten; repeat' split
  all_goals rfl
theorem refused (s : CS ω U) (h : (forgotten s).c.phase ≠ .sent ∨ (forgotten s).c.response.isSome) : getresponse W s = (.error (.py "ResponseNotReady" s.c.phase.text), forgotten s) := by
  unfold getresponse; rw [ev_bind (forget_ev s), bind_run]; dsimp only [getH]; rw [if_pos h, forgotten_phase]; rfl
theorem putheader_phase (n : PStr ⊕ Bytes) (v : List (V U)) (s : CS ω U) : Post (putheader W n v) s fun _ s' => s.c.phase = .started ∧ s'.c.phase = .started ∧ s'.c.response = s.c.response := by
  unfold putheader
  refine post_bind (fun a s1 e => ?_); cases e
  refine post_ite (fun _ => post_raise) fun h => ?_
  have hp : s.c.phase = .started := by simpa using h
  have : Keeps (do
      let n ← (match n with | .inl s => lift (ascii s) | .inr b => pure b : C ω U Bytes)
      if ¬ legalName n then errH "ValueError" (cs "Invalid header name " ++ brepr n)
      else do
        let l ← mapX (headerValue W) v
        output (n ++ cs ": " ++ join [13, 10, 9] l) : C ω U Unit) := by
    refine k_bind (by cases n <;> first | exact k_lift _ | exact k_pure _) fun n => k_ite (k_errH _ _) (k_bind (k_map (fun v => ?_) v) fun _ => k_setC _ fun _ => ⟨rfl, rfl⟩)
    unfold headerValue
    refine k_bind ?_ fun b => k_ite (k_bind ?_ fun _ => k_errH _ _) (k_pure _)
    · cases v with
      | other u => exact k_ite (k_bind (k_call _) fun x => by cases x <;> first | exact k_pure _ | exact k_errH _ _) (k_call _)
      | _ => first | exact k_lift _ | exact k_pure _ | exact k_errH _ _
    · cases v with
      | other u => exact k_ite (k_pure _) (k_call _)
      | _ => exact k_pure _
  exact post_mono (this s) fun _ s' x => ⟨hp, x.1.trans hp, x.2⟩
theorem k_putheader (n : PStr ⊕ Bytes) (v : List (V U)) : Keeps (putheader W n v) := fun s => post_mono (putheader_phase W n v s) fun _ _ x => ⟨x.2.1.trans x.1.symm, x.2.2⟩
theorem k_checkM (m : PStr) : Keeps (checkMethod m : C ω U Unit) := by unfold checkMethod; split <;> first | exact k_errH _ _ | exact k_pure _
theorem k_checkU (m : PStr) : Keeps (checkUrl m : C ω U Unit) := by unfold checkUrl; split <;> first | exact k_errH _ _ | exact k_pure _
theorem k_idna (h : PStr) : Keeps (asciiOrIdna W h) := k_ite (k_pure _) (k_call _)
theorem k_strip6 (b : Bytes) : Keeps (strip6 b : C ω U Bytes) := by unfold strip6; repeat' first | exact k_errH _ _ | exact k_pure _ | refine k_ite ?_ ?_
theorem k_putHost (url : PStr) : Keeps (putHost W url) := by
  unfold putHost
  refine k_bind (k_ite (k_call _) (k_pure _)) fun net => k_ite (k_bind (k_idna W _) fun _ => k_bind (k_strip6 _) fun _ => k_putheader W _ _) (k_get fun s => ?_)
  repeat' first | exact k_idna W _ | exact k_putheader W _ _ | exact k_strip6 _ | exact k_pure _ | refine k_ite ?_ ?_ | refine k_bind ?_ fun _ => ?_
theorem close_phase (s : CS ω U) : Post (connClose W) s fun _ s' => s'.c.phase = .idle := by
  have k2 (P : C ω U Unit) (h : ∀ t, t.c.phase = Phase.idle → (P t).2.c.phase = .idle) (Q : C ω U Unit) (g : ∀ t, t.c.phase = Phase.idle → (Q t).2.c.phase = .idle) (t : CS ω U) (ht : t.c.phase = .idle) : (finallyX P Q t).2.c.phase = .idle := by
    unfold finallyX
    have h := h t ht
    rcases x : P t with ⟨_ | _, t1⟩ <;> rw [x] at h <;> have g := g t1 h <;> dsimp only <;> rcases y : Q t1 with ⟨_ | _, t2⟩ <;> rw [y] at g <;> exact g
  intro a s' e
  have := k2 (do
    let s ← getH
    match s.c.sock with
    | some u => do
      setC fun c => { c with sock := none }
      call (W.close u)
    | none => pure ()) (fun t ht => by
      rw [bind_run]; dsimp only [getH]
      cases t.c.sock with
      | none => exact ht
      | some u => dsimp only; rw [bind_run]; exact ht) (do
    let s ← getH
    match s.c.response with
    | some i => do
      setC fun c => { c with response := none }
      onResp i (closeR W)
    | none => pure ()) (fun t ht => by
      rw [bind_run]; dsimp only [getH]
      cases t.c.response with
      | none => exact ht
      | some u => dsimp only; rw [bind_run]; exact ht) { s with c := { s.c with phase := .idle } } rfl
  have this : (connClose W s).2.c.phase = .idle := this
  rw [e] at this; exact this
theorem putrequest_phase (m u : PStr) (h e : Bool) (s : CS ω U) : Post (putrequest W m u h e) s fun _ s' => s.c.phase = .idle ∧ s'.c.phase = .started := by
  unfold putrequest
  refine post_bind fun a s1 e1 => ?_
  rw [forget_ev] at e1; cases e1
  refine post_bind fun a s1 e1 => ?_
  cases e1
  refine post_ite (fun _ => post_raise) fun hp => ?_
  rw [forgotten_phase] at hp
  refine post_bind fun a s1 e1 => ?_
  cases e1
  refine post_mono (P := fun _ s' => s'.c.phase = .started) ?_ fun _ _ x => ⟨by simpa using hp, x⟩
  refine post_mono (P := fun _ s' => Same { forgotten s with c := { (forgotten s).c with phase := .started } } s') ?_ fun _ _ x => x.1
  refine (?_ : Keeps _) _
  refine k_bind (k_checkM _) fun _ => k_bind (k_setC _ fun _ => ⟨rfl, rfl⟩) fun _ => k_bind (k_checkU _) fun _ => k_bind (k_lift _) fun _ => k_bind (k_setC _ fun _ => ⟨rfl, rfl⟩) fun _ => ?_
  have last : Keeps (if e then pure () else putheader W (.inl (cs "Accept-Encoding")) [.str (cs "identity")] : C ω U Unit) := k_ite (k_pure _) (k_putheader W _ _)
  repeat' first | exact last | exact k_putHost W _ | exact k_pure _ | refine k_ite ?_ ?_ | refine k_bind ?_ fun _ => ?_
theorem post_orClose {i : Nat} {m : C ω U α} {s : CS ω U} {P : α → CS ω U → Prop} (h : Post m s P) : Post (orClose W i m) s P := by
  intro a s' e; unfold orClose tryX at e
  rcases g : m s with ⟨x | b, s1⟩ <;> rw [g] at e <;> dsimp only at e
  · rw [bind_run] at e
    rcases g2 : onResp i (closeR W) s1 with ⟨_ | _, _⟩ <;> rw [g2] at e <;> cases e
  · cases e; exact h _ _ g
theorem getresponse_phase (s : CS ω U) : Post (HttpMod.getresponse W) s fun _ s' => s.c.phase = .sent ∧ s'.c.phase = .idle := by
  unfold HttpMod.getresponse
  refine post_bind fun a s1 e1 => ?_
  rw [forget_ev] at e1; cases e1
  refine post_bind fun a s1 e1 => ?_
  cases e1
  refine post_ite (fun _ => post_raise) fun hp => ?_
  rw [forgotten_phase] at hp
  refine post_bind fun i s1 _ => ?_
  refine post_mono (P := fun _ s' => s'.c.phase = .idle) ?_ fun _ _ x => ⟨by simp at hp; exact hp.1, x⟩
  refine post_orClose W (post_bind fun _ s2 _ => post_bind fun _ s3 e3 => ?_)
  cases e3
  refine post_bind fun _ s3 e3 => ?_
  cases e3
  refine post_ite (fun _ => post_bind fun _ s4 e4 => post_pure (close_phase W _ _ _ e4)) (fun _ => post_bind fun _ s4 e4 => ?_)
  cases e4; exact post_pure rfl
theorem endheaders_phase (b : V U) (ch : Bool) (s : CS ω U) : Post (HttpMod.endheaders W b ch) s fun _ s' => s.c.phase = .started ∧ s'.c.phase = .sent := by
  unfold HttpMod.endheaders
  refine post_bind fun a s1 e1 => ?_
  cases e1
  refine post_ite (fun hp => ?_) fun _ => post_raise
  refine post_bind fun a s1 e1 => ?_
  cases e1
  exact post_mono (k_output W b ch _) fun _ _ x => ⟨hp, x.1⟩
end
theorem orderLaw : OrderLaw := by
  intro ω U W c s
  have hf := forgotten_phase s
  refine ⟨fun s' e => ?_, fun hn => ?_, fun hr hp => ?_⟩
  · cases c with
    | putrequest m u h e' => have := putrequest_phase W m u h e' s _ _ e; rw [this.1, this.2]; rfl
    | putheader n v => have := putheader_phase W n v s _ _ e; rw [this.1, this.2.1]; rfl
    | endheaders b ch => have := endheaders_phase W b ch s _ _ e; rw [this.1, this.2]; rfl
    | getresponse =>
      have : Post (Step.getresponse.run W) s fun _ s' => s.c.phase = .sent ∧ s'.c.phase = .idle := post_bind fun a s1 e1 => post_pure (getresponse_phase W s a s1 e1)
      have := this _ _ e; rw [this.1, this.2]; rfl
    | close => rw [close_phase W s _ _ e]; cases s.c.phase <;> rfl
  · cases c with
    | putrequest m u h e' =>
      have hp : s.c.phase ≠ .idle := by intro x; rw [x] at hn; cases hn
      refine ⟨forgotten s, ?_, .inr rfl⟩
      show HttpMod.putrequest W m u h e' s = _
      unfold HttpMod.putrequest; rw [ev_bind (forget_ev s), bind_run]; dsimp only [getH]; rw [if_pos (by rw [hf]; exact hp), hf]; rfl
    | putheader n v =>
      have hp : s.c.phase ≠ .started := by intro x; rw [x] at hn; cases hn
      refine ⟨s, ?_, .inl rfl⟩
      show HttpMod.putheader W n v s = _
      unfold HttpMod.putheader; rw [bind_run]; dsimp only [getH]; rw [if_pos hp]; rfl
    | endheaders b ch =>
      have hp : s.c.phase ≠ .started := by intro x; rw [x] at hn; cases hn
      refine ⟨s, ?_, .inl rfl⟩
      show HttpMod.endheaders W b ch s = _
      unfold HttpMod.endheaders; rw [bind_run]; dsimp only [getH]; rw [if_neg hp]; rfl
    | getresponse =>
      have hp : s.c.phase ≠ .sent := by intro x; rw [x] at hn; cases hn
      refine ⟨forgotten s, ?_, .inr rfl⟩
      show (HttpMod.getresponse W >>= fun _ => pure ()) s = _
      rw [bind_run, refused W s (.inl (by rw [hf]; exact hp))]; rfl
    | close => cases h : s.c.phase <;> rw [h] at hn <;> cases hn
  · show (HttpMod.getresponse W >>= fun _ => pure ()) s = _
    rw [bind_run, refused W s (.inr (by cases h : (forgotten s).c.response; exact absurd h hr; rfl)), hp]; rfl

/-! ### The lines of a head -/

section
variable {ω U α : Type} (W : World ω U)
theorem value_lf : ∀ (b x y : Bytes), illegalValue b = false → b = x ++ 10 :: y → ∃ c t, y = c :: t ∧ (c = 32 ∨ c = 9)
  | b, [], y, h, e => by
    rw [e] at h; simp only [List.nil_append, illegalValue] at h
    cases y with
    | nil => simp at h
    | cons c t => refine ⟨c, t, rfl, ?_⟩; simp at h; have := h.1; by_cases g : c = 32; exact .inl g; exact .inr (by simpa [g] using this)
  | b, d :: x, y, h, e => by
    rw [e] at h; simp only [List.cons_append, illegalValue, Bool.or_eq_false_iff] at h
    exact value_lf (x ++ 10 :: y) x y h.2 rfl
/-- Each line feed in it has a space or tab after it. -/
def Folded (l : Bytes) : Prop := ∀ x y, l = x ++ 10 :: y → ∃ c t, y = c :: t ∧ (c = 32 ∨ c = 9)
theorem Folded.append {a b : Bytes} (ha : Folded a) (hb : Folded b) : Folded (a ++ b) := by
  intro x y e
  rcases List.append_eq_append_iff.1 e with ⟨t, h1, h2⟩ | ⟨t, h1, h2⟩
  · exact hb t y h2
  · cases t with
    | nil => exact hb [] y (by simpa using h2.symm)
    | cons c t =>
      simp only [List.cons_append, List.cons.injEq] at h2
      obtain ⟨d, r, h3, h4⟩ := ha x t (by rw [h1, h2.1])
      exact ⟨d, r ++ b, by rw [h2.2, h3]; rfl, h4⟩
theorem folded_join : ∀ l : List Bytes, (∀ b ∈ l, Folded b) → Folded (join [13, 10, 9] l)
  | [], _ => fun x y e => by simp [join] at e
  | [b], h => h b (by simp)
  | b :: c :: l, h => by
    have ih := folded_join (c :: l) fun b hb => h b (by simp [hb])
    have sep : Folded [13, 10, 9] := fun x y e => by
      rcases x with _ | ⟨_, _ | ⟨_, _ | ⟨_, x⟩⟩⟩ <;> simp at e
      exact ⟨9, [], e.2.symm, .inr rfl⟩
    exact ((h b (by simp)).append sep).append ih
theorem call_c (f : Op ω U α) (s : CS ω U) : Post (call f : C ω U α) s fun _ s' => s'.c = s.c := fun _ _ e => (congrArg (fun q => q.2.c) e).symm
theorem value_ev (v : V U) (s : CS ω U) : Post (headerValue W v) s fun b s' => s'.c = s.c ∧ illegalValue b = false := by
  unfold headerValue
  refine post_bind (post_mono (P := fun _ s' => s'.c = s.c) ?_ fun b s1 h1 => ?_)
  · cases v with
    | other u =>
      refine post_ite (fun _ => post_bind fun x s1 e => ?_) (fun _ => call_c _ s)
      have := call_c _ s _ _ e
      cases x <;> first | exact post_pure this | exact post_raise
    | none => exact post_raise
    | _ => first | exact fun _ _ e => by cases e; rfl | exact fun _ _ e => by simp only [lift, Prod.mk.injEq] at e; rw [e.2]
  · exact post_ite (fun _ => post_bind fun _ _ _ => post_raise) fun h => post_pure ⟨h1, by simpa using h⟩
theorem values_ev : ∀ (v : List (V U)) (s : CS ω U), Post (mapX (headerValue W) v) s fun l s' => s'.c = s.c ∧ ∀ b ∈ l, Folded b
  | [], s => post_pure ⟨rfl, by simp⟩
  | a :: v, s => post_bind fun b s1 e1 => post_bind fun l s2 e2 => by
    have h1 := value_ev W a s _ _ e1; have h2 := values_ev v s1 _ _ e2
    refine post_pure ⟨h2.1.trans h1.1, fun c hc => ?_⟩
    rcases List.mem_cons.1 hc with h | h
    · subst h; exact fun x y => value_lf _ x y h1.2
    · exact h2.2 c h
theorem name_line {n : Bytes} (h : legalName n = true) {l : Bytes} (hl : Folded l) : HeadLine (n ++ cs ": " ++ l) := by
  cases n with
  | nil => cases h
  | cons c n =>
    simp only [legalName, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    simp only [asciiWs] at h2
    refine ⟨⟨c, n ++ cs ": " ++ l, by simp, ?_⟩, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> simp at h2
    · refine Folded.append (fun x y e => ?_) hl
      have : (10 : Nat) ∈ c :: n ++ cs ": " := by rw [e]; simp
      rcases List.mem_append.1 this with g | g
      · rcases List.mem_cons.1 g with g | g
        · subst g; simp at h2
        · have := h3 _ g; simp at this
      · exact absurd g (by decide)
theorem putheader_line (n : PStr ⊕ Bytes) (v : List (V U)) (s : CS ω U) : Post (HttpMod.putheader W n v) s fun _ s' => ∃ l, HeadLine l ∧ s'.c.buffer = s.c.buffer ++ [l] ∧ s'.c.vsn = s.c.vsn := by
  unfold HttpMod.putheader
  refine post_bind fun a s1 e => ?_; cases e
  refine post_ite (fun _ => post_raise) fun _ => post_bind fun b s1 e => ?_
  have h1 : s1.c = s.c := by cases n with
    | inl n => simp only [lift, Prod.mk.injEq] at e; rw [e.2]
    | inr n => cases e; rfl
  refine post_ite (fun _ => post_raise) fun h => post_bind fun l s2 e2 => ?_
  have h2 := values_ev W v s1 _ _ e2
  intro a s' e; cases e
  exact ⟨_, name_line (by simpa using h) (folded_join l h2.2), by show s2.c.buffer ++ _ = _; rw [h2.1, h1], by show s2.c.vsn = _; rw [h2.1, h1]⟩
/-- Some lines of headers more, and the rest of what matters is as it was. -/
def More (s s' : CS ω U) : Prop := ∃ ls, (∀ l ∈ ls, HeadLine l) ∧ s'.c.buffer = s.c.buffer ++ ls
theorem More.same {s s' : CS ω U} (h : s'.c = s.c) : More s s' := ⟨[], by simp, by rw [h]; simp⟩
theorem More.trans {a b c : CS ω U} : More a b → More b c → More a c
  | ⟨l, h1, h2⟩, ⟨m, h3, h4⟩ => ⟨l ++ m, fun x hx => (List.mem_append.1 hx).elim (h1 x) (h3 x), by rw [h4, h2, List.append_assoc]⟩
def Adds (m : C ω U α) : Prop := ∀ s, Post m s fun _ s' => More s s'
theorem a_bind {β : Type} {m : C ω U α} {f : α → C ω U β} (h : Adds m) (g : ∀ a, Adds (f a)) : Adds (m >>= f) := fun s => post_bind fun a s1 e => post_mono (g a s1) (fun _ _ x => (h s a s1 e).trans x)
theorem a_pure (a : α) : Adds (pure a : C ω U α) := fun _ => post_pure (More.same rfl)
theorem a_ite {c : Prop} [Decidable c] {a b : C ω U α} (h1 : Adds a) (h2 : Adds b) : Adds (if c then a else b) := by split <;> assumption
theorem a_errH (c : String) (t : PStr) : Adds (errH c t : C ω U α) := fun _ => post_raise
theorem a_call (f : Op ω U α) : Adds (call f : C ω U α) := fun s => post_mono (call_c f s) fun _ _ h => More.same h
theorem a_get {f : CS ω U → C ω U α} (h : ∀ s, Adds (f s)) : Adds (getH >>= f) := a_bind (fun _ _ _ e => by cases e; exact More.same rfl) h
theorem a_putheader (n : PStr ⊕ Bytes) (v : List (V U)) : Adds (HttpMod.putheader W n v) := fun s => post_mono (putheader_line W n v s) fun _ _ ⟨l, h1, h2, _⟩ => ⟨[l], by simpa using h1, h2⟩
theorem a_strip6 (b : Bytes) : Adds (strip6 b : C ω U Bytes) := by unfold strip6; repeat' first | exact a_errH _ _ | exact a_pure _ | refine a_ite ?_ ?_
theorem a_idna (h : PStr) : Adds (asciiOrIdna W h) := a_ite (a_pure _) (a_call _)
theorem a_putHost (url : PStr) : Adds (putHost W url) := by
  unfold putHost
  refine a_bind (a_ite (a_call _) (a_pure _)) fun net => a_ite (a_bind (a_idna W _) fun _ => a_bind (a_strip6 _) fun _ => a_putheader W _ _) (a_get fun s => ?_)
  repeat' first | exact a_idna W _ | exact a_putheader W _ _ | exact a_strip6 _ | exact a_pure _ | refine a_ite ?_ ?_ | refine a_bind ?_ fun _ => ?_
theorem a_each {γ : Type} {f : γ → C ω U Unit} (h : ∀ a, Adds (f a)) : ∀ l, Adds (eachX f l)
  | [] => a_pure _
  | a :: l => a_bind (h a) fun _ => a_each h l
theorem checkM_ok {σ : Type} {m : PStr} {s s' : σ} {a : Unit} (e : (checkMethod m : XM (Exc U) σ Unit) s = (.ok a, s')) : 10 ∉ m ∧ s' = s := by
  unfold checkMethod at e
  rcases g : badMethod m with _ | c <;> rw [g] at e <;> cases e
  exact ⟨fun x => by have := List.find?_eq_none.1 g 10 x; simp at this, rfl⟩
theorem checkU_ok {σ : Type} {m : PStr} {s s' : σ} {a : Unit} (e : (checkUrl m : XM (Exc U) σ Unit) s = (.ok a, s')) : 10 ∉ m ∧ s' = s := by
  unfold checkUrl at e
  rcases g : badUrl m with _ | c <;> rw [g] at e <;> cases e
  exact ⟨fun x => by have := List.find?_eq_none.1 g 10 x; simp at this, rfl⟩
theorem encode_ok {σ : Type} {t : PStr} {s s' : σ} {a : Bytes} (e : (encodeRequest t : XM (Exc U) σ Bytes) s = (.ok a, s')) : a = t ∧ s' = s := by
  unfold encodeRequest lift ascii encodeAs at e
  rcases g : badRun 128 t with _ | ⟨i, j⟩ <;> rw [g] at e <;> cases e
  exact ⟨rfl, rfl⟩
/-- The request line. -/
def requestLine (m u v : PStr) : Bytes := m ++ cs " " ++ (if u = [] then cs "/" else u) ++ cs " " ++ v
theorem putrequest_line (m u : PStr) (h e : Bool) (s : CS ω U) (hv : 10 ∉ s.c.vsnStr) : Post (HttpMod.putrequest W m u h e) s fun _ s' => ∃ ls, (∀ l ∈ ls, HeadLine l) ∧ 10 ∉ requestLine m u s.c.vsnStr ∧ s'.c.buffer = s.c.buffer ++ requestLine m u s.c.vsnStr :: ls := by
  have hb : (forgotten s).c.buffer = s.c.buffer ∧ (forgotten s).c.vsnStr = s.c.vsnStr := by unfold forgotten; repeat' split
                                                                                            all_goals exact ⟨rfl, rfl⟩
  unfold HttpMod.putrequest
  refine post_bind fun a s1 e1 => ?_
  rw [forget_ev] at e1; cases e1
  refine post_bind fun a s1 e1 => ?_
  cases e1
  refine post_ite (fun _ => post_raise) fun _ => post_bind fun a s1 e1 => ?_
  cases e1
  refine post_bind fun a s1 e1 => ?_
  have hm : 10 ∉ m ∧ s1 = { forgotten s with c := { (forgotten s).c with phase := .started } } := by
    exact checkM_ok e1
  obtain ⟨hm, rfl⟩ := hm
  refine post_bind fun a s1 e1 => ?_
  cases e1
  refine post_bind fun a s1 e1 => ?_
  have hu : 10 ∉ (if u = [] then cs "/" else u) ∧ s1 = { forgotten s with c := { (forgotten s).c with phase := .started, method := some m } } := by
    exact checkU_ok e1
  obtain ⟨hu, rfl⟩ := hu
  refine post_bind fun l s1 e1 => ?_
  have hl : l = requestLine m u s.c.vsnStr ∧ s1 = { forgotten s with c := { (forgotten s).c with phase := .started, method := some m } } := by
    have := encode_ok e1; rw [hb.2] at this; exact this
  obtain ⟨rfl, rfl⟩ := hl
  refine post_bind fun a s1 e1 => ?_
  cases e1
  have h10 : 10 ∉ requestLine m u s.c.vsnStr := by
    unfold requestLine; simp only [List.mem_append, not_or]
    exact ⟨⟨⟨⟨hm, by decide⟩, hu⟩, by decide⟩, hv⟩
  refine post_mono (P := fun _ s' => More _ s') ((?_ : Adds _) _) fun _ s' ⟨ls, h1, h2⟩ => ⟨ls, h1, h10, by rw [h2]; show (forgotten s).c.buffer ++ [_] ++ ls = _; rw [hb.1]; simp⟩
  have last : Adds (if e then pure () else HttpMod.putheader W (.inl (cs "Accept-Encoding")) [.str (cs "identity")] : C ω U Unit) := a_ite (a_pure _) (a_putheader W _ _)
  repeat' first | exact last | exact a_putHost W _ | exact a_pure _ | refine a_ite ?_ ?_ | refine a_bind ?_ fun _ => ?_
end
/-- After a `putrequest` on a connection with an empty buffer, and any calls of `putheader`, all of them successes: the request line is `method url version` and has no line feed, and every other line begins a header (not with white space), and has a space or tab after each line feed. By `UniqueLaw` such a head can be read in one way only: no name and no value that is accepted can make a second line or end the head. -/
def HeadLaw : Prop := ∀ (ω U : Type) (W : World ω U) (m u : PStr) (h e : Bool) (headers : List ((PStr ⊕ Bytes) × List (V U))) (s s' : CS ω U), s.c.buffer = [] → 10 ∉ s.c.vsnStr →
  (do HttpMod.putrequest W m u h e; eachX (fun q => HttpMod.putheader W q.1 q.2) headers : C ω U Unit) s = (.ok (), s') →
  ∃ ls, s'.c.buffer = requestLine m u s.c.vsnStr :: ls ∧ 10 ∉ requestLine m u s.c.vsnStr ∧ ∀ l ∈ ls, HeadLine l
theorem headLaw : HeadLaw := by
  intro ω U W m u h e headers s s' hb hv ev
  refine (post_bind (P := fun _ s' => ∃ ls, s'.c.buffer = requestLine m u s.c.vsnStr :: ls ∧ 10 ∉ requestLine m u s.c.vsnStr ∧ ∀ l ∈ ls, HeadLine l) fun a s1 e1 => ?_) () s' ev
  obtain ⟨ls, h1, h2, h3⟩ := putrequest_line W m u h e s hv _ _ e1
  refine post_mono (a_each (fun q => a_putheader W q.1 q.2) headers s1) fun _ s2 ⟨ls2, h4, h5⟩ => ⟨ls ++ ls2, by rw [h5, h3, hb]; simp, h2, fun l hl => (List.mem_append.1 hl).elim (h1 l) (h4 l)⟩

end PyLean.CoreLibs.HttpMod
