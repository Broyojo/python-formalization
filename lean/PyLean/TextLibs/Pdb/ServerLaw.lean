import PyLean.TextLibs.Pdb.Server
import PyLean.TextLibs.Pdb.TargetLaw

/-! The laws of _PdbServer -/

namespace PyLean.TextLibs.Pdb.Out

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-- An attribute of the server, by name -/
abbrev Own {β : Type} (s : S) (n : String) (y : R β) (K : V → Prop) : Prop := Get s n "_PdbServer" y K
theorem then_else {α β : Type} {γ : Type} (r : R α) (c) (g : X → S → R β) (f : α → S → R β) (k : β → S → R γ) : Then (Else r c g f) k = Else r c (fun e s => Then (g e s) k) fun a s => Then (f a s) k := by
  rcases r with ⟨e | a, s⟩
  · simp only [Else]; split <;> rfl
  · rfl
/-- `__init__`: five attributes, then the listener for an address, then the __init__ of Pdb without colors, and colorize behind it -/
def ServerInitAt (sockfile signal owns colorize : V) (kw : Names) (w : World) (s : S) (y : R V) : Prop :=
  let Rest (s : S) : Prop := On (w.ask "super().__init__" [] s ((cs "colorize", .bool false) :: kw)) y fun _ s => y = (.ok .none, s.put [(cs "self.colorize", colorize)])
  let s1 := s.put [(cs "self._owns_sockfile", owns), (cs "self._interact_state", .none), (cs "self._sockfile", sockfile), (cs "self._command_name_cache", .nil), (cs "self._write_failed", .bool false)]
  (signal.truth = true → On (w.ask "self._start_signal_listener" [signal] s1) y fun _ s => Rest s) ∧ (¬signal.truth = true → Rest s1)
theorem serverInit_iff {a b c d k w s y} : ServerInitAt a b c d k w s y ↔ y = serverInit a b c d k w s := by
  unfold serverInit; simp only [bind_run, puts_run, then_ok, ite_run, ask_run, set_run, pure_run]
  exact if_iff (on_iff fun _ _ => on_iff fun _ _ => Iff.rfl) (on_iff fun _ _ => Iff.rfl)

/-! ### protocol_version -/
theorem ofHex_from (l : List Nat) : ∀ a, l.foldl (fun a d => a * 16 + d) a = a * 16 ^ l.length + ofHex l := by
  unfold ofHex
  induction l with
  | nil => intro a; simp
  | cons d l ih => intro a; simp only [List.foldl_cons, List.length_cons]; rw [ih, ih (0 * 16 + d), Nat.pow_succ, Nat.add_mul, Nat.zero_mul, Nat.zero_add, Nat.mul_assoc, Nat.mul_comm 16, Nat.add_assoc]
theorem ofHex_append (a b : List Nat) : ofHex (a ++ b) = ofHex a * 16 ^ b.length + ofHex b := by
  conv => lhs; unfold ofHex
  rw [List.foldl_append, ofHex_from]; rfl
theorem hexOf_spec (n : Nat) : ofHex (hexOf n) = n ∧ 1 ≤ (hexOf n).length ∧ n < 16 ^ (hexOf n).length ∧ ((hexOf n).length = 1 ∨ 16 ^ ((hexOf n).length - 1) ≤ n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    unfold hexOf
    by_cases h : n < 16
    · simp only [h, dif_pos]; exact ⟨by simp [ofHex], by simp, by simpa using h, .inl rfl⟩
    · simp only [h, dif_neg, not_false_eq_true]
      obtain ⟨a, b, c, d⟩ := ih (n / 16) (by omega)
      have l : (hexOf (n / 16) ++ [n % 16]).length = (hexOf (n / 16)).length + 1 := by simp
      refine ⟨?_, by omega, ?_, .inr ?_⟩
      · rw [ofHex_append, a]; simp [ofHex]; omega
      · rw [l, Nat.pow_succ]; omega
      · rw [l, Nat.add_sub_cancel]
        obtain ⟨m, hm⟩ : ∃ m, (hexOf (n / 16)).length = m + 1 := ⟨_, (Nat.sub_add_cancel b).symm⟩
        rw [hm] at d ⊢
        rcases d with d | d
        · have : m = 0 := by omega
          subst this; simp; omega
        · rw [Nat.add_sub_cancel] at d; rw [Nat.pow_succ]; omega
theorem ofHex_pad (k : Nat) (l : List Nat) : ofHex (List.replicate k 0 ++ l) = ofHex l := by
  have z : ofHex (List.replicate k 0) = 0 := by
    induction k with
    | zero => rfl
    | succ k ih => rw [List.replicate_succ]; exact ih
  rw [ofHex_append, z]; simp
theorem hex2_spec (n : Nat) : ofHex (hex2 n) = n ∧ 2 ≤ (hex2 n).length ∧ n < 16 ^ (hex2 n).length ∧ ((hex2 n).length = 2 ∨ 16 ^ ((hex2 n).length - 1) ≤ n) := by
  obtain ⟨a, b, c, d⟩ := hexOf_spec n
  have l : (hex2 n).length = 2 - (hexOf n).length + (hexOf n).length := by unfold hex2; simp
  refine ⟨by unfold hex2; rw [ofHex_pad, a], by omega, Nat.lt_of_lt_of_le c (Nat.pow_le_pow_right (by decide) (by omega)), ?_⟩
  by_cases h : (hexOf n).length ≤ 2
  · left; omega
  · right; rw [show (hex2 n).length = (hexOf n).length by omega]; rcases d with d | d
    · omega
    · exact d
/-- `protocol_version`: major, then minor in d digits of base 16, which are 2 unless minor needs more, then the revision 0 in two digits, and F0 -/
def ProtocolLaw (p : Nat → Nat → Nat) : Prop := ∀ major minor, ∃ d, 2 ≤ d ∧ minor < 16 ^ d ∧ (d = 2 ∨ 16 ^ (d - 1) ≤ minor) ∧ p major minor = ((major * 16 ^ d + minor) * 256 + 0) * 256 + 0xF0
theorem protocol_proven : ProtocolLaw protocolVersion := fun a b => by
  obtain ⟨h1, h2, h3, h4⟩ := hex2_spec b
  refine ⟨_, h2, h3, h4, ?_⟩
  unfold protocolVersion
  rw [ofHex_append, ofHex_append, ofHex_append, h1, (hex2_spec a).1, (hex2_spec 0).1, show (hex2 0).length = 2 by simp [hex2, hexOf]]
  rfl

/-! ### Messages -/
def HasStr (l : Names) (n : String) : Prop := ∃ t, l.lookup (cs n) = some (.str t)
def HasStrs (l : Names) (n : String) : Prop := ∃ v m, l.lookup (cs n) = some v ∧ v.members = some m ∧ ∀ x ∈ m, ∃ t, x = .str t
/-- What the server may send: a message with its type, a help, a prompt with its state, completions, or a list of commands -/
def Valid (l : Names) : Prop := (HasStr l "message" ∧ HasStr l "type") ∨ HasStr l "help" ∨ (HasStr l "prompt" ∧ HasStr l "state") ∨ HasStrs l "completions" ∨ HasStrs l "command_list"
theorem isStr_iff {v} : isStr v = true ↔ ∃ t, v = .str t := by cases v <;> simp [isStr]
theorem strOf_iff {l n} : strOf l n = true ↔ HasStr l n := by
  unfold strOf HasStr; cases l.lookup (cs n) with
  | none => simp
  | some v => simp [isStr_iff]
theorem strsOf_iff {l n} : strsOf l n = true ↔ HasStrs l n := by
  unfold strsOf HasStrs; cases l.lookup (cs n) with
  | none => simp
  | some v => cases h : v.members with
    | none => simp [h]
    | some m => simp [h, isStr_iff]
/-- `_ensure_valid_message`: None for these; for any other dict an AssertionError with its text -/
def EnsureAt (l : Names) (w : World) (s : S) (y : R V) : Prop := (Valid l → y = (.ok .none, s)) ∧ (¬Valid l → On (w.ask "format" [dictV l] s) y fun t s => IsText t s y fun t =>
  y = (.error (builtinX "AssertionError" [] (cs "PDB message doesn't follow the schema! " ++ t)), s))
theorem ensure_iff {l w s y} : EnsureAt l w s y ↔ y = ensureValid l w s := by
  classical
  have e : ensureValid l w s = if Valid l then (.ok .none, s) else Then (w.ask "format" [dictV l] s) fun t s => Then (text t w s) fun t s => (.error (builtinX "AssertionError" [] (cs "PDB message doesn't follow the schema! " ++ t)), s) := by
    unfold ensureValid Valid; simp only [ite_run, Bool.and_eq_true, strOf_iff, strsOf_iff, pure_run]
    by_cases a : HasStr l "message" ∧ HasStr l "type"
    · simp only [a, and_self, if_true, true_or]
    by_cases b : HasStr l "help"
    · simp only [b, if_true, true_or, or_true, ite_self]
    by_cases c : HasStr l "prompt" ∧ HasStr l "state"
    · simp only [c, and_self, if_true, true_or, or_true, ite_self]
    by_cases d : HasStrs l "completions"
    · simp only [d, if_true, true_or, or_true, ite_self]
    by_cases f : HasStrs l "command_list"
    · simp only [f, if_true, or_true, ite_self]
    · simp only [a, b, c, d, f, if_false, or_self]; rfl
  rw [e]; exact if_iff Iff.rfl (on_iff fun _ _ => isText_iff fun _ => Iff.rfl)
/-- `_send`: the dict is checked, and its JSON with a line end is written to the file and flushed; for an OSError or a ValueError of these two _write_failed is set. -/
def SendAt (l : Names) (w : World) (s : S) (y : R V) : Prop := On (w.ask "self._ensure_valid_message" [dictV l] s) y fun _ s => On (w.ask "json.dumps" [dictV l] s) y fun p s => IsText p s y fun p =>
  Tried (fun x : R V => Own s "self._sockfile" x fun f => On (w.ask "write" [f, V.list [.meth (cs "bytes"), .str (p ++ cs "\n")]] s) x fun _ s => Own s "self._sockfile" x fun f => On (w.ask "flush" [f] s) x fun _ s => x = (.ok .none, s))
    ["OSError", "ValueError"] y (fun _ s => y = (.ok .none, s.put [(cs "self._write_failed", .bool true)])) fun v s => y = (.ok v, s)
theorem send_iff {l w s y} : SendAt l w s y ↔ y = sendP l w s := by
  unfold sendP sv; simp only [bind_run, ask_run, try_run, set_run, then_ok]
  exact on_iff fun _ _ => on_iff fun _ _ => isText_iff fun _ => tried_iff (fun _ => get_iff fun _ => on_iff fun _ _ => get_iff fun _ => on_iff fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) fun _ _ => Iff.rfl
/-- What `message` and `error` send: str of the object, with the end behind it -/
def ToldAt (msg : V) (tail : T) (type : String) (w : World) (s : S) (y : R V) : Prop := On (w.ask "str" [msg] s) y fun t s => IsText t s y fun t =>
  On (w.ask "self._send" [] s [(cs "message", .str (t ++ tail)), (cs "type", st type)]) y fun _ s => y = (.ok .none, s)
theorem message_iff {m e w s y} : ToldAt m e "info" w s y ↔ y = serverMessage m e w s := by
  unfold serverMessage; simp only [bind_run, ask_run]; exact on_iff fun _ _ => isText_iff fun _ => on_iff fun _ _ => Iff.rfl
theorem error_iff {m w s y} : ToldAt m [] "error" w s y ↔ y = serverError m w s := by
  unfold serverError ToldAt; simp only [bind_run, ask_run, List.append_nil]; exact on_iff fun _ _ => isText_iff fun _ => on_iff fun _ _ => Iff.rfl

/-! ### Input -/
/-- `_get_input`: for the state 'pdb' the names of the commands go first when none are kept, and are kept; then the prompt and the state; the answer is that of _read_reply. -/
def InputAt (prompt state : V) (w : World) (s : S) (y : R V) : Prop :=
  let Rest (s : S) : Prop := On (w.ask "self._send" [] s [(cs "prompt", prompt), (cs "state", state)]) y fun _ s => y = w.ask "self._read_reply" [] s
  (state = st "pdb" → Own s "self._command_name_cache" y fun c => (c.truth = false → On (w.ask "self.completenames" [.str [], .str [], .int 0, .int 0] s) y fun l s =>
      On (w.ask "self._send" [] (s.put [(cs "self._command_name_cache", l)]) [(cs "command_list", l)]) y fun _ s => Rest s) ∧ (¬c.truth = false → Rest s)) ∧ (¬state = st "pdb" → Rest s)
theorem getInput_iff {p t w s y} : InputAt p t w s y ↔ y = getInput p t w s := by
  unfold getInput sendNames sv
  simp only [bind_run, ask_run, ite_run, set_run, then_ok, get_put, pure_run, then_then, then_ite]
  exact if_iff (get_iff fun _ => if_iff (on_iff fun _ _ => on_iff fun _ _ => on_iff fun _ _ => Iff.rfl) (on_iff fun _ _ => Iff.rfl)) (on_iff fun _ _ => Iff.rfl)
/-- The dict v has x at n. -/
def Has (v : V) (n : String) (x : V) : Prop := ∃ l, namesOf v = some l ∧ l.lookup (cs n) = some x
theorem has_iff {v n x} : Has v n x ↔ ((namesOf v).getD []).lookup (cs n) = some x := by
  unfold Has; cases namesOf v with
  | none => simp
  | some l => simp
theorem strAt_iff {v n t} : strAt v n = some t ↔ Has v n (.str t) := by
  rw [has_iff]; unfold strAt; split
  · next h => rw [h]; simp
  · next h => constructor
              · intro q; cases q
              · intro q; exact absurd q (h t)
theorem intAt_iff {v n b} : intAt v n = some b ↔ Has v n b ∧ isInt b = true := by
  rw [has_iff]; unfold intAt; cases ((namesOf v).getD []).lookup (cs n) with
  | none => simp
  | some c => by_cases h : isInt c = true
              · simp only [h, if_true, Option.some.injEq]; exact ⟨fun q => ⟨q, q ▸ h⟩, fun q => q.1⟩
              · simp only [h, if_false, Option.some.injEq, Bool.false_eq_true]; exact ⟨fun q => (by cases q), fun q => absurd (q.1 ▸ q.2) h⟩
/-- A request to complete: a dict at 'complete' with the texts t and l and the ints b and e; a bool is an int. -/
def Wants (v : V) (t l : T) (b e : V) : Prop := ∃ c, Has v "complete" c ∧ Has c "text" (.str t) ∧ Has c "line" (.str l) ∧ (Has c "begidx" b ∧ isInt b = true) ∧ Has c "endidx" e ∧ isInt e = true
theorem asks_iff {v t l b e} : completeAsk v = some (t, l, b, e) ↔ Wants v t l b e := by
  unfold Wants completeAsk
  simp only [has_iff (v := v)]
  cases ((namesOf v).getD []).lookup (cs "complete") with
  | none => simp
  | some c =>
    simp only [Option.some.injEq, exists_eq_left', ← strAt_iff, ← intAt_iff]
    cases strAt c "text" <;> cases strAt c "line" <;> cases intAt c "begidx" <;> cases intAt c "endidx" <;> simp
def ended : X := builtinX "EOFError" []
/-- What comes for the JSON value v of the line msg: a reply is the answer. The signal INT is a KeyboardInterrupt, EOF an EOFError, and another one is told and is an EOFError too. For a request to complete the answer of _complete_any is sent, and there is another turn. Anything else is told, and there is another turn. -/
def AnswerAt (msg v : V) (w : World) (s : S) (r : R (Unit ⊕ V)) : Prop :=
  (∀ t, Has v "reply" (.str t) → r = (.ok (.inr (.str t)), s)) ∧ ((∀ t, ¬Has v "reply" (.str t)) →
    (∀ t, Has v "signal" (.str t) → (t = cs "INT" → r = (.error ⟨[cs "KeyboardInterrupt", cs "BaseException", cs "object"], []⟩, s)) ∧ (¬t = cs "INT" → (t = cs "EOF" → r = (.error ended, s)) ∧
      (¬t = cs "EOF" → On (w.ask "self.error" [.str (cs "Received unrecognized signal: " ++ t)] s) r fun _ s => r = (.error ended, s)))) ∧ ((∀ t, ¬Has v "signal" (.str t)) →
      (∀ t l b e, Wants v t l b e → On (w.ask "self._complete_any" [.str t, .str l, b, e] s) r fun i s => On (w.ask "self._send" [] s [(cs "completions", i)]) r fun _ s => r = (.ok (.inl ()), s)) ∧
      ((∀ t l b e, ¬Wants v t l b e) → On (w.ask "format" [msg] s) r fun t s => IsText t s r fun t => On (w.ask "self.error" [.str (cs "Ignoring invalid message from client: " ++ t)] s) r fun _ s => r = (.ok (.inl ()), s))))
theorem signalled_iff {t w s r} : ((t = cs "INT" → r = (.error ⟨[cs "KeyboardInterrupt", cs "BaseException", cs "object"], []⟩, s)) ∧ (¬t = cs "INT" → (t = cs "EOF" → r = (.error ended, s)) ∧
      (¬t = cs "EOF" → On (w.ask "self.error" [.str (cs "Received unrecognized signal: " ++ t)] s) r fun _ s => r = (.error ended, s)))) ↔ r = signalled t w s := by
  unfold signalled; simp only [ite_run, raise_run, bind_run, ask_run]; exact if_iff Iff.rfl (if_iff Iff.rfl (on_iff fun _ _ => Iff.rfl))
theorem completed_iff {x : T × T × V × V} {w s r} : (On (w.ask "self._complete_any" [.str x.1, .str x.2.1, x.2.2.1, x.2.2.2] s) r fun i s => On (w.ask "self._send" [] s [(cs "completions", i)]) r fun _ s => r = (.ok (.inl ()), s)) ↔ r = completed x w s := by
  unfold completed; simp only [bind_run, ask_run]; exact on_iff fun _ _ => on_iff fun _ _ => Iff.rfl
theorem ignored_iff {m w s r} : (On (w.ask "format" [m] s) r fun t s => IsText t s r fun t => On (w.ask "self.error" [.str (cs "Ignoring invalid message from client: " ++ t)] s) r fun _ s => r = (.ok (.inl ()), s)) ↔ r = ignored m w s := by
  unfold ignored; simp only [bind_run, ask_run]; exact on_iff fun _ _ => isText_iff fun _ => on_iff fun _ _ => Iff.rfl
theorem answer_iff {m v w s r} : AnswerAt m v w s r ↔ r = answerTo m v w s := by
  unfold AnswerAt answerTo
  simp only [← strAt_iff]
  cases h1 : strAt v "reply" with
  | some t => exact ⟨fun l => l.1 t rfl, fun l => ⟨fun _ q => (by cases q; exact l), fun q => absurd rfl (q t)⟩⟩
  | none =>
    cases h2 : strAt v "signal" with
    | some t => exact ⟨fun l => signalled_iff.1 ((l.2 fun _ q => by cases q).1 t rfl), fun l => ⟨fun _ q => (by cases q), fun _ => ⟨fun _ q => (by cases q; exact signalled_iff.2 l), fun q => absurd rfl (q t)⟩⟩⟩
    | none =>
      simp only [← asks_iff]
      cases h3 : completeAsk v with
      | some x =>
        obtain ⟨t, l, b, e⟩ := x
        exact ⟨fun k => (completed_iff (x := (t, l, b, e))).1 (((k.2 fun _ q => by cases q).2 fun _ q => by cases q).1 t l b e rfl),
          fun k => ⟨fun _ q => (by cases q), fun _ => ⟨fun _ q => (by cases q), fun _ => ⟨fun _ _ _ _ q => (by cases q; exact (completed_iff (x := (t, l, b, e))).2 k), fun q => absurd rfl (q t l b e)⟩⟩⟩⟩
      | none => exact ⟨fun k => ignored_iff.1 (((k.2 fun _ q => by cases q).2 fun _ q => by cases q).2 fun _ _ _ _ q => by cases q),
          fun k => ⟨fun _ q => (by cases q), fun _ => ⟨fun _ q => (by cases q), fun _ => ⟨fun _ _ _ _ q => (by cases q), fun _ => ignored_iff.2 k⟩⟩⟩⟩
/-- One turn of `_read_reply`: an EOFError when a write has failed, and for the end of the file; a line that is no JSON is told and is an EOFError. -/
def ReplyTurn (_ : Unit) (w : World) (s : S) (r : R (Unit ⊕ V)) : Prop := Own s "self._write_failed" r fun f => (f.truth = true → r = (.error ended, s)) ∧ (¬f.truth = true → Own s "self._sockfile" r fun f =>
  On (w.ask "readline" [f] s) r fun msg s => (msg.truth = false → r = (.error ended, s)) ∧ (¬msg.truth = false → Or (w.ask "json.loads" [msg] s) ["JSONDecodeError"] r
    (fun _ s => On (w.ask "repr" [msg] s) r fun t s => IsText t s r fun t => On (w.ask "self.error" [.str (cs "Disconnecting: client sent invalid JSON " ++ t)] s) r fun _ s => r = (.error ended, s))
    fun v s => AnswerAt msg v w s r))
theorem replyTurn_iff {u w s r} : ReplyTurn u w s r ↔ r = replyTurn u w s := by
  unfold replyTurn notJson sv; simp only [bind_run, ask_run, ite_run, raise_run, try_run, then_else, then_then, then_error, then_ok]
  exact get_iff fun _ => if_iff Iff.rfl (get_iff fun _ => on_iff fun _ _ => if_iff Iff.rfl (or_iff (fun _ _ => on_iff fun _ _ => isText_iff fun _ => on_iff fun _ _ => Iff.rfl) fun _ _ => answer_iff))
def ReadReplyLaw (p : Nat → World → S → Option (R V)) : Prop := ∀ w s, Fin (fun n => p n w s) fun y => ∃ z r, Turns ReplyTurn w () s z r ∧ y = r
theorem readReply_proven : ReadReplyLaw readReply := fun _ _ => fin_loop (k := fun _ r => r) (K := fun y _ r => y = r) (fun _ _ _ _ => replyTurn_iff) fun _ _ _ => Iff.rfl
/-- `_complete_any`, always with all four arguments: completedefault within interact; completenames at the start of the line; else the method complete_ and the command of the line, or completedefault without a command or such a method -/
def AnyAt (t line b e : V) (w : World) (s : S) (y : R V) : Prop := Own s "self._interact_state" y fun i => (i.truth = true → y = w.ask "self.completedefault" [t, line, b, e] s) ∧ (¬i.truth = true →
  ((b = .int 0 ∨ b = .bool false) → y = w.ask "self.completenames" [t, line, b, e] s) ∧ (¬(b = .int 0 ∨ b = .bool false) → On (w.ask "self.parseline" [line] s) y fun v s => IsTriple v s y fun c _ _ =>
    (c.truth = true → IsText c s y fun c => ((s.attrs (cs "self.complete_" ++ c)).isSome = true → y = w.askT (cs "self.complete_" ++ c) [t, line, b, e] s) ∧ (¬(s.attrs (cs "self.complete_" ++ c)).isSome = true → y = w.ask "self.completedefault" [t, line, b, e] s)) ∧
    (¬c.truth = true → y = w.ask "self.completedefault" [t, line, b, e] s)))
theorem any_at_iff {t l b e w s y} : AnyAt t l b e w s y ↔ y = completeAny t l b e w s := by
  unfold completeAny completeWith sv; simp only [bind_run, ask_run, ite_run, attr_run, then_ok, callT_run]
  exact get_iff fun _ => if_iff Iff.rfl (if_iff Iff.rfl (on_iff fun _ _ => isTriple_iff fun _ _ _ => if_iff (isText_iff fun _ => if_iff Iff.rfl Iff.rfl) Iff.rfl))

/-! ### cmdloop -/
/-- What stands before the loop: an intro that is given is kept, and the one that is kept then, when it is true, is told. -/
def IntroAt (intro : V) (w : World) (s : S) (y : R V) : Prop :=
  let Rest (s : S) : Prop := Own s "self.intro" y fun i => (i.truth = true → On (w.ask "str" [i] s) y fun t s => y = w.ask "self.message" [t] s) ∧ (¬i.truth = true → y = (.ok .none, s))
  On (w.ask "self.preloop" [] s) y fun _ s => (intro ≠ .none → Rest (s.put [(cs "self.intro", intro)])) ∧ (¬intro ≠ .none → Rest s)
theorem intro_iff {i w s y} : IntroAt i w s y ↔ y = introP i w s := by
  unfold introP sv; simp only [bind_run, ask_run, ite_run, set_run, then_ok, pure_run]
  exact on_iff fun _ _ => if_iff (get_iff fun _ => if_iff (on_iff fun _ _ => Iff.rfl) Iff.rfl) (get_iff fun _ => if_iff (on_iff fun _ _ => Iff.rfl) Iff.rfl)
/-- Within interact: a block is asked for and run; a KeyboardInterrupt is told; an EOFError is told, and interact is over. -/
def InteractTurn (stop : V) (w : World) (s : S) (r : R (V ⊕ V)) : Prop := Or (w.ask "self._get_input" [] s [(cs "prompt", st ">>> "), (cs "state", st "interact")]) ["KeyboardInterrupt", "EOFError"] r
  (fun e s => (e.is "KeyboardInterrupt" = true → On (w.ask "self.message" [st "\nKeyboardInterrupt"] s) r fun _ s => r = (.ok (.inl stop), s)) ∧
    (¬e.is "KeyboardInterrupt" = true → On (w.ask "self.message" [st "\n*exit from pdb interact command*"] s) r fun _ s => r = (.ok (.inl stop), s.put [(cs "self._interact_state", .none)])))
  fun v s => On (w.ask "self._run_in_python_repl" [v] s) r fun _ s => r = (.ok (.inl stop), s)
theorem interactTurn_iff {v w s r} : InteractTurn v w s r ↔ r = interactTurn v w s := by
  unfold interactTurn; simp only [bind_run, try_run, ask_run, ite_run, set_run, else_then, else_ok, then_else, then_ite, then_then, then_ok, pure_run]
  exact or_iff (fun _ _ => if_iff (on_iff fun _ _ => Iff.rfl) (on_iff fun _ _ => Iff.rfl)) fun _ _ => on_iff fun _ _ => Iff.rfl
/-- An empty queue gets one command: what the client replies to the prompt, with the state 'commands' while commands are defined, else 'pdb'; EOF for an EOFError. -/
def FilledAt (w : World) (s : S) (x : R V) : Prop := Own s "self.cmdqueue" x fun q => (q.truth = false →
    let Puts (v : V) (s : S) : Prop := Own s "self.cmdqueue" x fun q => IsList q s x fun l => x = (.ok .none, s.put [(cs "self.cmdqueue", V.list (l ++ [v]))])
    Tried (fun z : R V => Own s "self.commands_defining" z fun d => Own s "self.prompt" z fun p => z = w.ask "self._get_input" [] s [(cs "prompt", p), (cs "state", if d.truth = true then st "commands" else st "pdb")]) ["EOFError"] x
      (fun _ s => Puts (st "EOF") s) fun v s => Puts v s) ∧ (¬q.truth = false → x = (.ok .none, s))
theorem filled_iff {w s x} : FilledAt w s x ↔ x = fillQueue w s := by
  unfold fillQueue sv; simp only [bind_run, try_run, ask_run, ite_run, set_run, then_else, then_ok, pure_run]
  exact get_iff fun _ => if_iff (tried_iff (fun _ => get_iff fun _ => get_iff fun _ => Iff.rfl) (fun _ _ => get_iff fun _ => isList_iff fun _ => Iff.rfl) fun _ _ => get_iff fun _ => isList_iff fun _ => Iff.rfl) Iff.rfl
/-- One turn: the loop is over when the last command gave something that is true. Else, outside of interact, the first command of the queue is taken off and goes through precmd, onecmd and postcmd. -/
def ServerTurn (stop : V) (w : World) (s : S) (r : R (V ⊕ V)) : Prop := (stop.truth = true → r = (.ok (.inr .none), s)) ∧ (¬stop.truth = true → Own s "self._interact_state" r fun i => (i ≠ .none → InteractTurn stop w s r) ∧ (¬i ≠ .none →
  Step (FilledAt w s) r fun _ s => Own s "self.cmdqueue" r fun q => IsList q s r fun l => (l = [] → r = (.error (builtinX "IndexError" ["LookupError"] (cs "pop from empty list")), s)) ∧ ∀ a rest, l = a :: rest →
    On (w.ask "self.precmd" [a] (s.put [(cs "self.cmdqueue", V.list rest)])) r fun line s => On (w.ask "self.onecmd" [line] s) r fun v s => On (w.ask "self.postcmd" [v, line] s) r fun v s => r = (.ok (.inl v), s)))
theorem serverTurn_iff {v w s r} : ServerTurn v w s r ↔ r = serverTurn v w s := by
  unfold serverTurn popQueue sv; simp only [bind_run, ask_run, ite_run, pure_run, then_then]
  refine if_iff Iff.rfl (get_iff fun _ => if_iff interactTurn_iff (step_iff (fun _ => filled_iff) fun _ s => get_iff fun _ => isList_iff fun l => ?_))
  cases l with
  | nil => exact ⟨fun l => l.1 rfl, fun l => ⟨fun _ => l, fun _ _ q => by cases q⟩⟩
  | cons a t =>
    simp only [bind_run, set_run, then_ok, pure_run]
    have k := @on_iff V (V ⊕ V) (w.ask "self.precmd" [a] (s.put [(cs "self.cmdqueue", V.list t)])) r _ _ fun line s => on_iff (r := w.ask "self.onecmd" [line] s) fun v s => on_iff (r := w.ask "self.postcmd" [v, line] s) fun v s => Iff.rfl (a := r = (.ok (.inl v), s))
    exact ⟨fun l => k.1 (l.2 a t rfl), fun l => ⟨fun q => (by cases q), fun _ _ q => by cases q; exact k.2 l⟩⟩
def ServerLoopLaw (p : Nat → V → World → S → Option (R V)) : Prop := ∀ i w s, Fin (fun n => p n i w s) fun y => Step (IntroAt i w s) y fun _ s => ∃ z r, Turns ServerTurn w .none s z r ∧ On r y fun _ s => On (w.ask "self.postloop" [] s) y fun _ s => y = (.ok .none, s)
theorem serverLoop_proven : ServerLoopLaw (fun n i => serverLoop n i) := fun i w s => by
  unfold serverLoop
  exact fin_step (fun _ => intro_iff) fun _ s => fin_loop (t := serverTurn) (P := ServerTurn) (k := fun _ r => Then r fun _ s => Then (w.call ⟨cs "self.postloop", [], []⟩ s) fun _ s => (.ok V.none, s)) (K := fun (y : R V) _ r => On r y fun _ s => On (w.ask "self.postloop" [] s) y fun _ s => y = (.ok .none, s))
    (fun _ _ _ _ => serverTurn_iff) fun _ _ _ => on_iff fun _ _ => on_iff fun _ _ => Iff.rfl

/-! ### The other methods -/
/-- `detach`: quitting is over; an instance that owns the file is no longer the last one, and the file is closed, where an OSError is passed over. -/
def DetachAt (w : World) (s : S) (y : R V) : Prop := let s1 := s.put [(cs "self.quitting", .bool false)]
  Own s1 "self._owns_sockfile" y fun o => (o.truth = true → Tried (fun x : R V => let s2 := s1.put [(cs "Pdb._last_pdb_instance", .none)]; Own s2 "self._sockfile" x fun f => On (w.ask "close" [f] s2) x fun _ s => x = (.ok .none, s)) ["OSError"] y
    (fun _ s => y = (.ok .none, s)) fun v s => y = (.ok v, s)) ∧ (¬o.truth = true → y = (.ok .none, s1))
theorem detach_iff {w s y} : DetachAt w s y ↔ y = detachP w s := by
  unfold detachP sv; simp only [bind_run, ask_run, ite_run, set_run, then_ok, try_run]
  exact get_iff fun _ => if_iff (tried_iff (fun _ => get_iff fun _ => on_iff fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) fun _ _ => Iff.rfl) Iff.rfl
def PostloopAt (w : World) (s : S) (y : R V) : Prop := On (w.ask "super().postloop" [] s) y fun _ s => Own s "self.quitting" y fun q => (q.truth = true → On (w.ask "self.detach" [] s) y fun _ s => y = (.ok .none, s)) ∧ (¬q.truth = true → y = (.ok .none, s))
theorem postloop_iff {w s y} : PostloopAt w s y ↔ y = serverPostloop w s := by
  unfold serverPostloop sv; simp only [bind_run, ask_run, ite_run]; exact on_iff fun _ _ => get_iff fun _ => if_iff (on_iff fun _ _ => Iff.rfl) Iff.rfl
/-- The names of the commands are forgotten, and then the method of Pdb does its work and gives the answer. -/
def ClearAt (name : String) (arg : V) (w : World) (s : S) (y : R V) : Prop := y = w.ask ("super()." ++ name) [arg] (s.put [(cs "self._command_name_cache", .nil)])
theorem clear_iff {n a w s y} : ClearAt n a w s y ↔ y = clearing n a w s := Iff.rfl
def ServerHelpAt (arg : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "self._send" [] s [(cs "help", arg)]) y fun _ s => y = (.ok .none, s)
theorem serverHelp_iff {a w s y} : ServerHelpAt a w s y ↔ y = serverHelp a w s := on_iff fun _ _ => Iff.rfl
/-- `_interact_displayhook`: nothing for None; else the repr is told, and then the object is builtins._ -/
def HookAt (obj : V) (w : World) (s : S) (y : R V) : Prop := (obj ≠ .none → On (w.ask "repr" [obj] s) y fun t s => On (w.ask "self.message" [t] s) y fun _ s => y = (.ok .none, s.put [(cs "builtins._", obj)])) ∧ (¬obj ≠ .none → y = (.ok .none, s))
theorem hook_iff {o w s y} : HookAt o w s y ↔ y = interactHook o w s := by
  unfold interactHook; simp only [bind_run, ask_run, ite_run, set_run, then_ok]; exact if_iff (on_iff fun _ _ => on_iff fun _ _ => Iff.rfl) Iff.rfl
/-- What interact keeps at n, a KeyError without it -/
def KeptAt {β : Type} (n : String) (s : S) (y : R β) (K : V → Prop) : Prop := Own s "self._interact_state" y fun d => IsNames d s y fun l => (l.lookup (cs n) = none → y = (.error (noKey (cs n)), s)) ∧ ∀ v, l.lookup (cs n) = some v → K v
theorem kept_iff {β : Type} {n s} {y : R β} {K} {k : V → S → R β} {w} (h : ∀ v, K v ↔ y = k v s) : KeptAt n s y K ↔ y = Then (stateItem n w s) k := by
  unfold stateItem sv; simp only [bind_run, then_then]
  refine get_iff fun _ => isNames_iff fun l => ?_
  unfold item1; cases l.lookup (cs n) with
  | none => exact ⟨fun l => l.1 rfl, fun l => ⟨fun _ => l, fun _ q => by cases q⟩⟩
  | some v => exact ⟨fun l => (h v).1 (l.2 v rfl), fun l => ⟨fun q => (by cases q), fun _ q => by cases q; exact (h v).2 l⟩⟩
/-- `_run_in_python_repl`: an AssertionError outside of interact. Else, with the hook of this object as sys.displayhook, the lines with a line end are compiled and run with the names of interact; a block that is not complete is a SyntaxError; whatever is raised is told by _error_exc. The hook that was there is set again, whatever happens. -/
def ReplAt (lines : T) (w : World) (s : S) (y : R V) : Prop := Own s "self._interact_state" y fun i => (i.truth = false → y = (.error (builtinX "AssertionError" []), s)) ∧ (¬i.truth = false →
  ∀ r s2, Tried (fun x : R V => let s := s.put [(cs "sys.displayhook", .meth (cs "_interact_displayhook"))]; KeptAt "compiler" s x fun c => On (w.ask "compiler" [c, .str (lines ++ cs "\n")] s) x fun code s =>
      (code = .none → x = (.error (builtinX "SyntaxError" [] (cs "Incomplete command")), s)) ∧ (¬code = .none → KeptAt "ns" s x fun ns => On (w.ask "exec" [code, ns] s) x fun _ s => x = (.ok .none, s))) ["BaseException"] (r, s2)
    (fun e s => On (w.ask "self._error_exc" [] s (handling e)) (r, s2) fun _ s => (r, s2) = (.ok .none, s)) (fun v s => (r, s2) = (.ok v, s)) → y = (r, s2.put [(cs "sys.displayhook", sysV s "sys.displayhook")]))
theorem repl_iff {l w s y} : ReplAt l w s y ↔ y = runInRepl l w s := by
  unfold runInRepl sv; simp only [bind_run, ite_run, raise_run, getS, then_ok]
  refine get_iff fun _ => if_iff Iff.rfl ?_
  refine fin_puts (m := tryX (replBlock l) ["BaseException"] fun e => do let _ ← errorExc e; return .none) (P := fun x : R V => Tried _ ["BaseException"] x (fun e s => On (w.ask "self._error_exc" [] s (handling e)) x fun _ s => x = (.ok .none, s)) fun v s => x = (.ok v, s)) fun x => ?_
  unfold replBlock; simp only [try_run, bind_run, ask_run, set_run, then_ok, ite_run, raise_run]
  exact tried_iff (fun _ => kept_iff fun _ => on_iff fun _ _ => if_iff Iff.rfl (kept_iff fun _ => on_iff fun _ _ => Iff.rfl)) (fun _ _ => on_iff fun _ _ => Iff.rfl) fun _ _ => Iff.rfl
/-- `do_interact`: it is told, and interact keeps a new compiler and the globals with the locals over them. -/
def StartAt (w : World) (s : S) (y : R V) : Prop := On (w.ask "self.message" [st "*pdb interact start*"] s) y fun _ s => On (w.ask "codeop.CommandCompiler" [] s) y fun c s => FrameAt "f_globals" w s y fun g s => IsNames g s y fun g => FrameAt "f_locals" w s y fun l s => IsNames l s y fun l =>
  y = (.ok .none, s.put [(cs "self._interact_state", dictV [(cs "compiler", c), (cs "ns", dictV (merged g l))])])
theorem start_iff {a w s y} : StartAt w s y ↔ y = serverInteract a w s := by
  unfold serverInteract; simp only [bind_run, ask_run, set_run, then_ok]
  exact on_iff fun _ _ => on_iff fun _ _ => frame_iff fun _ _ => isNames_iff fun _ => frame_iff fun _ _ => isNames_iff fun _ => Iff.rfl
def NewServerAt (w : World) (s : S) (y : R V) : Prop := Own s "self._sockfile" y fun f => Own s "self.colorize" y fun c => y = w.ask "_PdbServer" [f] s [(cs "owns_sockfile", .bool false), (cs "colorize", c)]
theorem newServer_iff {w s y} : NewServerAt w s y ↔ y = newServer w s := by unfold newServer sv; simp only [bind_run, ask_run]; exact get_iff fun _ => get_iff fun _ => Iff.rfl
/-- `_prompt_for_confirmation`: the reply; the default for an EOFError and a KeyboardInterrupt -/
def ConfirmAt (prompt default : V) (w : World) (s : S) (y : R V) : Prop := Or (w.ask "self._get_input" [] s [(cs "prompt", prompt), (cs "state", st "confirm")]) ["EOFError", "KeyboardInterrupt"] y (fun _ s => y = (.ok default, s)) fun v s => y = (.ok v, s)
theorem confirm_iff {p d w s y} : ConfirmAt p d w s y ↔ y = confirmP p d w s := by unfold confirmP; rw [try_run]; exact or_iff (fun _ _ => Iff.rfl) fun _ _ => Iff.rfl
def NoRunAt (w : World) (s : S) (y : R V) : Prop := On (w.ask "self.error" [st "remote PDB cannot restart the program"] s) y fun _ s => y = (.ok .none, s)
theorem noRun_iff {a w s y} : NoRunAt w s y ↔ y = serverRun a w s := on_iff fun _ _ => Iff.rfl
/-- `_error_exc`: that of Pdb, with its answer; within interact a SystemExit ends interact before it, and this is told behind it. -/
def ExcAt (w : World) (s : S) (y : R V) : Prop := Own s "self._interact_state" y fun i => (i.truth = true → On (w.ask "sys.exception" [] s) y fun e s => On (w.ask "isinstance SystemExit" [e] s) y fun b s =>
    (b.truth = true → On (w.ask "super()._error_exc" [] (s.put [(cs "self._interact_state", .none)])) y fun v s => On (w.ask "self.message" [st "*exit from pdb interact command*"] s) y fun _ s => y = (.ok v, s)) ∧
    (¬b.truth = true → y = w.ask "super()._error_exc" [] s)) ∧ (¬i.truth = true → y = w.ask "super()._error_exc" [] s)
theorem exc_iff {w s y} : ExcAt w s y ↔ y = serverExc w s := by
  unfold serverExc sv; simp only [bind_run, ask_run, ite_run, set_run, then_ok]
  exact get_iff fun _ => if_iff (on_iff fun _ _ => on_iff fun _ _ => if_iff (on_iff fun _ _ => on_iff fun _ _ => Iff.rfl) Iff.rfl) Iff.rfl
/-- `default`: one '!' at the start is taken off, and a line end put behind it; default of Pdb gets this when it compiles to code; a block that is not complete is a SyntaxError; whatever is raised is told by _error_exc, with the answer None. -/
def ServerDefaultAt (line : T) (w : World) (s : S) (y : R V) : Prop := ∀ c, ((∃ r, line = 33 :: r ∧ c = r ++ cs "\n") ∨ (line.head? ≠ some 33 ∧ c = line ++ cs "\n")) →
  Tried (fun x : R V => On (w.ask "codeop.compile_command" [.str c, st "<stdin>", st "single"] s) x fun v s => (v = .none → x = (.error (builtinX "SyntaxError" [] (cs "Incomplete command")), s)) ∧ (¬v = .none → x = w.ask "super().default" [.str c] s)) ["BaseException"] y
    (fun e s => On (w.ask "self._error_exc" [] s (handling e)) y fun _ s => y = (.ok .none, s)) fun v s => y = (.ok v, s)
theorem serverDefault_iff {l w s y} : ServerDefaultAt l w s y ↔ y = serverDefault l w s := by
  unfold serverDefault
  generalize hc : (if l.take 1 = [33] then l.drop 1 else l) ++ [10] = c0
  have h1 : ∀ c, ((∃ r, l = 33 :: r ∧ c = r ++ cs "\n") ∨ (l.head? ≠ some 33 ∧ c = l ++ cs "\n")) ↔ c = c0 := fun c => by
    subst hc; show ((∃ r, l = 33 :: r ∧ c = r ++ [10]) ∨ (l.head? ≠ some 33 ∧ c = l ++ [10])) ↔ _
    cases l with
    | nil => simp
    | cons a r => by_cases h : a = 33
                  · subst h; simp
                  · simp [h]
  simp only [try_run, bind_run, ask_run, ite_run, raise_run]
  have k := @tried_iff V V (fun x : R V => On (w.ask "codeop.compile_command" [.str c0, st "<stdin>", st "single"] s) x fun v s => (v = .none → x = (.error (builtinX "SyntaxError" [] (cs "Incomplete command")), s)) ∧ (¬v = .none → x = w.ask "super().default" [.str c0] s)) _ ["BaseException"] y
    (fun e s => On (w.ask "self._error_exc" [] s (handling e)) y fun _ s => y = (.ok .none, s)) (fun v s => y = (.ok v, s)) _ _ (fun _ => on_iff fun _ _ => if_iff Iff.rfl Iff.rfl) (fun _ _ => on_iff fun _ _ => Iff.rfl) fun _ _ => Iff.rfl
  exact ⟨fun h => k.1 (h c0 ((h1 c0).2 rfl)), fun h c q => by rw [(h1 c).1 q]; exact k.2 h⟩

/-! ### _start_signal_listener -/
/-- An event, a connection to the address with a timeout of 5, and a daemon thread for listener with this socket; stop_thread is registered before the thread starts. -/
def ListenerAt (address : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "threading.Event" [] s) y fun _ s => On (w.ask "socket.create_connection" [address] s [(cs "timeout", .int 5)]) y fun c s =>
  On (w.ask "threading.Thread" [] s [(cs "target", .meth (cs "listener")), (cs "args", V.list [c]), (cs "daemon", .bool true)]) y fun t s => On (w.ask "atexit.register" [.meth (cs "stop_thread")] s) y fun _ s => On (w.ask "start" [t] s) y fun _ s => y = (.ok .none, s)
theorem listener_iff {a w s y} : ListenerAt a w s y ↔ y = startListener a w s := on_iff fun _ _ => on_iff fun _ _ => on_iff fun _ _ => on_iff fun _ _ => on_iff fun _ _ => Iff.rfl
/-- One turn of listener: over when the event is set, and at the end of the data; none for a timeout; else a SIGINT -/
def ListenTurn (e sock : V) (_ : Unit) (w : World) (s : S) (r : R (Unit ⊕ V)) : Prop := On (w.ask "is_set" [e] s) r fun b s => (b.truth = true → r = (.ok (.inr .none), s)) ∧ (¬b.truth = true →
  Or (w.ask "recv" [sock, .int 1024] s) ["TimeoutError"] r (fun _ s => r = (.ok (.inl ()), s)) fun d s => (d = V.list [.meth (cs "bytes"), .str []] → r = (.ok (.inr .none), s)) ∧
    (¬d = V.list [.meth (cs "bytes"), .str []] → On (w.ask "signal.raise_signal" [.int 2] s) r fun _ s => r = (.ok (.inl ()), s)))
theorem listenTurn_iff {e c u w s r} : ListenTurn e c u w s r ↔ r = listenTurn e c u w s := by
  unfold listenTurn; simp only [bind_run, ask_run, ite_run, try_run, else_then, else_ok, then_else, then_ok, pure_run]
  exact on_iff fun _ _ => if_iff Iff.rfl (or_iff (fun _ _ => Iff.rfl) fun _ _ => if_iff Iff.rfl (on_iff fun _ _ => Iff.rfl))
theorem fin_map {α β : Type} {f : Nat → Option (R α)} {A : R α → Prop} {g : R α → R β} {K : R β → R α → Prop} (h : Fin f A) (k : ∀ y x, K y x ↔ y = g x) : Fin (fun n => (f n).map g) (fun y => ∃ x, A x ∧ K y x) := by
  constructor
  · rintro y ⟨x, a, b⟩; obtain ⟨n, hn⟩ := h.1 x a; exact ⟨n, fun m hm => by show (f m).map g = _; rw [hn m hm, (k y x).1 b]; rfl⟩
  · intro n y e
    change (f n).map g = _ at e
    cases hf : f n with
    | none => rw [hf] at e; cases e
    | some x => rw [hf] at e; cases e; exact ⟨x, h.2 n x hf, (k _ _).2 rfl⟩
/-- listener: the socket gets a timeout of 0.25 and is shut for writing, then come the turns; it is closed behind them, whatever happened. -/
def ListenLaw (p : Nat → V → V → World → S → Option (R V)) : Prop := ∀ e c w s, Fin (fun n => p n e c w s) fun y => ∃ x : R V, (Step (fun z => On (w.ask "settimeout" [c, .meth (cs "0.25")] s) z fun _ s => z = w.ask "shutdown" [c, .int 1] s) x fun _ s =>
  ∃ z r, Turns (ListenTurn e c) w () s z r ∧ x = r) ∧ On (w.ask "close" [c] x.2) y fun _ s => y = (x.1, s)
theorem listen_proven : ListenLaw listener := fun e c w s => by
  unfold listener
  exact fin_map (g := fun r => Then (w.call ⟨cs "close", [c], []⟩ r.2) fun _ s => (r.1, s)) (K := fun y x => On (w.ask "close" [c] x.2) y fun _ s => y = (x.1, s))
    (fin_step (fun _ => on_iff fun _ _ => Iff.rfl) fun _ s => fin_loop (k := fun _ r => r) (K := fun y _ r => y = r) (fun _ _ _ _ => listenTurn_iff) fun _ _ _ => Iff.rfl) fun _ _ => on_iff fun _ _ => Iff.rfl
def StopAt (e thread : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "set" [e] s) y fun _ s => On (w.ask "join" [thread] s) y fun _ s => y = (.ok .none, s)
theorem stop_iff {e t w s y} : StopAt e t w s y ↔ y = stopThread e t w s := on_iff fun _ _ => on_iff fun _ _ => Iff.rfl

/-! ### Each argument given or left out -/
/-- The defaults of `__init__`: no address, owns_sockfile True, colorize False -/
def ServerInitArgs (p : V → Option V → Option V → Option V → Names → M V) : Prop := ∀ f signal owns colorize kw a b c, Arg signal .none a → Arg owns (.bool true) b → Arg colorize (.bool false) c → ∀ w s, ServerInitAt f a b c kw w s (p f signal owns colorize kw w s)
/-- That of `message`: a line end -/
def ServerMessageArgs (p : V → Option T → M V) : Prop := ∀ m tail e, Arg tail (cs "\n") e → ∀ w s, ToldAt m e "info" w s (p m tail w s)
/-- That of `cmdloop`: None -/
def ServerLoopArgs (p : Nat → Option V → World → S → Option (R V)) : Prop := ∀ intro i, Arg intro .none i → ∀ w s, Fin (fun n => p n intro w s) fun y => Step (IntroAt i w s) y fun _ s => ∃ z r, Turns ServerTurn w .none s z r ∧ On r y fun _ s => On (w.ask "self.postloop" [] s) y fun _ s => y = (.ok .none, s)
theorem serverInitArgs_proven : ServerInitArgs serverInitA := fun _ _ _ _ _ _ _ _ h1 h2 h3 _ _ => by rw [arg_iff.1 h1, arg_iff.1 h2, arg_iff.1 h3]; exact serverInit_iff.2 rfl
theorem serverMessageArgs_proven : ServerMessageArgs serverMessageA := fun _ _ _ h _ _ => by rw [arg_iff.1 h]; exact message_iff.2 rfl
theorem serverLoopArgs_proven : ServerLoopArgs serverLoopA := fun _ _ h w s => by rw [arg_iff.1 h]; exact serverLoop_proven _ w s
end PyLean.TextLibs.Pdb.Out
