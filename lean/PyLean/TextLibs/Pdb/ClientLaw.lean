import PyLean.TextLibs.Pdb.Client
import PyLean.TextLibs.Pdb.ServerLaw
import PyLean.TextLibs.Bd.StackLaw

/-! The laws of _PdbClient, _connect and attach -/

namespace PyLean.TextLibs.Pdb.Out

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-- An attribute of the client, by name -/
abbrev Mine {β : Type} (s : S) (n : String) (y : R β) (K : V → Prop) : Prop := Get s n "_PdbClient" y K
def stop : X := ⟨[cs "KeyboardInterrupt", cs "BaseException", cs "object"], []⟩
/-- A bytes object: the name of its type and its bytes -/
def bytesOf' (t : T) : V := V.list [.meth (cs "bytes"), .str t]
def IsBytes {β : Type} (v : V) (s : S) (y : R β) (K : T → Prop) : Prop := (∀ t, v = bytesOf' t → K t) ∧ ((∀ t, v ≠ bytesOf' t) → y = (.error badShape, s))
theorem bytesOf_iff {v t} : bytesOf v = some t ↔ v = bytesOf' t := by
  unfold bytesOf bytesOf' V.list V.list V.list
  split
  · rename_i n u
    by_cases h : n = cs "bytes"
    · subst h; simp only [if_true, Option.some.injEq, V.cons.injEq, V.str.injEq, true_and, and_true]
    · simp only [if_neg h, V.cons.injEq, V.meth.injEq, h, false_and]; exact ⟨fun q => (by cases q), fun q => q.elim⟩
  · rename_i h; exact ⟨fun q => (by cases q), fun q => absurd q (h _ _)⟩
theorem isBytes_iff {β : Type} {v} {s : S} {y : R β} {K} {k : T → S → R β} {w} (h : ∀ t, K t ↔ y = k t s) : IsBytes v s y K ↔ y = Then (bytesM v w s) k := by
  unfold IsBytes bytesM
  cases e : bytesOf v with
  | some t =>
    have q := bytesOf_iff.1 e
    exact ⟨fun l => (h t).1 (l.1 t q), fun l => ⟨fun u hu => (by have := (bytesOf_iff.2 hu).symm.trans e; cases this; exact (h t).2 l), fun n => absurd q (n t)⟩⟩
  | none => exact ⟨fun l => l.2 fun t q => (by rw [bytesOf_iff.2 q] at e; cases e), fun l => ⟨fun u hu => (by rw [bytesOf_iff.2 hu] at e; cases e), fun _ => l⟩⟩
theorem put_same (s : S) (n a b) : (s.put [(n, a)]).put [(n, b)] = s.put [(n, b)] := by
  unfold S.put; simp only [List.foldl_cons, List.foldl_nil]; congr 1; funext m; split <;> rfl
/-- What a step gives, and then F, whatever this step gave; an exception of F takes the place of the result. -/
def Ends {α : Type} (P : R α → Prop) (F : S → R V) (y : R α) : Prop := ∀ r s, P (r, s) → On (F s) y fun _ s => y = (r, s)
theorem ends_iff {α : Type} {P : R α → Prop} {m : M α} {w s} {y : R α} {F : S → R V} {f : M Unit} (h : ∀ x, P x ↔ x = m w s) (hf : ∀ s, f w s = Then (F s) fun _ s => (.ok (), s)) : Ends P F y ↔ y = finally_ m f w s := by
  unfold finally_; rcases hm : m w s with ⟨r, s1⟩; rw [hm] at h; simp only [hf, then_then, then_ok]
  exact ⟨fun k => (on_iff fun _ _ => Iff.rfl).1 (k r s1 ((h _).2 rfl)), fun k _ _ q => by have := (h _).1 q; cases this; exact (on_iff fun _ _ => Iff.rfl).2 k⟩
/-- A sum of two kinds of answers -/
theorem sum_iff {α γ β : Type} {a : α ⊕ γ} {y : R β} {A : α → Prop} {B : γ → Prop} {f : α → R β} {g : γ → R β} (h1 : ∀ x, A x ↔ y = f x) (h2 : ∀ x, B x ↔ y = g x) :
    ((∀ x, a = .inl x → A x) ∧ ∀ x, a = .inr x → B x) ↔ y = match a with | .inl x => f x | .inr x => g x := by
  cases a with
  | inl x => exact ⟨fun l => (h1 x).1 (l.1 x rfl), fun l => ⟨fun _ q => (by cases q; exact (h1 x).2 l), fun _ q => by cases q⟩⟩
  | inr x => exact ⟨fun l => (h2 x).1 (l.2 x rfl), fun l => ⟨fun _ q => (by cases q), fun _ q => by cases q; exact (h2 x).2 l⟩⟩
theorem opt_iff {α β : Type} {a : Option α} {y : R β} {A : α → Prop} {B : Prop} {f : α → R β} {g : R β} (h1 : ∀ x, A x ↔ y = f x) (h2 : B ↔ y = g) :
    ((∀ x, a = some x → A x) ∧ (a = none → B)) ↔ y = match a with | some x => f x | none => g := by
  cases a with
  | some x => exact ⟨fun l => (h1 x).1 (l.1 x rfl), fun l => ⟨fun _ q => (by cases q; exact (h1 x).2 l), fun q => by cases q⟩⟩
  | none => exact ⟨fun l => h2.1 (l.2 rfl), fun l => ⟨fun _ q => (by cases q), fun _ => h2.2 l⟩⟩

/-! ### The object and what it sends -/
/-- `__init__`: what is kept before a new Pdb is made, and what behind it: no commands, no matches, the state 'dumb', no failed write -/
def ClientInitAt (pid sock interrupt : V) (w : World) (s : S) (y : R V) : Prop :=
  On (w.ask "Pdb" [] (s.put [(cs "self.pid", pid), (cs "self.read_buf", bytesOf' []), (cs "self.signal_read", .none), (cs "self.signal_write", .none), (cs "self.sigint_received", .bool false), (cs "self.raise_on_sigint", .bool false),
    (cs "self.server_socket", sock), (cs "self.interrupt_sock", interrupt)])) y fun p s =>
  y = (.ok .none, s.put [(cs "self.pdb_instance", p), (cs "self.pdb_commands", V.list [.meth (cs "set")]), (cs "self.completion_matches", .nil), (cs "self.state", st "dumb"), (cs "self.write_failed", .bool false), (cs "self.multiline_block", .bool false)])
theorem clientInit_iff {a b c w s y} : ClientInitAt a b c w s y ↔ y = clientInit a b c w s := by
  unfold clientInit; simp only [bind_run, puts_run, then_ok, ask_run]; exact on_iff fun _ _ => Iff.rfl
/-- What the client may send: a reply, one of the two signals, or a request to complete -/
def Sendable (v : V) : Prop := (∃ t, Has v "reply" (.str t)) ∨ Has v "signal" (st "EOF") ∨ Has v "signal" (st "INT") ∨ ∃ t l b e, Wants v t l b e
def ClientValidAt (l : Names) (w : World) (s : S) (y : R V) : Prop := (Sendable (dictV l) → y = (.ok .none, s)) ∧ (¬Sendable (dictV l) → On (w.ask "format" [dictV l] s) y fun t s => IsText t s y fun t =>
  y = (.error (builtinX "AssertionError" [] (cs "PDB message doesn't follow the schema! " ++ t)), s))
theorem clientValid_iff {l w s y} : ClientValidAt l w s y ↔ y = clientValid l w s := by
  classical
  have a1 : (strAt (dictV l) "reply").isSome = true ↔ ∃ t, Has (dictV l) "reply" (.str t) := by simp only [Option.isSome_iff_exists, strAt_iff]
  have a2 : ∀ x, fieldOf (dictV l) "signal" = some x ↔ Has (dictV l) "signal" x := fun x => has_iff.symm
  have a4 : (completeAsk (dictV l)).isSome = true ↔ ∃ t x b e, Wants (dictV l) t x b e := by
    rw [Option.isSome_iff_exists]
    exact ⟨fun ⟨⟨t, x, b, e⟩, h⟩ => ⟨t, x, b, e, asks_iff.1 h⟩, fun ⟨t, x, b, e, h⟩ => ⟨_, asks_iff.2 h⟩⟩
  have e : clientValid l w s = if Sendable (dictV l) then (.ok .none, s) else Then (w.ask "format" [dictV l] s) fun t s => Then (text t w s) fun t s => (.error (builtinX "AssertionError" [] (cs "PDB message doesn't follow the schema! " ++ t)), s) := by
    unfold clientValid Sendable; simp only [ite_run, a1, a2, a4, pure_run]
    by_cases a : ∃ t, Has (dictV l) "reply" (.str t)
    · simp only [a, if_true, true_or]
    by_cases b : Has (dictV l) "signal" (st "EOF")
    · simp only [b, if_true, true_or, or_true, ite_self]
    by_cases c : Has (dictV l) "signal" (st "INT")
    · simp only [c, if_true, true_or, or_true, ite_self]
    by_cases d : ∃ t x b e, Wants (dictV l) t x b e
    · simp only [d, if_true, or_true, ite_self]
    · simp only [a, b, c, d, if_false, or_self]; rfl
  rw [e]; exact if_iff Iff.rfl (on_iff fun _ _ => isText_iff fun _ => Iff.rfl)
/-- `_send`: the dict is checked, and its JSON with a line end goes to the server; for an OSError of that write_failed is set. -/
def ClientSendAt (l : Names) (w : World) (s : S) (y : R V) : Prop := On (w.ask "self._ensure_valid_message" [dictV l] s) y fun _ s => On (w.ask "json.dumps" [dictV l] s) y fun p s => IsText p s y fun p =>
  Mine s "self.server_socket" y fun f => Or (w.ask "sendall" [f, bytesOf' (p ++ cs "\n")] s) ["OSError"] y (fun _ s => y = (.ok .none, s.put [(cs "self.write_failed", .bool true)])) fun _ s => y = (.ok .none, s)
theorem own_not (n : String) (c) : ["OSError"].any (noAttr (cs n) c).is = false := by
  have h1 : (cs "OSError" == cs "AttributeError") = false := by decide
  have h2 : (cs "OSError" == cs "Exception") = false := by decide
  have h3 : (cs "OSError" == cs "BaseException") = false := by decide
  have h4 : (cs "OSError" == cs "object") = false := by decide
  simp only [X.is, noAttr, builtinX, List.any_cons, List.any_nil, Bool.or_false, List.map_nil, List.cons_append, List.nil_append, List.contains_cons, List.contains_nil, h1, h2, h3, h4]
theorem clientSend_iff {l w s y} : ClientSendAt l w s y ↔ y = clientSend l w s := by
  unfold clientSend cl; simp only [bind_run, ask_run, try_run, set_run, then_ok]
  refine on_iff fun _ _ => on_iff fun _ s => isText_iff fun p => ?_
  have k : Else (Then (getA (cs "self.server_socket") "_PdbClient" w s) fun a s => Then (w.ask "sendall" [a, bytesV (p ++ [10])] s) fun _ s => ((.ok V.none, s) : R V)) ["OSError"] (fun _ s => (.ok V.none, s.put [(cs "self.write_failed", .bool true)])) (fun a s => (.ok a, s)) =
      Then (getA (cs "self.server_socket") "_PdbClient" w s) fun f s => Else (w.ask "sendall" [f, bytesOf' (p ++ cs "\n")] s) ["OSError"] (fun _ s => (.ok V.none, s.put [(cs "self.write_failed", .bool true)])) fun _ s => (.ok V.none, s) := by
    unfold getA
    cases s.attrs (cs "self.server_socket") with
    | none => simp only [then_error, Else, own_not, Bool.false_eq_true, if_false]
    | some v => simp only [then_ok, else_then]; rfl
  exact (get_iff (w := w) fun _ => or_iff (fun _ _ => Iff.rfl) fun _ _ => Iff.rfl).trans (by rw [← k]; exact Iff.rfl)
/-- `send_interrupt`: with an interrupt socket the byte 2, SIGINT, to this; else os.kill with the pid and 2 -/
def SendInterruptAt (w : World) (s : S) (y : R V) : Prop := Mine s "self.interrupt_sock" y fun i => (i ≠ .none → On (w.ask "sendall" [i, bytesOf' [2]] s) y fun _ s => y = (.ok .none, s)) ∧
  (¬i ≠ .none → Mine s "self.pid" y fun p => On (w.ask "os.kill" [p, .int 2] s) y fun _ s => y = (.ok .none, s))
theorem sendInterrupt_iff {w s y} : SendInterruptAt w s y ↔ y = sendInterrupt w s := by
  unfold sendInterrupt cl; simp only [bind_run, ask_run, ite_run]
  exact get_iff fun _ => if_iff (on_iff fun _ _ => Iff.rfl) (get_iff fun _ => on_iff fun _ _ => Iff.rfl)

/-! ### _readline -/
/-- A SIGINT that waited: it is taken off, and a KeyboardInterrupt. -/
def Stops {α : Type} (s : S) (y : R α) : Prop := y = (.error stop, s.put [(cs "self.sigint_received", .bool false)])
def ReadlineStart (w : World) (s : S) (y : R V) : Prop := Mine s "self.sigint_received" y fun i => (i.truth = true → Stops s y) ∧ (¬i.truth = true →
  On (w.ask "selectors.DefaultSelector" [] s) y fun sel s => Mine s "self.signal_read" y fun a => On (w.ask "register" [sel, a, .int 1] s) y fun _ s => Mine s "self.server_socket" y fun b => On (w.ask "register" [sel, b, .int 1] s) y fun _ s => y = (.ok sel, s))
theorem interrupted_run {α : Type} (w s) : (interrupted : M α) w s = (.error stop, s.put [(cs "self.sigint_received", .bool false)]) := rfl
theorem readlineStart_iff {w s y} : ReadlineStart w s y ↔ y = readlineStart w s := by
  unfold readlineStart cl; simp only [bind_run, ask_run, ite_run, interrupted_run, pure_run]
  exact get_iff fun _ => if_iff Iff.rfl (on_iff fun _ _ => get_iff fun _ => on_iff fun _ _ => get_iff fun _ => on_iff fun _ _ => Iff.rfl)
/-- A key of select. That of the signals: up to 1024 bytes are taken from it, and a SIGINT that waits is a KeyboardInterrupt; one that was handled before is nothing. That of the server: up to 16384 bytes come behind the buffer; when there are none and the buffer has no line end, the buffer is dropped and b'' is the answer. -/
def KeyAt (key : V) (w : World) (s : S) (r : R (Option V)) : Prop := Mine s "self.signal_read" r fun a =>
  (key = a → On (w.ask "recv" [a, .int 1024] s) r fun _ s => Mine s "self.sigint_received" r fun i => (i.truth = true → Stops s r) ∧ (¬i.truth = true → r = (.ok none, s))) ∧
  (¬key = a → Mine s "self.server_socket" r fun b => (key = b → On (w.ask "recv" [b, .int 16384] s) r fun d s => IsBytes d s r fun d => Mine s "self.read_buf" r fun q => IsBytes q s r fun q =>
      ((d = [] ∧ 10 ∉ q ++ d) → r = (.ok (some (bytesOf' [])), s.put [(cs "self.read_buf", bytesOf' [])])) ∧ (¬(d = [] ∧ 10 ∉ q ++ d) → r = (.ok none, s.put [(cs "self.read_buf", bytesOf' (q ++ d))]))) ∧
    (¬key = b → r = (.ok none, s)))
theorem key_iff {k w s r} : KeyAt k w s r ↔ r = keyRead k w s := by
  unfold keyRead fromServer cl; simp only [bind_run, ask_run, ite_run, interrupted_run, pure_run, set_run, then_ok, put_same]
  exact get_iff fun _ => if_iff (on_iff fun _ _ => get_iff fun _ => if_iff Iff.rfl Iff.rfl) (get_iff fun _ => if_iff (on_iff fun _ _ => isBytes_iff fun _ => get_iff fun _ => isBytes_iff fun _ => if_iff Iff.rfl Iff.rfl) Iff.rfl)
/-- The keys of select, one after the other, up to the first that gives an answer -/
def KeysAt (w : World) : List V → S → R (Option V) → Prop
  | [], s, r => r = (.ok none, s)
  | k :: l, s, r => IsPair k s r fun k _ => Step (KeyAt k w s) r fun v s => (∀ x, v = some x → r = (.ok (some x), s)) ∧ (v = none → KeysAt w l s r)
theorem keys_iff {w} : ∀ {l s r}, KeysAt w l s r ↔ r = eachKey l w s
  | [], _, _ => Iff.rfl
  | k :: l, s, r => by
    unfold KeysAt eachKey; simp only [bind_run]
    refine isPair_iff fun _ _ => step_iff (fun _ => key_iff) fun v s => (opt_iff (fun _ => Iff.rfl) keys_iff).trans ?_
    cases v <;> rfl
theorem split_is {q a b : T} (h : q = a ++ 10 :: b) (n : 10 ∉ a) : q.takeWhile (· != 10) = a ∧ (q.dropWhile (· != 10)).drop 1 = b := by
  have k : ∀ x ∈ a, (x != 10) = true := fun x hx => by simp only [bne_iff_ne, ne_eq]; intro e; subst e; exact n hx
  subst h; rw [List.takeWhile_append_of_pos k, List.dropWhile_append_of_pos k]; simp
theorem split_has {q : T} (h : 10 ∈ q) : ∃ a b, q = a ++ 10 :: b ∧ 10 ∉ a := by
  obtain ⟨a, b, e, n⟩ := List.append_of_mem h |> fun _ => List.eq_append_cons_of_mem h
  exact ⟨a, b, e, n⟩
/-- One turn: when the buffer has a line, this with its line end is the answer, and the rest is kept; else the keys that select gives -/
def BufTurn (sel : V) (_ : Unit) (w : World) (s : S) (r : R (Unit ⊕ V)) : Prop := Mine s "self.read_buf" r fun q => IsBytes q s r fun q =>
  (10 ∈ q → ∀ a b, q = a ++ 10 :: b → 10 ∉ a → r = (.ok (.inr (bytesOf' (a ++ cs "\n"))), s.put [(cs "self.read_buf", bytesOf' b)])) ∧
  (¬10 ∈ q → On (w.ask "select" [sel] s) r fun l s => IsList l s r fun l => Step (KeysAt w l s) r fun v s => (∀ x, v = some x → r = (.ok (.inr x), s)) ∧ (v = none → r = (.ok (.inl ()), s)))
theorem bufTurn_iff {e u w s r} : BufTurn e u w s r ↔ r = bufTurn e u w s := by
  unfold bufTurn cl; simp only [bind_run, ask_run, ite_run, set_run, then_ok, pure_run]
  refine get_iff fun _ => isBytes_iff fun q => if_iff2 (fun h => ?_) fun _ => on_iff fun _ _ => isList_iff fun _ => step_iff (fun _ => keys_iff) fun v s => (opt_iff (fun _ => Iff.rfl) Iff.rfl).trans (by cases v <;> rfl)
  obtain ⟨a, b, e, n⟩ := split_has h
  obtain ⟨e1, e2⟩ := split_is e n
  rw [e1, e2]
  exact ⟨fun l => l a b e n, fun l a' b' e' n' => by obtain ⟨f1, f2⟩ := split_is e' n'; rw [← f1, ← f2, e1, e2]; exact l⟩
def ClientReadLaw (p : Nat → World → S → Option (R V)) : Prop := ∀ w s, Fin (fun n => p n w s) fun y => Step (ReadlineStart w s) y fun sel s => ∃ z r, Turns (BufTurn sel) w () s z r ∧ y = r
theorem clientRead_proven : ClientReadLaw clientReadline := fun _ _ => fin_step (fun _ => readlineStart_iff) fun _ _ => fin_loop (k := fun _ r => r) (K := fun y _ r => y = r) (fun _ _ _ _ => bufTurn_iff) fun _ _ _ => Iff.rfl

/-! ### The lines of the user -/
def ReadInputAt (prompt block : V) (w : World) (s : S) (y : R V) : Prop := Within "_sigint_raises_keyboard_interrupt" [] (fun s r => r = w.ask "input" [prompt] s) w (s.put [(cs "self.multiline_block", block)]) y
theorem readInput_iff {a b w s y} : ReadInputAt a b w s y ↔ y = readInput a b w s := by
  unfold readInput; rw [bind_run, set_run, then_ok]; exact within_iff fun _ _ => Iff.rfl
/-- K holds of the text without the blanks at its start. -/
def Led (t : T) (K : T → Prop) : Prop := ∀ a b, t = a ++ b → Blank a → (∀ c, b.head? = some c → UnicodeObj.isSpace c = false) → K b
theorem led_eq {t a b : T} (e : t = a ++ b) (h1 : Blank a) (h2 : ∀ c, b.head? = some c → UnicodeObj.isSpace c = false) : lstrip t = b := by
  subst e; show (a ++ b).dropWhile _ = b
  rw [List.dropWhile_append_of_pos h1]
  cases b with
  | nil => rfl
  | cons c b => rw [List.dropWhile_cons_of_neg (by rw [h2 c rfl]; decide)]
theorem led_iff {t : T} {K : T → Prop} : Led t K ↔ K (lstrip t) := by
  obtain ⟨a, e, h1, h2⟩ := Bd.dropWhile_split UnicodeObj.isSpace t
  exact ⟨fun h => h a _ e h1 h2, fun h a b e h1 h2 => by rw [← led_eq e h1 h2]; exact h⟩
theorem strip_nil {t : T} : Bd.strip t = [] ↔ Blank t := by
  obtain ⟨a, b, e, h1, h2⟩ := Bd.strip_ok t
  constructor
  · intro h; rw [h, List.append_nil] at e; rw [e]; exact h1
  · intro h
    cases hs : Bd.strip t with
    | nil => rfl
    | cons c r =>
      have k := h2 c (.inl (by rw [hs]; rfl))
      have : c ∈ t := by rw [e, hs]; simp
      rw [h c this] at k; cases k
theorem stripped_eq {t u : T} (h : Bd.Stripped t u) : u = Bd.strip t := by
  obtain ⟨a, b, e, h1, h2⟩ := h
  have ha : Blank a := fun c hc => h1 c (List.mem_append_left _ hc)
  have hb : Blank b := fun c hc => h1 c (List.mem_append_right _ hc)
  cases u with
  | nil => exact (strip_nil.2 (by rw [e, List.append_nil]; exact h1)).symm
  | cons c r =>
    have e1 : t.dropWhile UnicodeObj.isSpace = c :: r ++ b := led_eq (by rw [e, List.append_assoc]) ha fun d hd => h2 d (.inl (by simpa using hd))
    unfold Bd.strip; rw [e1, List.reverse_append, List.dropWhile_append_of_pos fun x hx => hb x (List.mem_reverse.1 hx)]
    have k : ∀ d, (c :: r).reverse.head? = some d → UnicodeObj.isSpace d = false := fun d hd => h2 d (.inr (by rw [← List.head?_reverse]; exact hd))
    generalize hq : (c :: r).reverse = q at k
    cases q with
    | nil => simp at hq
    | cons d q => rw [List.dropWhile_cons_of_neg (by rw [k d rfl]; decide), ← hq, List.reverse_reverse]
/-- A set of texts, and K of its members -/
def IsSet {β : Type} (v : V) (s : S) (y : R β) (K : List V → Prop) : Prop := (∀ l, v = .cons (.meth (cs "set")) l → IsList l s y K) ∧ ((∀ l, v ≠ .cons (.meth (cs "set")) l) → y = (.error badShape, s))
theorem isSet_iff {β : Type} {v} {s : S} {y : R β} {K} {k : List V → S → R β} {w} (h : ∀ l, K l ↔ y = k l s) : IsSet v s y K ↔ y = Then (setM v w s) k := by
  unfold setM
  split
  · rename_i n r
    by_cases e : n = cs "set"
    · subst e; rw [if_pos rfl]; exact ⟨fun l => (isList_iff h).1 (l.1 r rfl), fun l => ⟨fun _ q => (by cases q; exact (isList_iff h).2 l), fun q => absurd rfl (q r)⟩⟩
    · rw [if_neg e]; exact ⟨fun l => l.2 fun _ q => (by cases q; exact e rfl), fun l => ⟨fun _ q => (by cases q; exact absurd rfl e), fun _ => l⟩⟩
  · rename_i n; exact ⟨fun l => l.2 fun _ q => n _ _ q, fun l => ⟨fun _ q => absurd q (n _ _), fun _ => l⟩⟩
/-- The first line: in the state 'dumb' it is the answer as it is. In the state 'pdb' so is one whose command word is known, and a blank one; else one '!' at its start is a prefix, and the blanks behind this are dropped. In any other state all is Python. -/
def FirstAt (prompt : T) (w : World) (s : S) (y : R (V ⊕ (T × T))) : Prop := On (w.ask "self.read_input" [.str prompt] s [(cs "multiline_block", .bool false)]) y fun v s => Mine s "self.state" y fun q =>
  (q = st "dumb" → y = (.ok (.inl v), s)) ∧ (¬q = st "dumb" → IsText v s y fun reply =>
    (q = st "pdb" → Mine s "self.pdb_instance" y fun p => On (w.ask "parseline" [p, .str reply] s) y fun c s => IsTriple c s y fun c _ _ => Mine s "self.pdb_commands" y fun l => IsSet l s y fun l =>
      ((c ∈ l ∨ Blank reply) → y = (.ok (.inl (.str reply)), s)) ∧ (¬(c ∈ l ∨ Blank reply) →
        (reply.head? = some 33 → ∀ r, reply = 33 :: r → Led r fun r => y = (.ok (.inr (cs "!", r)), s)) ∧ (¬reply.head? = some 33 → y = (.ok (.inr ([], reply)), s)))) ∧
    (¬q = st "pdb" → y = (.ok (.inr ([], reply)), s)))
theorem first_iff {p w s y} : FirstAt p w s y ↔ y = readFirst p w s := by
  classical
  unfold readFirst cl; simp only [bind_run, ask_run, ite_run, pure_run]
  refine on_iff fun v s => get_iff fun q => if_iff Iff.rfl (isText_iff2 fun reply hv => if_iff (get_iff fun _ => ?_) Iff.rfl)
  subst hv
  refine on_iff fun _ _ => isTriple_iff fun _ _ _ => get_iff fun _ => isSet_iff fun _ => ?_
  have k : ∀ A : Prop, (A ∨ Bd.strip reply = []) = (A ∨ Blank reply) := fun A => by rw [strip_nil]
  simp only [k]
  have g : (reply.take 1 = [33]) = (reply.head? = some 33) := by cases reply <;> simp
  simp only [g]
  refine if_iff Iff.rfl (if_iff2 (fun h => ?_) fun _ => Iff.rfl)
  cases reply with
  | nil => cases h
  | cons c r => simp only [List.head?_cons, Option.some.injEq] at h; subst h; exact ⟨fun l => led_iff.1 (l r rfl), fun l _ q => by cases q; exact led_iff.2 l⟩
/-- The prompt of the further lines: three dots, and blanks up to the width of the first prompt -/
def MoreText (prompt more : T) : Prop := ∃ n, more = cs "..." ++ List.replicate n 32 ∧ more.length = max 3 prompt.length
theorem moreText_iff {p m : T} : MoreText p m ↔ m = cs "..." ++ List.replicate (p.length - 3) 32 := by
  have h : ∀ n, (cs "..." ++ List.replicate n 32).length = 3 + n := fun n => by rw [List.length_append, List.length_replicate]; rfl
  constructor
  · rintro ⟨n, rfl, k⟩; rw [h] at k; congr 2; omega
  · intro e; exact ⟨_, e, by rw [e, h]; omega⟩
/-- compile_command of a source -/
abbrev Compiled (w : World) (src : T) (s : S) : R V := w.ask "codeop.compile_command" [.str src, st "<stdin>", st "single"] s
def MoreTurn (more reply : T) (w : World) (s : S) (r : R (T ⊕ V)) : Prop := On (Compiled w reply s) r fun c s =>
  (c = .none → On (w.ask "self.read_input" [.str more] s [(cs "multiline_block", .bool true)]) r fun l s => IsText l s r fun l => r = (.ok (.inl (reply ++ cs "\n" ++ l)), s)) ∧ (¬c = .none → r = (.ok (.inr .none), s))
theorem moreTurn_iff {m t w s r} : MoreTurn m t w s r ↔ r = moreTurn m t w s := by
  unfold moreTurn compiled; simp only [bind_run, ask_run, ite_run, pure_run]; exact on_iff fun _ _ => if_iff (on_iff fun _ _ => isText_iff fun _ => Iff.rfl) Iff.rfl
/-- What is Python: the answer when it is whole with a line end; else further lines are asked for, each behind a line end, until it compiles without one. The prefix goes before it. -/
def RestAt (prompt pre reply : T) (w : World) (s : S) (y : R V) : Prop := On (Compiled w (reply ++ cs "\n") s) y fun c s => (c ≠ .none → y = (.ok (.str (pre ++ reply)), s)) ∧
  (¬c ≠ .none → ∃ more, MoreText prompt more ∧ ∃ z r, Turns (MoreTurn more) w reply s z r ∧ On r y fun _ s => y = (.ok (.str (pre ++ z)), s))
theorem fin_congr {β : Type} {f : Nat → Option β} {A B : β → Prop} (h : Fin f A) (e : ∀ y, B y ↔ A y) : Fin f B := by rw [show B = A from funext fun y => propext (e y)]; exact h
theorem rest_fin (prompt pre reply w s) : Fin (fun n => readRest n prompt pre reply w s) (RestAt prompt pre reply w s) := by
  unfold readRest RestAt compiled
  refine fin_then fun c s => fin_if (fin_const fun _ => Iff.rfl) (fin_congr (fin_loop (t := moreTurn (cs "..." ++ List.replicate (prompt.length - 3) 32)) (P := MoreTurn _) (k := fun z r => Then r fun _ s => ((.ok (.str (pre ++ z)), s) : R V)) (K := fun y z r => On r y fun _ s => y = (.ok (.str (pre ++ z)), s))
    (fun _ _ _ _ => moreTurn_iff) fun _ _ _ => on_iff fun _ _ => Iff.rfl) fun y => ?_)
  exact ⟨fun ⟨m, h, q⟩ => (by rw [moreText_iff.1 h] at q; exact q), fun q => ⟨_, moreText_iff.2 rfl, q⟩⟩
def CommandLaw (p : Nat → T → World → S → Option (R V)) : Prop := ∀ prompt w s, Fin (fun n => p n prompt w s) fun y => Step (FirstAt prompt w s) y fun a s => (∀ v, a = .inl v → y = (.ok v, s)) ∧ ∀ x, a = .inr x → RestAt prompt x.1 x.2 w s y
theorem command_proven : CommandLaw readCommand := fun prompt w s => fin_step (fun _ => first_iff) fun a s =>
  match a with
    | .inl v => fin_congr (fin_const (r := ((.ok v, s) : R V)) fun _ => Iff.rfl) fun _ => ⟨fun l => l.1 v rfl, fun l => ⟨fun _ q => (by cases q; exact l), fun _ q => by cases q⟩⟩
    | .inr x => fin_congr (rest_fin prompt x.1 x.2 w s) fun _ => ⟨fun l => l.2 x rfl, fun l => ⟨fun _ q => (by cases q), fun _ q => by cases q; exact l⟩⟩
/-- An exception that is told: the last text that format_exception_only gives for it, without the blanks around it; an IndexError when there is none -/
def TellAt (e : X) (w : World) (s : S) (r : R (Unit ⊕ V)) : Prop := On (w.ask "traceback.format_exception_only" [excObj e] s) r fun l s => IsTexts l s r fun l =>
  (∀ t, l.getLast? = some t → ∃ u, Bd.Stripped t u ∧ On (w.ask "print" [st "***", .str u] s [(cs "flush", .bool true)]) r fun _ s => r = (.ok (.inl ()), s)) ∧ (l.getLast? = none → r = (.error (builtinX "IndexError" ["LookupError"] (cs "list index out of range")), s))
/-- One turn of prompt_for_reply: the command that read_command gives is sent as reply; an EOFError is the signal EOF, a KeyboardInterrupt INT; any other Exception is told, and there is another turn. -/
def PromptTurn (prompt : V) (_ : Unit) (w : World) (s : S) (r : R (Unit ⊕ V)) : Prop :=
  let Send (kw : Names) (s : S) : Prop := On (w.ask "self._send" [] s kw) r fun _ s => r = (.ok (.inr .none), s)
  Or (w.ask "self.read_command" [prompt] s) ["EOFError", "KeyboardInterrupt", "Exception"] r (fun e s => (e.is "EOFError" = true → Send [(cs "signal", st "EOF")] s) ∧ (¬e.is "EOFError" = true →
    (e.is "KeyboardInterrupt" = true → Send [(cs "signal", st "INT")] s) ∧ (¬e.is "KeyboardInterrupt" = true → TellAt e w s r))) fun v s => Send [(cs "reply", v)] s
theorem tell_iff {e w s r} : TellAt e w s r ↔ r = Then (tellIt e w s) fun _ s => (.ok (.inl ()), s) := by
  unfold tellIt; simp only [bind_run, ask_run, then_then]
  refine on_iff fun _ _ => isTexts_iff fun l => ?_
  cases h : l.getLast? with
  | none => exact ⟨fun k => k.2 rfl, fun k => ⟨fun _ q => (by cases q), fun _ => k⟩⟩
  | some t => exact ⟨fun k => (by obtain ⟨u, hu, k⟩ := k.1 t rfl; rw [stripped_eq hu] at k; exact (on_iff fun _ _ => Iff.rfl).1 k), fun k => ⟨fun _ q => (by cases q; exact ⟨_, Bd.strip_ok t, (on_iff fun _ _ => Iff.rfl).2 k⟩), fun q => by cases q⟩⟩
theorem promptTurn_iff {p u w s r} : PromptTurn p u w s r ↔ r = promptTurn p u w s := by
  unfold promptTurn; simp only [bind_run, try_run, ask_run, else_then, pure_run, else_ok, then_else, then_ok, ite_run, then_ite, then_then]
  exact or_iff (fun _ _ => if_iff (on_iff fun _ _ => Iff.rfl) (if_iff (on_iff fun _ _ => Iff.rfl) tell_iff)) fun _ _ => on_iff fun _ _ => Iff.rfl
def PromptLaw (p : Nat → V → World → S → Option (R V)) : Prop := ∀ prompt w s, Fin (fun n => p n prompt w s) fun y => ∃ z r, Turns (PromptTurn prompt) w () s z r ∧ y = r
theorem prompt_proven : PromptLaw promptForReply := fun _ _ _ => fin_loop (k := fun _ r => r) (K := fun y _ r => y = r) (fun _ _ _ _ => promptTurn_iff) fun _ _ _ => Iff.rfl
end PyLean.TextLibs.Pdb.Out
