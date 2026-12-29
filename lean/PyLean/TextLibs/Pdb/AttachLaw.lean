import PyLean.TextLibs.Pdb.ClientLaw

/-! The laws of _PdbClient, second part: its context managers, cmdloop, process_payload and complete; _connect and attach -/

namespace PyLean.TextLibs.Pdb.Out

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-! ### The context managers -/
/-- `readline_completion`: without readline (an ImportError) the body as it is. Else the completer is set, and tab is bound to it in the way of the backend, for the time of the body; the completer that was there is set again whatever happened. -/
def CompletionAt (completer : V) (body : M V) (w : World) (s : S) (y : R V) : Prop := Or (w.ask "import readline" [] s) ["ImportError"] y (fun _ s => y = body w s) fun _ s => On (w.ask "readline.get_completer" [] s) y fun old s =>
  Ends (fun x : R V => On (w.ask "readline.set_completer" [completer] s) x fun _ s => On (w.ask "readline.backend" [] s) x fun b s =>
    On (w.ask "readline.parse_and_bind" [if b = st "editline" then st "bind ^I rl_complete" else st "tab: complete"] s) x fun _ s => x = body w s) (fun s => w.ask "readline.set_completer" [old] s) y
theorem completion_iff {c b w s y} : CompletionAt c b w s y ↔ y = readlineCompletion c b w s := by
  have e : readlineCompletion c b w s = Else (w.ask "import readline" [] s) ["ImportError"] (fun _ s => b w s) fun _ s => (do
      let old ← call "readline.get_completer"
      finally_ (do let _ ← call "readline.set_completer" [c]; let q ← call "readline.backend"; let _ ← call "readline.parse_and_bind" [if q = st "editline" then st "bind ^I rl_complete" else st "tab: complete"]; b) (do let _ ← call "readline.set_completer" [old]; return ()) : M V) w s := by
    unfold readlineCompletion
    rw [bind_run, try_run]
    simp only [bind_run, ask_run]
    rcases w.ask "import readline" [] s with ⟨e | a, s1⟩
    · simp only [then_error, Else]; split
      · simp only [pure_run, then_ok, ite_run, if_true]
      · rfl
    · simp only [then_ok, pure_run, Else, ite_run, bind_run]; rfl
  rw [e]
  refine or_iff (fun _ _ => Iff.rfl) fun _ s => ?_
  rw [bind_run, ask_run]
  exact on_iff fun _ s => ends_iff (fun _ => by simp only [bind_run, ask_run]; exact on_iff fun _ _ => on_iff fun _ _ => on_iff fun _ _ => Iff.rfl) fun _ => rfl
/-- `handler`: the SIGINT is noted; when it shall raise, this is taken back together with the note, and there is a KeyboardInterrupt. -/
def OnSigintAt (w : World) (s : S) (y : R V) : Prop := let s1 := s.put [(cs "self.sigint_received", .bool true)]
  Mine s1 "self.raise_on_sigint" y fun r => (r.truth = true → y = (.error stop, s1.put [(cs "self.raise_on_sigint", .bool false), (cs "self.sigint_received", .bool false)])) ∧ (¬r.truth = true → y = (.ok .none, s1))
theorem onSigint_iff {a b w s y} : OnSigintAt w s y ↔ y = onSigint a b w s := by
  unfold onSigint cl; simp only [bind_run, set_run, puts_run, then_ok, ite_run, raise_run, pure_run]; exact get_iff fun _ => if_iff Iff.rfl Iff.rfl
/-- `_sigint_raises_keyboard_interrupt`: a KeyboardInterrupt for a SIGINT that waits; else raise_on_sigint is True for the time of the body, and False behind it, whatever happened. -/
def RaisesAt (body : M V) (w : World) (s : S) (y : R V) : Prop := Mine s "self.sigint_received" y fun i => (i.truth = true → Stops s y) ∧
  (¬i.truth = true → ∀ r s1, (r, s1) = body w (s.put [(cs "self.raise_on_sigint", .bool true)]) → y = (r, s1.put [(cs "self.raise_on_sigint", .bool false)]))
theorem raises_iff {b w s y} : RaisesAt b w s y ↔ y = sigintRaises b w s := by
  unfold sigintRaises cl; simp only [bind_run, ite_run, interrupted_run]
  exact get_iff fun _ => if_iff Iff.rfl (fin_puts (P := fun x => x = b w (s.put [(cs "self.raise_on_sigint", .bool true)])) fun _ => Iff.rfl)
/-- Something is put in the place of an old one, which Get gives, for the time of the body. Behind it Back is told the old one, or none when Get has raised; an exception of Back takes the place of the result. -/
def Swap (Get : R V → Prop) (Body : S → R V → Prop) (Back : Option V → S → R Unit → Prop) (y : R V) : Prop := ∀ g, Get g → (∀ e s, g = (.error e, s) → Step (Back none s) y fun _ s => y = (.error e, s)) ∧
  ∀ a s, g = (.ok a, s) → ∀ r s1, Body s (r, s1) → Step (Back (some a) s1) y fun _ s => y = (r, s)
theorem swap_iff {G : R V → Prop} {B : S → R V → Prop} {K : Option V → S → R Unit → Prop} {g b : M V} {k : Option V → M Unit} {w s y} (h1 : ∀ x, G x ↔ x = g w s) (h2 : ∀ s x, B s x ↔ x = b w s) (h3 : ∀ o s x, K o s x ↔ x = k o w s) :
    Swap G B K y ↔ y = swapped g b k w s := by
  unfold swapped
  rcases hg : g w s with ⟨e | a, s1⟩
  · rw [hg] at h1
    constructor
    · intro l; exact (step_iff (h3 none s1) fun _ _ => Iff.rfl).1 ((l _ ((h1 _).2 rfl)).1 e s1 rfl)
    · intro l x hx; cases (h1 _).1 hx
      exact ⟨fun _ _ q => (by cases q; exact (step_iff (h3 none s1) fun _ _ => Iff.rfl).2 l), fun _ _ q => by cases q⟩
  · rw [hg] at h1
    simp only [finally_]
    rcases hb : b w s1 with ⟨r, s2⟩
    constructor
    · intro l; exact (step_iff (h3 (some a) s2) fun _ _ => Iff.rfl).1 ((l _ ((h1 _).2 rfl)).2 a s1 rfl r s2 ((h2 _ _).2 hb.symm))
    · intro l x hx; cases (h1 _).1 hx
      exact ⟨fun _ _ q => (by cases q), fun _ _ q r' s' hr => by cases q; cases ((h2 _ _).1 hr).trans hb; exact (step_iff (h3 (some a) s2) fun _ _ => Iff.rfl).2 l⟩
/-- The body with handler as the handler of SIGINT, 2, and the number of signal_write as the wakeup number. Behind it, whatever happened, the wakeup number that was there is set again, if one was got; then both sockets are None, and the handler that was there is set again, if one was got. -/
def HandledAt (body : M V) (w : World) (s : S) (y : R V) : Prop := Swap (fun g => g = w.ask "signal.signal" [.int 2, .meth (cs "handler")] s)
  (fun s x => Swap (fun g => Mine s "self.signal_write" g fun b => On (w.ask "fileno" [b] s) g fun n s => g = w.ask "signal.set_wakeup_fd" [n] s [(cs "warn_on_full_buffer", .bool false)]) (fun s x => x = body w s)
    (fun old s z => (∀ n, old = some n → On (w.ask "signal.set_wakeup_fd" [n] s) z fun _ s => z = (.ok (), s)) ∧ (old = none → z = (.ok (), s))) x)
  (fun old s z => let s := s.put [(cs "self.signal_read", .none), (cs "self.signal_write", .none)]
    (∀ h, old = some h → On (w.ask "signal.signal" [.int 2, h] s) z fun _ s => z = (.ok (), s)) ∧ (old = none → z = (.ok (), s))) y
/-- `_sigint_handler`: a pair of sockets, both without blocking, for reading and writing; both are closed at the end, the second first, whatever happened. -/
def SigintAt (body : M V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "socket.socketpair" [] s) y fun p s => IsPair p s y fun a b =>
  Ends (fun x => Ends (fun x => Mine (s.put [(cs "self.signal_read", a), (cs "self.signal_write", b)]) "self.signal_read" x fun r => On (w.ask "setblocking" [r, .bool false] (s.put [(cs "self.signal_read", a), (cs "self.signal_write", b)])) x fun _ s =>
    Mine s "self.signal_write" x fun q => On (w.ask "setblocking" [q, .bool false] s) x fun _ s => HandledAt body w s x) (fun s => w.ask "close" [b] s) x) (fun s => w.ask "close" [a] s) y
theorem sigint_iff {b w s y} : SigintAt b w s y ↔ y = sigintHandler b w s := by
  unfold sigintHandler closingM cl; simp only [bind_run, ask_run]
  refine on_iff fun _ s => isPair_iff fun p q => ?_
  rw [puts_run, then_ok]
  refine ends_iff (fun _ => ends_iff (fun _ => ?_) fun _ => rfl) fun _ => rfl
  simp only [bind_run, ask_run]
  refine get_iff fun _ => on_iff fun _ _ => get_iff fun _ => on_iff fun _ _ => swap_iff (fun _ => Iff.rfl) (fun _ _ => swap_iff (fun _ => ?_) (fun _ _ => Iff.rfl) fun o _ _ => ?_) fun o _ _ => ?_
  · simp only [bind_run, ask_run]; exact get_iff fun _ => on_iff fun _ _ => Iff.rfl
  · refine (opt_iff (fun _ => on_iff fun _ _ => Iff.rfl) Iff.rfl).trans ?_; cases o <;> rfl
  · refine (opt_iff (fun _ => on_iff fun _ _ => Iff.rfl) Iff.rfl).trans ?_; cases o <;> rfl

/-! ### cmdloop -/
/-- One turn: over when a write has failed, and when _readline gives nothing. For a KeyboardInterrupt of _readline the interrupt is sent on. Bytes that are no JSON are told with their repr; else process_payload gets the value. -/
def ClientTurn (_ : Unit) (w : World) (s : S) (r : R (Unit ⊕ V)) : Prop := Mine s "self.write_failed" r fun f => (f.truth = true → r = (.ok (.inr .none), s)) ∧ (¬f.truth = true →
  Or (w.ask "self._readline" [] s) ["KeyboardInterrupt"] r (fun _ s => On (w.ask "self.send_interrupt" [] s) r fun _ s => r = (.ok (.inl ()), s)) fun b s => (b.truth = false → r = (.ok (.inr .none), s)) ∧ (¬b.truth = false →
    Or (w.ask "json.loads" [b] s) ["JSONDecodeError"] r (fun _ s => On (w.ask "repr" [b] s) r fun t s => IsText t s r fun t => On (w.ask "print" [.str (cs "*** Invalid JSON from remote: " ++ t)] s [(cs "flush", .bool true)]) r fun _ s => r = (.ok (.inl ()), s))
      fun p s => On (w.ask "self.process_payload" [p] s) r fun _ s => r = (.ok (.inl ()), s)))
theorem clientTurn_iff {u w s r} : ClientTurn u w s r ↔ r = clientTurn u w s := by
  unfold clientTurn payloadTurn cl; simp only [bind_run, ask_run, ite_run, try_run, else_then, else_ok, then_else, then_ok, pure_run]
  exact get_iff fun _ => if_iff Iff.rfl (or_iff (fun _ _ => on_iff fun _ _ => Iff.rfl) fun _ _ => if_iff Iff.rfl (by
    exact or_iff (fun _ _ => on_iff fun _ _ => isText_iff fun _ => on_iff fun _ _ => Iff.rfl) fun _ _ => on_iff fun _ _ => Iff.rfl))
theorem fin_within {name args} {f : World → S → Nat → Option (R V)} {A : S → R V → Prop} {w s} (h : ∀ s, Fin (f w s) (A s)) :
    Fin (fun n => withO name args (fun w s => f w s n) w s) fun y => On (w.call ⟨cs "enter " ++ cs name, args, []⟩ s) y fun _ s => ∃ x, A s x ∧ Left name w x y :=
  fin_then fun _ s => fin_map (g := leaving name w) (h s) fun _ _ => left_iff
/-- `cmdloop`: the turns, within _sigint_handler, and within this readline_completion with complete of this object -/
def ClientLoopLaw (p : Nat → World → S → Option (R V)) : Prop := ∀ w s, Fin (fun n => p n w s) fun y => On (w.ask "enter _sigint_handler" [] s) y fun _ s => ∃ x,
  (On (w.ask "enter readline_completion" [.meth (cs "complete")] s) x fun _ s => ∃ r, (∃ z q, Turns ClientTurn w () s z q ∧ r = q) ∧ Left "readline_completion" w r x) ∧ Left "_sigint_handler" w x y
theorem clientLoop_proven : ClientLoopLaw clientLoop := fun w s => by
  have h1 : ∀ s, Fin (fun n => (iter clientTurn n () w s).map (·.2)) fun y => ∃ z r, Turns ClientTurn w () s z r ∧ y = r := fun s => fin_loop (k := fun _ r => r) (K := fun y _ r => y = r) (fun _ _ _ _ => clientTurn_iff) fun _ _ _ => Iff.rfl
  have h2 := fun s => fin_within (name := "readline_completion") (args := [.meth (cs "complete")]) (f := fun w s n => (iter clientTurn n () w s).map (·.2)) (w := w) (s := s) h1
  exact fin_within (name := "_sigint_handler") (args := []) (f := fun w s n => withO "readline_completion" [.meth (cs "complete")] (fun w s => (iter clientTurn n () w s).map (·.2)) w s) (w := w) (s := s) h2

/-! ### process_payload -/
/-- v is the set of the texts l: its members ascend, so that none is there twice, and are those of l. -/
def SetOf (l : List T) (v : V) : Prop := ∃ m : List T, v = V.list (.meth (cs "set") :: m.map .str) ∧ m.Pairwise (· < ·) ∧ ∀ t, t ∈ m ↔ t ∈ l
theorem ins_mem {t x : T} : ∀ {l : List T}, x ∈ ins t l ↔ x = t ∨ x ∈ l
  | [] => by simp [ins]
  | a :: l => by
    unfold ins; split
    · rename_i h; subst h; simp
    · split
      · simp
      · simp only [List.mem_cons, ins_mem (l := l)]; constructor <;> (rintro (h | h | h) <;> simp [h])
theorem ins_up {t : T} : ∀ {l : List T}, l.Pairwise (· < ·) → (ins t l).Pairwise (· < ·)
  | [], _ => by simp [ins]
  | a :: l, h => by
    have h' := List.pairwise_cons.1 h
    unfold ins; split
    · exact h
    · rename_i ne; split
      · rename_i lt
        refine List.pairwise_cons.2 ⟨fun x hx => ?_, h⟩
        rcases List.mem_cons.1 hx with q | q
        · rw [q]; exact lt
        · exact List.lt_trans lt (h'.1 x q)
      · rename_i nl
        refine List.pairwise_cons.2 ⟨fun x hx => ?_, ins_up h'.2⟩
        rcases ins_mem.1 hx with q | q
        · rw [q]; rcases List.le_iff_lt_or_eq.1 (List.not_lt.1 nl) with k | k
          · exact k
          · exact absurd k.symm ne
        · exact h'.1 x q
theorem set_ok (l : List T) : SetOf l (setV l) := ⟨_, rfl, by induction l with | nil => exact List.Pairwise.nil | cons a l ih => exact ins_up ih, fun t => by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.foldr_cons, ins_mem, ih, List.mem_cons]⟩
theorem up_one : ∀ {a b : List T}, a.Pairwise (· < ·) → b.Pairwise (· < ·) → (∀ t, t ∈ a ↔ t ∈ b) → a = b
  | [], [], _, _, _ => rfl
  | [], y :: b, _, _, h => absurd ((h y).2 (by simp)) (by simp)
  | x :: a, [], _, _, h => absurd ((h x).1 (by simp)) (by simp)
  | x :: a, y :: b, h1, h2, h => by
    have g1 := List.pairwise_cons.1 h1
    have g2 := List.pairwise_cons.1 h2
    have e : x = y := by
      rcases List.mem_cons.1 ((h x).1 (by simp)) with q | q
      · exact q
      · rcases List.mem_cons.1 ((h y).2 (by simp)) with p | p
        · exact p.symm
        · exact absurd (List.lt_trans (g2.1 x q) (g1.1 y p)) (List.lt_irrefl _)
    subst e
    congr 1
    refine up_one g1.2 g2.2 fun t => ⟨fun q => ?_, fun q => ?_⟩
    · rcases List.mem_cons.1 ((h t).1 (List.mem_cons_of_mem _ q)) with p | p
      · subst p; exact absurd (g1.1 t q) (List.lt_irrefl _)
      · exact p
    · rcases List.mem_cons.1 ((h t).2 (List.mem_cons_of_mem _ q)) with p | p
      · subst p; exact absurd (g2.1 t q) (List.lt_irrefl _)
      · exact p
theorem set_one {l v} : SetOf l v ↔ v = setV l := by
  constructor
  · rintro ⟨m, e, h1, h2⟩
    obtain ⟨m', e', h1', h2'⟩ := set_ok l
    rw [e, e', up_one h1 h1' fun t => (h2 t).trans (h2' t).symm]
  · intro e; rw [e]; exact set_ok l
/-- What `for c in v` goes through, for a value of JSON: the characters of a text, the names of a dict, the members of a list; a TypeError for the others -/
def Through (v : V) (s : S) (y : R V) (K : List V → Prop) : Prop := match v with
  | .none => y = (.error (builtinX "TypeError" [] (cs "'NoneType' object is not iterable")), s)
  | .bool _ => y = (.error (builtinX "TypeError" [] (cs "'bool' object is not iterable")), s)
  | .int _ => y = (.error (builtinX "TypeError" [] (cs "'int' object is not iterable")), s)
  | .str t => K (t.map fun c => .str [c])
  | .dict l => IsNames (.dict l) s y fun l => K (l.map fun x => .str x.1)
  | v => IsList v s y K
theorem through_iff {v s y K} {k : List V → S → R V} {w} (h : ∀ l, K l ↔ y = k l s) : Through v s y K ↔ y = Then (iterated v w s) k := by
  unfold Through iterated
  cases v with
  | dict l => simp only [bind_run, then_then]; exact isNames_iff fun _ => h _
  | str t => exact h _
  | none => exact Iff.rfl
  | bool b => exact Iff.rfl
  | int i => exact Iff.rfl
  | nil => exact isList_iff h
  | cons a b => exact isList_iff h
  | obj n => exact isList_iff h
  | meth n => exact isList_iff h
/-- A dict without a list of commands: a message with its type is printed, that of an error behind three stars; do_help gets the help; for a prompt with a state this is kept, 'dumb' for one that is neither 'pdb' nor 'interact', and the prompt is asked. The first that fits is taken; else a RuntimeError. -/
def OtherAt (p : V) (w : World) (s : S) (y : R V) : Prop :=
  (∀ m t, Has p "message" (.str m) → Has p "type" (.str t) → (t = cs "error" → On (w.ask "print" [st "***", .str m] s [(cs "flush", .bool true)]) y fun _ s => y = (.ok .none, s)) ∧
    (¬t = cs "error" → On (w.ask "print" [.str m] s [(cs "end", .str []), (cs "flush", .bool true)]) y fun _ s => y = (.ok .none, s))) ∧
  ((¬∃ m t, Has p "message" (.str m) ∧ Has p "type" (.str t)) →
    (∀ a, Has p "help" (.str a) → Mine s "self.pdb_instance" y fun i => On (w.ask "do_help" [i, .str a] s) y fun _ s => y = (.ok .none, s)) ∧
    ((¬∃ a, Has p "help" (.str a)) →
      (∀ q t, Has p "prompt" (.str q) → Has p "state" (.str t) → On (w.ask "self.prompt_for_reply" [.str q] (s.put [(cs "self.state", if t = cs "pdb" ∨ t = cs "interact" then .str t else st "dumb")])) y fun _ s => y = (.ok .none, s)) ∧
      ((¬∃ q t, Has p "prompt" (.str q) ∧ Has p "state" (.str t)) → On (w.ask "format" [p] s) y fun t s => IsText t s y fun t => y = (.error (builtinX "RuntimeError" [] (cs "Unrecognized payload " ++ t)), s))))
theorem two_iff {p : V} {a b : String} {y : R V} {A : T → T → Prop} {B : Prop} {f : T → T → R V} {g : R V} (h1 : ∀ m t, A m t ↔ y = f m t) (h2 : B ↔ y = g) :
    ((∀ m t, Has p a (.str m) → Has p b (.str t) → A m t) ∧ ((¬∃ m t, Has p a (.str m) ∧ Has p b (.str t)) → B)) ↔ y = match strAt p a, strAt p b with | some m, some t => f m t | _, _ => g := by
  simp only [← strAt_iff]
  cases strAt p a with
  | none => exact ⟨fun l => h2.1 (l.2 fun ⟨_, _, q, _⟩ => by cases q), fun l => ⟨fun _ _ q => (by cases q), fun _ => h2.2 l⟩⟩
  | some m =>
    cases strAt p b with
    | none => exact ⟨fun l => h2.1 (l.2 fun ⟨_, _, _, q⟩ => by cases q), fun l => ⟨fun _ _ _ q => (by cases q), fun _ => h2.2 l⟩⟩
    | some t => exact ⟨fun l => (h1 m t).1 (l.1 m t rfl rfl), fun l => ⟨fun _ _ q q' => (by cases q; cases q'; exact (h1 m t).2 l), fun n => absurd ⟨m, t, rfl, rfl⟩ n⟩⟩
theorem one_iff {p : V} {a : String} {y : R V} {A : T → Prop} {B : Prop} {f : T → R V} {g : R V} (h1 : ∀ m, A m ↔ y = f m) (h2 : B ↔ y = g) :
    ((∀ m, Has p a (.str m) → A m) ∧ ((¬∃ m, Has p a (.str m)) → B)) ↔ y = match strAt p a with | some m => f m | none => g := by
  simp only [← strAt_iff]
  cases strAt p a with
  | none => exact ⟨fun l => h2.1 (l.2 fun ⟨_, q⟩ => by cases q), fun l => ⟨fun _ q => (by cases q), fun _ => h2.2 l⟩⟩
  | some m => exact ⟨fun l => (h1 m).1 (l.1 m rfl), fun l => ⟨fun _ q => (by cases q; exact (h1 m).2 l), fun n => absurd ⟨m, rfl⟩ n⟩⟩
theorem other_iff {p w s y} : OtherAt p w s y ↔ y = otherPayload p w s := by
  refine (two_iff (f := fun m t => if t = cs "error" then Then (w.ask "print" [st "***", .str m] s [(cs "flush", .bool true)]) fun _ s => (.ok .none, s) else Then (w.ask "print" [.str m] s [(cs "end", .str []), (cs "flush", .bool true)]) fun _ s => (.ok .none, s))
    (g := _) (fun m t => if_iff (on_iff fun _ _ => Iff.rfl) (on_iff fun _ _ => Iff.rfl)) (one_iff (f := fun a => Then (getA (cs "self.pdb_instance") "_PdbClient" w s) fun i s => Then (w.ask "do_help" [i, .str a] s) fun _ s => (.ok .none, s)) (g := _) (fun a => get_iff fun _ => on_iff fun _ _ => Iff.rfl)
      (two_iff (f := fun q t => Then (w.ask "self.prompt_for_reply" [.str q] (s.put [(cs "self.state", if t = cs "pdb" ∨ t = cs "interact" then .str t else st "dumb")])) fun _ s => (.ok .none, s)) (g := _) (fun q t => on_iff fun _ _ => Iff.rfl)
        (on_iff (k := fun t s => Then (text t w s) fun t s => (.error (builtinX "RuntimeError" [] (cs "Unrecognized payload " ++ t)), s)) fun _ _ => isText_iff fun _ => Iff.rfl)))).trans ?_
  unfold otherPayload cl
  cases strAt p "message" <;> cases strAt p "type" <;> cases strAt p "help" <;> cases strAt p "prompt" <;> cases strAt p "state" <;>
    simp only [bind_run, ask_run, set_run, then_ok, ite_run, then_ite, pure_run, raise_run] <;> (first | rfl | (congr 4; split <;> rfl))
/-- A payload: the names of the commands, when a dict has something at command_list whose items are all texts, are kept as a set; else the other kinds -/
def PayloadAt (p : V) (w : World) (s : S) (y : R V) : Prop :=
  (∀ c, Has p "command_list" c → Through c s y fun l => (∀ ts : List T, l = ts.map .str → ∀ v, SetOf ts v → y = (.ok .none, s.put [(cs "self.pdb_commands", v)])) ∧ ((¬∃ ts : List T, l = ts.map .str) → OtherAt p w s y)) ∧
  ((∀ c, ¬Has p "command_list" c) → OtherAt p w s y)
def asT : V → Option T | .str t => some t | _ => none
theorem mapT {l : List V} : ∀ {ts}, l.mapM asT = some ts ↔ l = ts.map V.str := by
  induction l with
  | nil => intro ts; cases ts <;> simp
  | cons a l ih =>
    intro ts
    rw [List.mapM_cons]
    cases a <;> first
      | (simp only [asT, Option.pure_def, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff, Option.some.injEq, ih]
         constructor
         · rintro ⟨r, e, q⟩; subst q; rw [e]; rfl
         · intro e; cases ts with
           | nil => cases e
           | cons b ts => simp only [List.map_cons, List.cons.injEq, V.str.injEq] at e; exact ⟨ts, e.2, by rw [e.1]⟩)
      | (simp only [asT, Option.bind_eq_bind, Option.bind_none]; constructor
         · intro q; cases q
         · intro e; cases ts <;> cases e)
theorem payload_iff {p w s y} : PayloadAt p w s y ↔ y = processPayload p w s := by
  unfold PayloadAt processPayload; simp only [has_iff]
  show (_ ↔ y = (match fieldOf p "command_list" with | some c => _ | none => otherPayload p : M V) w s)
  unfold fieldOf
  cases h : ((namesOf p).getD []).lookup (cs "command_list") with
  | none => exact ⟨fun l => other_iff.1 (l.2 fun _ q => by cases q), fun l => ⟨fun _ q => (by cases q), fun _ => other_iff.2 l⟩⟩
  | some c =>
    simp only [bind_run]
    have k : Through c s y (fun l => (∀ ts : List T, l = ts.map .str → ∀ v, SetOf ts v → y = (.ok .none, s.put [(cs "self.pdb_commands", v)])) ∧ ((¬∃ ts : List T, l = ts.map .str) → OtherAt p w s y)) ↔
        y = Then (iterated c w s) fun l s => (match l.mapM asT with | some l => (do set "self.pdb_commands" (setV l); return .none) | none => otherPayload p : M V) w s := through_iff fun l => by
      cases e : l.mapM asT with
      | some ts =>
        have q := mapT.1 e
        exact ⟨fun k => k.1 ts q _ (set_ok ts), fun k => ⟨fun ts' q' v hv => (by have := (mapT.2 q').symm.trans e; cases this; rw [set_one.1 hv]; exact k), fun n => absurd ⟨ts, q⟩ n⟩⟩
      | none => exact ⟨fun k => other_iff.1 (k.2 fun ⟨ts, q⟩ => by rw [mapT.2 q] at e; cases e), fun k => ⟨fun ts q => (by rw [mapT.2 q] at e; cases e), fun _ => other_iff.2 k⟩⟩
    exact ⟨fun l => k.1 (l.1 c rfl), fun l => ⟨fun _ q => (by cases q; exact k.2 l), fun q => absurd rfl (q c)⟩⟩

/-! ### complete -/
/-- What the value of the answer has at 'completions'; a RuntimeError with the value when this is not in it. For a value that is no dict: a TypeError for None, a bool and an int, and for a text or a list that has 'completions' in it, since these have no items by name. -/
def CompletionsAt (v : V) (w : World) (s : S) (y : R V) (K : V → Prop) : Prop :=
  let Bad : Prop := On (w.ask "format" [v] s) y fun t s => IsText t s y fun t => y = (.error (builtinX "RuntimeError" [] (cs "Failed to get valid completions. Got: " ++ t)), s)
  let Type_ (t : String) : Prop := y = (.error (builtinX "TypeError" [] (cs t)), s)
  match v with
  | .none => Type_ "argument of type 'NoneType' is not a container or iterable"
  | .bool _ => Type_ "argument of type 'bool' is not a container or iterable"
  | .int _ => Type_ "argument of type 'int' is not a container or iterable"
  | .str t => ((∃ a b, t = a ++ cs "completions" ++ b) → Type_ "string indices must be integers, not 'str'") ∧ ((¬∃ a b, t = a ++ cs "completions" ++ b) → Bad)
  | .dict l => IsNames (.dict l) s y fun l => (∀ c, l.lookup (cs "completions") = some c → K c) ∧ (l.lookup (cs "completions") = none → Bad)
  | v => IsList v s y fun l => (st "completions" ∈ l → Type_ "list indices must be integers or slices, not str") ∧ (¬st "completions" ∈ l → Bad)
/-- `self.completion_matches[state]`: the item of a list, or the character of a text, with that number, counted from the end when it is negative, None when there is none; a KeyError for a dict, whose names are texts, and a TypeError for None, a bool and an int -/
def PickAt (i : Int) (s : S) (y : R V) : Prop := Mine s "self.completion_matches" y fun v => match v with
  | .none => y = (.error (builtinX "TypeError" [] (cs "'NoneType' object is not subscriptable")), s)
  | .bool _ => y = (.error (builtinX "TypeError" [] (cs "'bool' object is not subscriptable")), s)
  | .int _ => y = (.error (builtinX "TypeError" [] (cs "'int' object is not subscriptable")), s)
  | .dict _ => y = (.error (builtinX "KeyError" ["LookupError"] (cs (toString i))), s)
  | .str t => ∀ c, Item (t.map fun c => .str [c]) i c → y = (.ok (c.getD .none), s)
  | v => IsList v s y fun l => ∀ c, Item l i c → y = (.ok (c.getD .none), s)
theorem getA_run (n c) (w : World) (s : S) : getA n c w s = match s.attrs n with | some v => (.ok v, s) | none => (.error (noAttr n c), s) := by unfold getA; cases s.attrs n <;> rfl
theorem item_picks {l : List V} {i : Int} {s : S} {y : R V} : (∀ c, Item l i c → y = (.ok (c.getD .none), s)) ↔ y = (.ok ((item l i).getD .none), s) := ⟨fun h => h _ (item_iff.2 rfl), fun h c q => by rw [item_iff.1 q]; exact h⟩
theorem index_no (n : String) (c) : ["IndexError"].any (noAttr (cs n) c).is = false := by
  have h1 : (cs "IndexError" == cs "AttributeError") = false := by decide
  have h2 : (cs "IndexError" == cs "Exception") = false := by decide
  have h3 : (cs "IndexError" == cs "BaseException") = false := by decide
  have h4 : (cs "IndexError" == cs "object") = false := by decide
  simp only [X.is, noAttr, builtinX, List.any_cons, List.any_nil, Bool.or_false, List.map_nil, List.cons_append, List.nil_append, List.contains_cons, List.contains_nil, h1, h2, h3, h4]
theorem index_not (t : String) (b : List String) (x : T) (h1 : (cs "IndexError" == cs t) = false) (h : (b.map cs).contains (cs "IndexError") = false) : ["IndexError"].any (builtinX t b x).is = false := by
  have h2 : (cs "IndexError" == cs "Exception") = false := by decide
  have h3 : (cs "IndexError" == cs "BaseException") = false := by decide
  have h4 : (cs "IndexError" == cs "object") = false := by decide
  simp only [X.is, builtinX, List.any_cons, List.any_nil, Bool.or_false, List.cons_append, List.contains_cons, List.contains_append, List.contains_nil, h, h1, h2, h3, h4]
theorem index_yes (x : T) : ["IndexError"].any (builtinX "IndexError" ["LookupError"] x).is = true := by
  have h1 : (cs "IndexError" == cs "IndexError") = true := beq_self_eq_true _
  simp only [X.is, builtinX, List.any_cons, List.any_nil, Bool.or_false, List.cons_append, List.contains_cons, h1, Bool.true_or]
theorem pickItem {l : List V} {i : Int} {x : T} {w : World} {s : S} : Else ((match item l i with | some c => pure c | none => raise (builtinX "IndexError" ["LookupError"] x) : M V) w s) ["IndexError"] (fun _ s => (.ok .none, s)) (fun a s => (.ok a, s)) = ((.ok ((item l i).getD .none), s) : R V) := by
  cases item l i with
  | some c => rfl
  | none => simp only [raise_run, Else, index_yes, if_true, Option.getD_none]
theorem pick_iff {i w s y} : PickAt i s y ↔ y = pickMatch i w s := by
  have e : pickMatch i w s = Then (getA (cs "self.completion_matches") "_PdbClient" w s) fun v s => Else (subscript v i w s) ["IndexError"] (fun _ s => (.ok .none, s)) fun a s => (.ok a, s) := by
    unfold pickMatch cl; rw [try_run, bind_run, getA_run]
    cases s.attrs (cs "self.completion_matches") with
    | none => simp only [then_error, Else, index_no, Bool.false_eq_true, if_false]
    | some v => simp only [then_ok, pure_run]
  rw [e]
  refine get_iff fun v => ?_
  have ty : ∀ x, ["IndexError"].any (typeX x).is = false := fun x => index_not "TypeError" [] x (by decide) (by decide)
  have li : ∀ v : V, IsList v s y (fun l => ∀ c, Item l i c → y = (.ok (c.getD .none), s)) ↔ y = Else ((do match item (← listM v) i with | some c => return c | none => raise (builtinX "IndexError" ["LookupError"] (cs "list index out of range")) : M V) w s) ["IndexError"] (fun _ s => (.ok .none, s)) fun a s => (.ok a, s) := fun v => by
    refine (isList_iff (w := w) (k := fun l s => (.ok ((item l i).getD .none), s)) fun l => item_picks).trans ?_
    rw [bind_run]; unfold listM
    cases v.members with
    | some l => simp only [pure_run, then_ok]; rw [pickItem]
    | none =>
      have h : ["IndexError"].any badShape.is = false := by decide
      simp only [raise_run, then_error, Else, h, Bool.false_eq_true, if_false]
  cases v with
  | none => simp only [subscript, raise_run, Else, ty, Bool.false_eq_true, if_false]; exact Iff.rfl
  | bool b => simp only [subscript, raise_run, Else, ty, Bool.false_eq_true, if_false]; exact Iff.rfl
  | int b => simp only [subscript, raise_run, Else, ty, Bool.false_eq_true, if_false]; exact Iff.rfl
  | dict l => simp only [subscript, raise_run, Else, index_not "KeyError" ["LookupError"] _ (by decide) (by decide), Bool.false_eq_true, if_false]
  | str t => exact item_picks.trans (by rw [← pickItem (x := cs "string index out of range") (w := w)]; exact Iff.rfl)
  | nil => exact li _
  | cons a b => exact li _
  | obj n => exact li _
  | meth n => exact li _
/-- `complete`. For state 0 the matches are forgotten; in a state other than 'pdb' and 'interact' the answer is None. Else the line without the blanks at its start, with '! ' before it within a block of lines, goes to the server, with the text and the two places, which are moved with the line. None when the writing has failed and when no answer comes; else the 'completions' of the answer are kept. Then, for each state, the match with that number. -/
def ClientCompleteAt (t : V) (i : Int) (w : World) (s : S) (y : R V) : Prop := On (w.ask "import readline" [] s) y fun _ s => (i = 0 →
    let s := s.put [(cs "self.completion_matches", .nil)]
    Mine s "self.state" y fun q => (¬(q = st "pdb" ∨ q = st "interact") → y = (.ok .none, s)) ∧ (¬¬(q = st "pdb" ∨ q = st "interact") →
      On (w.ask "readline.get_line_buffer" [] s) y fun o s => IsText o s y fun o => Mine s "self.multiline_block" y fun m => On (w.ask "readline.get_begidx" [] s) y fun b s => IsNumber b s y fun b => On (w.ask "readline.get_endidx" [] s) y fun e s => IsNumber e s y fun e =>
        Led o fun rest => ∀ line, line = (if m.truth = true then cs "! " ++ rest else rest) →
          On (w.ask "self._send" [] s [(cs "complete", dictV [(cs "text", t), (cs "line", .str line), (cs "begidx", .int (b + line.length - o.length)), (cs "endidx", .int (e + line.length - o.length))])]) y fun _ s =>
          Mine s "self.write_failed" y fun f => (f.truth = true → y = (.ok .none, s)) ∧ (¬f.truth = true → On (w.ask "self._readline" [] s) y fun p s => (p.truth = false → y = (.ok .none, s)) ∧ (¬p.truth = false →
            On (w.ask "json.loads" [p] s) y fun v s => CompletionsAt v w s y fun c => PickAt i (s.put [(cs "self.completion_matches", c)]) y)))) ∧ (¬i = 0 → PickAt i s y)
theorem completions_iff {v w s y K} {k : V → S → R V} (h : ∀ c, K c ↔ y = k c s) : CompletionsAt v w s y K ↔ y = Then (completionsOf v w s) fun o s => match o with
    | none => (do raise (builtinX "RuntimeError" [] (cs "Failed to get valid completions. Got: " ++ (← text (← call "format" [v])))) : M V) w s | some c => k c s := by
  have bad : ∀ s, (On (w.ask "format" [v] s) y fun t s => IsText t s y fun t => y = (.error (builtinX "RuntimeError" [] (cs "Failed to get valid completions. Got: " ++ t)), s)) ↔
      y = (do raise (builtinX "RuntimeError" [] (cs "Failed to get valid completions. Got: " ++ (← text (← call "format" [v])))) : M V) w s := fun s => by
    simp only [bind_run, ask_run]; exact on_iff fun _ _ => isText_iff fun _ => Iff.rfl
  have li : ∀ u : V, IsList u s y (fun l => (st "completions" ∈ l → y = (.error (builtinX "TypeError" [] (cs "list indices must be integers or slices, not str")), s)) ∧ (¬st "completions" ∈ l → On (w.ask "format" [v] s) y fun t s => IsText t s y fun t => y = (.error (builtinX "RuntimeError" [] (cs "Failed to get valid completions. Got: " ++ t)), s))) ↔
      y = Then ((do if st "completions" ∈ (← listM u) then raise (typeX (cs "list indices must be integers or slices, not str")) else return none : M (Option V)) w s) fun o s => match o with
        | none => (do raise (builtinX "RuntimeError" [] (cs "Failed to get valid completions. Got: " ++ (← text (← call "format" [v])))) : M V) w s | some c => k c s := fun u => by
    rw [bind_run, then_then]
    refine isList_iff fun l => ?_
    rw [ite_run, then_ite]; exact if_iff Iff.rfl (bad s)
  cases v with
  | none => exact Iff.rfl
  | bool b => exact Iff.rfl
  | int b => exact Iff.rfl
  | str t =>
    have q : (∃ a b, t = a ++ cs "completions" ++ b) ↔ cs "completions" <:+: t := ⟨fun ⟨a, b, e⟩ => ⟨a, b, e.symm⟩, fun ⟨a, b, e⟩ => ⟨a, b, e.symm⟩⟩
    unfold CompletionsAt completionsOf; simp only [q, ite_run, then_ite]; exact if_iff Iff.rfl (bad s)
  | dict l =>
    unfold CompletionsAt completionsOf; simp only [bind_run, then_then]
    refine isNames_iff fun l => (opt_iff (fun c => h c) (bad s)).trans ?_
    cases l.lookup (cs "completions") <;> rfl
  | nil => exact li _
  | cons a b => exact li _
  | obj n => exact li _
  | meth n => exact li _
theorem clientComplete_iff {t i w s y} : ClientCompleteAt t i w s y ↔ y = clientComplete t i w s := by
  unfold clientComplete askMatches cl; simp only [bind_run, ask_run, ite_run, set_run, then_ok, then_then, then_ite, pure_run, if_true]
  refine on_iff fun _ s => if_iff (get_iff fun _ => if_iff Iff.rfl (on_iff fun _ _ => isText_iff fun o => get_iff fun m => on_iff fun _ _ => isNumber_iff fun b => on_iff fun _ s => isNumber_iff fun e => ?_)) pick_iff
  rw [led_iff]
  have hl : (if m.truth = true then cs "! " else []) ++ lstrip o = if m.truth = true then cs "! " ++ lstrip o else lstrip o := by split <;> rfl
  rw [hl, forall_eq]
  generalize (if m.truth = true then cs "! " ++ lstrip o else lstrip o) = line
  rw [show b - ((o.length : Int) - line.length) = b + line.length - o.length by omega, show e - ((o.length : Int) - line.length) = e + line.length - o.length by omega]
  refine on_iff fun _ _ => get_iff fun _ => if_iff Iff.rfl (on_iff fun _ _ => if_iff Iff.rfl (on_iff fun _ s => ?_))
  refine (completions_iff (k := fun c s => pickMatch i w (s.put [(cs "self.completion_matches", c)])) fun c => pick_iff).trans ?_
  refine iff_of_eq (congrArg (y = ·) (congrArg (Then _) (funext fun o => funext fun s => ?_)))
  cases o with
  | none =>
    simp only [bind_run, ask_run]
    rcases w.ask "format" [_] s with ⟨e | a, s⟩
    · rfl
    · simp only [then_ok]; rcases text a w s with ⟨e | a, s⟩ <;> rfl
  | some c => simp only [bind_run, set_run, then_ok, pure_run, Bool.false_eq_true, if_false]

/-! ### _connect -/
theorem ofHex_lt : ∀ {l : List Nat}, (∀ d ∈ l, d < 16) → ofHex l < 16 ^ l.length
  | [], _ => by simp [ofHex]
  | d :: l, h => by
    have e : ofHex (d :: l) = d * 16 ^ l.length + ofHex l := by rw [show d :: l = [d] ++ l from rfl, ofHex_append]; simp [ofHex]
    have := ofHex_lt fun x hx => h x (List.mem_cons_of_mem _ hx)
    have hd := h d (by simp)
    rw [e, List.length_cons, Nat.pow_succ]
    have : d * 16 ^ l.length ≤ 15 * 16 ^ l.length := Nat.mul_le_mul_right _ (by omega)
    omega
theorem ofHex_one : ∀ {a b : List Nat}, a.length = b.length → (∀ d ∈ a, d < 16) → (∀ d ∈ b, d < 16) → ofHex a = ofHex b → a = b
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, h, _, _, _ => by simp at h
  | _ :: _, [], h, _, _, _ => by simp at h
  | x :: a, y :: b, h, h1, h2, e => by
    have hl : a.length = b.length := by simpa using h
    have e1 : ∀ d (l : List Nat), ofHex (d :: l) = d * 16 ^ l.length + ofHex l := fun d l => by rw [show d :: l = [d] ++ l from rfl, ofHex_append]; simp [ofHex]
    have la := ofHex_lt fun d hd => h1 d (List.mem_cons_of_mem _ hd)
    have lb := ofHex_lt fun d hd => h2 d (List.mem_cons_of_mem _ hd)
    rw [e1, e1, ← hl] at e; rw [← hl] at lb
    have hx : x = y := by
      have p : 0 < 16 ^ a.length := Nat.pow_pos (by decide)
      have q : ∀ d r, r < 16 ^ a.length → (d * 16 ^ a.length + r) / 16 ^ a.length = d := fun d r hr => by rw [Nat.add_comm, Nat.add_mul_div_right _ _ p, Nat.div_eq_of_lt hr, Nat.zero_add]
      have := congrArg (· / 16 ^ a.length) e
      simp only [q _ _ la, q _ _ lb] at this; exact this
    subst hx
    rw [ofHex_one hl (fun d hd => h1 d (List.mem_cons_of_mem _ hd)) (fun d hd => h2 d (List.mem_cons_of_mem _ hd)) (by omega)]
/-- t is n with the format 08X: a minus sign for a negative one, and the digits of base 16, 0 to 9 and A to F, of its size, as few as there can be but so many that t has 8 characters. -/
def Hex8 (n : Int) (t : T) : Prop := ∃ ds : List Nat, t = (if n < 0 then cs "-" else []) ++ ds.map (fun d => (cs "0123456789ABCDEF").getD d 0) ∧ (∀ d ∈ ds, d < 16) ∧ ofHex ds = n.natAbs ∧ 8 ≤ t.length ∧ (t.length = 8 ∨ 16 ^ (ds.length - 1) ≤ n.natAbs)
theorem hexOf_lt (n : Nat) : ∀ d ∈ hexOf n, d < 16 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    unfold hexOf
    by_cases h : n < 16
    · simp only [h, dif_pos, List.mem_singleton]; intro d q; rw [q]; exact h
    · simp only [h, dif_neg, not_false_eq_true, List.mem_append, List.mem_singleton]; rintro d (q | q)
      · exact ih _ (by omega) d q
      · rw [q]; omega
theorem hexChar_is : ∀ d < 16, hexChar d = (cs "0123456789ABCDEF").getD d 0 := by decide
theorem hex8_iff {n t} : Hex8 n t ↔ t = hex8 n := by
  obtain ⟨a, b, c, d⟩ := hexOf_spec n.natAbs
  have sg : (if n < 0 then cs "-" else []).length = if n < 0 then 1 else 0 := by split <;> rfl
  have h16 : ∀ x ∈ List.replicate ((if n < 0 then 7 else 8) - (hexOf n.natAbs).length) 0 ++ hexOf n.natAbs, x < 16 := fun x hx => by
    rcases List.mem_append.1 hx with q | q
    · rw [List.eq_of_mem_replicate q]; decide
    · exact hexOf_lt _ x q
  have key : Hex8 n (hex8 n) := by
    refine ⟨List.replicate ((if n < 0 then 7 else 8) - (hexOf n.natAbs).length) 0 ++ hexOf n.natAbs, ?_, h16, ?_, ?_, ?_⟩
    · unfold hex8; congr 1; exact List.map_congr_left fun x hx => hexChar_is x (h16 x hx)
    · rw [ofHex_pad, a]
    · unfold hex8; rw [List.length_append, List.length_map, List.length_append, List.length_replicate]; by_cases h : n < 0 <;> simp only [h, if_true, if_false, List.length_cons, List.length_nil] <;> omega
    · unfold hex8; simp only [List.length_append, List.length_map, List.length_replicate]
      by_cases h : (hexOf n.natAbs).length ≤ if n < 0 then 7 else 8
      · left; by_cases q : n < 0 <;> simp only [q, if_true, if_false, List.length_cons, List.length_nil] at h ⊢ <;> omega
      · right; rcases d with d | d
        · split at h <;> omega
        · rw [show (if n < 0 then 7 else 8) - (hexOf n.natAbs).length = 0 by omega, Nat.zero_add]; exact d
  refine ⟨fun h => ?_, fun h => by rw [h]; exact key⟩
  obtain ⟨xs, e1, l1, v1, m1, n1⟩ := h
  obtain ⟨ys, e2, l2, v2, m2, n2⟩ := key
  have t1 : t.length = (if n < 0 then 1 else 0) + xs.length := by rw [e1, List.length_append, sg, List.length_map]
  have t2 : (hex8 n).length = (if n < 0 then 1 else 0) + ys.length := by rw [e2, List.length_append, sg, List.length_map]
  have up1 := ofHex_lt l1; have up2 := ofHex_lt l2
  rw [v1] at up1; rw [v2] at up2
  have hl : xs.length = ys.length := by
    rcases Nat.lt_trichotomy xs.length ys.length with q | q | q
    · exfalso; rcases n2 with k | k
      · omega
      · have := Nat.pow_le_pow_right (n := 16) (by decide) (show xs.length ≤ ys.length - 1 by omega); omega
    · exact q
    · exfalso; rcases n1 with k | k
      · omega
      · have := Nat.pow_le_pow_right (n := 16) (by decide) (show ys.length ≤ xs.length - 1 by omega); omega
  rw [e1, e2, ofHex_one hl l1 l2 (v1.trans v2.symm)]
/-- `_connect`: a file made of a connection to the address, which is closed then whatever happened; a _PdbServer with this file, the address for its signals only when a thread for them is asked for, and colorize; the file is closed when the server is gone. When there is a Pdb already this is an error for the client; so is a version other than that of the server, which is asked for again for the text; else the server traces the frame, with the lines of the commands. -/
def ConnectAt (host port frame : V) (commands : T) (version : Int) (thread colorize : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "socket.create_connection" [V.list [host, port]] s) y fun c s =>
  Step (Ends (fun x => x = w.ask "makefile" [c, st "rwb"] s) fun s => w.ask "close" [c] s) y fun f s =>
  On (w.ask "_PdbServer" [f] s [(cs "signal_server", if thread.truth = true then V.list [host, port] else .none), (cs "colorize", colorize)]) y fun p s =>
  On (w.ask "weakref.finalize" [p, V.list [.meth (cs "close"), f]] s) y fun _ s => Get s "Pdb._last_pdb_instance" "Pdb" y fun l =>
  (l ≠ .none → On (w.ask "error" [p, st "Another PDB instance is already attached."] s) y fun _ s => y = (.ok .none, s)) ∧
  (¬l ≠ .none → On (w.ask "protocol_version" [p] s) y fun v s => IsNumber v s y fun v =>
    (version ≠ v → On (w.ask "protocol_version" [p] s) y fun v s => IsNumber v s y fun v => ∀ target own, Hex8 v target → Hex8 version own →
      On (w.ask "error" [p, .str (cs "The target process is running a Python version that is incompatible with this PDB module.\nTarget process pdb protocol version: 0x" ++ target ++ cs "\nLocal pdb module's protocol version: 0x" ++ own)] s) y fun _ s => y = (.ok .none, s)) ∧
    (¬version ≠ v → On (w.ask "set_trace" [p] s [(cs "frame", frame), (cs "commands", V.list ((StrSearch.strSplitlines commands false).map .str))]) y fun _ s => y = (.ok .none, s)))
theorem connect_iff {a b c d e f g w s y} : ConnectAt a b c d e f g w s y ↔ y = connect a b c d e f g w s := by
  unfold connect closingM; simp only [bind_run, ask_run, ite_run]
  refine on_iff fun _ _ => step_iff (fun _ => ends_iff (fun _ => Iff.rfl) fun _ => rfl) fun _ _ => on_iff fun _ _ => on_iff fun _ _ => get_iff fun _ => if_iff (on_iff fun _ _ => Iff.rfl)
    (on_iff fun _ _ => isNumber_iff fun _ => if_iff (on_iff fun _ _ => isNumber_iff fun v => ?_) (on_iff fun _ _ => Iff.rfl))
  simp only [hex8_iff]
  exact ⟨fun l => (on_iff fun _ _ => Iff.rfl).1 (l _ _ rfl rfl), fun l t o ht ho => by rw [ht, ho]; exact (on_iff fun _ _ => Iff.rfl).2 l⟩

/-! ### attach -/
/-- The exit of the file: it is told the class of the exception, or None; by an answer that is true it takes this away, and the answer is None. -/
def FileLeft (f : V) (w : World) (r y : R V) : Prop := (∀ v s, r = (.ok v, s) → On (w.ask "__exit__" [f, .none] s) y fun _ s => y = (.ok v, s)) ∧
  ∀ e s, r = (.error e, s) → On (w.ask "__exit__" [f, .str (e.mro.headD [])] s) y fun a s => (a.truth = true → y = (.ok .none, s)) ∧ (¬a.truth = true → y = (.error e, s))
theorem fileLeft_iff {f w r y} : FileLeft f w r y ↔ y = leavingF f w r := by
  rcases r with ⟨e | a, s⟩
  · have k : ∀ y : R V, (On (w.ask "__exit__" [f, .str (e.mro.headD [])] s) y fun a s => (a.truth = true → y = (.ok .none, s)) ∧ (¬a.truth = true → y = (.error e, s))) ↔ y = leavingF f w (.error e, s) := fun y => on_iff fun _ _ => if_iff Iff.rfl Iff.rfl
    exact ⟨fun l => (k y).1 (l.2 e s rfl), fun l => ⟨fun _ _ q => (by cases q), fun _ _ q => by cases q; exact (k y).2 l⟩⟩
  · have k : ∀ y : R V, (On (w.ask "__exit__" [f, .none] s) y fun _ s => y = (.ok a, s)) ↔ y = leavingF f w (.ok a, s) := fun y => on_iff fun _ _ => Iff.rfl
    exact ⟨fun l => (k y).1 (l.1 a s rfl), fun l => ⟨fun _ _ q => (by cases q; exact (k y).2 l), fun _ _ q => by cases q⟩⟩
def IsBool {β : Type} (v : V) (s : S) (y : R β) (K : Bool → Prop) : Prop := (∀ b, v = .bool b → K b) ∧ ((∀ b, v ≠ .bool b) → y = (.error badShape, s))
theorem isBool_iff {β : Type} {v} {s : S} {y : R β} {K} {k : Bool → S → R β} {w} (h : ∀ t, K t ↔ y = k t s) : IsBool v s y K ↔ y = Then (boolM v w s) k := by
  unfold boolM; split
  · rename_i b; exact ⟨fun l => (h b).1 (l.1 b rfl), fun l => ⟨fun _ q => (by cases q; exact (h b).2 l), fun q => absurd rfl (q b)⟩⟩
  · rename_i n; exact ⟨fun l => l.2 fun b q => n b q, fun l => ⟨fun b q => absurd q (n b), fun _ => l⟩⟩
/-- An int that is not negative -/
def IsNat {β : Type} (v : V) (s : S) (y : R β) (K : Nat → Prop) : Prop := (∀ n : Nat, v = .int n → K n) ∧ ((∀ n : Nat, v ≠ .int n) → y = (.error badShape, s))
theorem isNat_iff {β : Type} {v} {s : S} {y : R β} {K} {k : Nat → S → R β} {w} (h : ∀ t, K t ↔ y = k t s) : IsNat v s y K ↔ y = Then (natM v w s) k := by
  unfold natM; split
  · rename_i b; exact ⟨fun l => (h b).1 (l.1 b rfl), fun l => ⟨fun _ q => (by cases q; exact (h b).2 l), fun q => absurd rfl (q b)⟩⟩
  · rename_i n; exact ⟨fun l => l.2 fun b q => n b q, fun l => ⟨fun b q => absurd q (n b), fun _ => l⟩⟩
/-- What the other process runs: it imports pdb and sys, and calls pdb._connect with this host and port, its own frame, the JSON of the commands, the version, and the two bools. -/
def Script (port version : Int) (commands : T) (thread colorize : Bool) : T := cs "\nimport pdb, sys\npdb._connect(\n    host=\"localhost\",\n    port=" ++ cs (toString port) ++ cs ",\n    frame=sys._getframe(1),\n    commands=" ++ commands ++ cs ",\n    version=" ++ cs (toString version) ++
  cs ",\n    signal_raising_thread=" ++ cs (if thread = true then "True" else "False") ++ cs ",\n    colorize=" ++ cs (if colorize = true then "True" else "False") ++ cs ",\n)\n"
/-- The mode of the file with the bits 4 and 32 set, so that the group and the others can read it -/
def Readable (mode m : Nat) : Prop := ∀ i, m.testBit i = (mode.testBit i || i == 2 || i == 5)
theorem readable_iff {a b} : Readable a b ↔ b = a ||| 36 := by
  have k : ∀ i, Nat.testBit 36 i = (i == 2 || i == 5) := fun i => by
    by_cases h : i < 6
    · have : ∀ i < 6, Nat.testBit 36 i = (i == 2 || i == 5) := by decide
      exact this i h
    · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 36 < 2 ^ 6) (Nat.pow_le_pow_right (by decide) (by omega)))]
      have h1 : (i == 2) = false := by simp; omega
      have h2 : (i == 5) = false := by simp; omega
      rw [h1, h2]; rfl
  constructor
  · intro h; exact Nat.eq_of_testBit_eq fun i => by rw [h i, Nat.testBit_or, k, Bool.or_assoc]
  · intro h i; rw [h, Nat.testBit_or, k, Bool.or_assoc]
/-- The script is written and closed, made readable, and given to sys.remote_exec with the pid by its name. win is whether sys.platform is 'win32'. -/
def ScriptAt (pid port f : V) (commands : List T) (win : Bool) (w : World) (s : S) (y : R Bool) : Prop := On (w.ask "_colorize.can_colorize" [] s) y fun color s => IsNumber port s y fun port =>
  On (w.ask "json.dumps" [.str (List.intercalate (cs "\n") commands)] s) y fun c s => IsText c s y fun c => On (w.ask "_PdbServer.protocol_version" [] s) y fun v s => IsNumber v s y fun v => IsBool color s y fun color =>
  On (w.ask "write" [f, .str (Script port v c win color)] s) y fun _ s => On (w.ask "close" [f] s) y fun _ s => On (w.ask "name" [f] s) y fun n s => On (w.ask "os.stat st_mode" [n] s) y fun mode s => IsNat mode s y fun mode =>
  On (w.ask "name" [f] s) y fun n s => ∀ m, Readable mode m → On (w.ask "os.chmod" [n, .int m] s) y fun _ s => On (w.ask "name" [f] s) y fun n s => On (w.ask "sys.remote_exec" [pid, n] s) y fun _ s => y = (.ok win, s)
theorem bool_text (b : Bool) : boolText b = cs (if b = true then "True" else "False") := by cases b <;> rfl
theorem script_iff {pid port f c w s y} : ScriptAt pid port f c (decide (sysV s "sys.platform" = st "win32")) w s y ↔ y = sendScript pid port f c w s := by
  unfold sendScript getS; simp only [bind_run, ask_run, then_ok, pure_run]
  refine on_iff fun _ _ => isNumber_iff fun _ => on_iff fun _ _ => isText_iff fun _ => on_iff fun _ _ => isNumber_iff fun _ => isBool_iff fun _ => ?_
  unfold scriptOf Script Bd.num; simp only [bool_text]
  refine on_iff fun _ _ => on_iff fun _ _ => on_iff fun _ _ => on_iff fun _ _ => isNat_iff fun _ => on_iff fun _ _ => ?_
  simp only [readable_iff, forall_eq]
  exact on_iff fun _ _ => on_iff fun _ _ => on_iff fun _ _ => Iff.rfl
/-- The client that connects: its socket is closed at the end whatever happened. With win there is a second connection for the interrupts, without blocking, closed before the first. A _PdbClient with the pid and these runs its loop. -/
def AcceptAt (pid server : V) (win : Bool) (w : World) (s : S) (y : R V) : Prop :=
  let Runs (sock interrupt : V) (s : S) (x : R V) : Prop := On (w.ask "_PdbClient" [pid, sock, interrupt] s) x fun c s => On (w.ask "cmdloop" [c] s) x fun _ s => x = (.ok .none, s)
  On (w.ask "accept" [server] s) y fun p s => IsPair p s y fun sock _ => Ends (fun x => (win = true → On (w.ask "accept" [server] s) x fun p s => IsPair p s x fun i _ =>
      Ends (fun x => On (w.ask "setblocking" [i, .bool false] s) x fun _ s => Runs sock i s x) (fun s => w.ask "close" [i] s) x) ∧ (¬win = true → Runs sock .none s x)) (fun s => w.ask "close" [sock] s) y
theorem accept_iff {pid server b w s y} : AcceptAt pid server b w s y ↔ y = accepted pid server b w s := by
  unfold accepted closingM runClient; simp only [bind_run, ask_run]
  refine on_iff fun _ _ => isPair_iff fun _ _ => ends_iff (fun _ => ?_) fun _ => rfl
  simp only [ite_run, bind_run, ask_run]
  refine if_iff (on_iff fun _ _ => isPair_iff fun _ _ => ends_iff (fun _ => ?_) fun _ => rfl) (on_iff fun _ _ => on_iff fun _ _ => Iff.rfl)
  simp only [bind_run, ask_run]; exact on_iff fun _ _ => on_iff fun _ _ => on_iff fun _ _ => Iff.rfl
/-- `attach`: a server at a free port of localhost, closed at the end whatever happened; within it a new file, whose exit is called whatever happened, for the script; and then the client -/
def AttachToAt (pid : V) (commands : List T) (w : World) (s : S) (y : R V) : Prop := On (w.ask "socket.create_server" [V.list [st "localhost", .int 0]] s) y fun server s => Ends (fun x =>
  On (w.ask "getsockname" [server] s) x fun a s => IsPair a s x fun _ port => On (w.ask "tempfile.NamedTemporaryFile" [st "w"] s [(cs "delete_on_close", .bool false)]) x fun file s => On (w.ask "__enter__" [file] s) x fun f s =>
    ∀ z : R V, Step (ScriptAt pid port f commands (decide (sysV s "sys.platform" = st "win32")) w s) z (fun win s => AcceptAt pid server win w s z) → FileLeft file w z x) (fun s => w.ask "close" [server] s) y
theorem attachTo_iff {pid c w s y} : AttachToAt pid c w s y ↔ y = attachTo pid c w s := by
  unfold attachTo closingM; simp only [bind_run, ask_run]
  refine on_iff fun _ _ => ends_iff (fun x => ?_) fun _ => rfl
  simp only [bind_run, ask_run]
  rename_i server _
  refine on_iff fun _ _ => isPair_iff fun _ port => on_iff fun _ _ => on_iff fun f s => ?_
  have k : ∀ z : R V, Step (ScriptAt pid port f c (decide (sysV s "sys.platform" = st "win32")) w s) z (fun win s => AcceptAt pid server win w s z) ↔ z = Then (sendScript pid port f c w s) fun win s => accepted pid server win w s := fun z => step_iff (fun _ => script_iff) fun _ _ => accept_iff
  exact ⟨fun l => fileLeft_iff.1 (l _ ((k _).2 rfl)), fun l z hz => by rw [(k z).1 hz]; exact fileLeft_iff.2 l⟩
/-- The default of the commands: none -/
def AttachArgs (p : V → Option (List T) → M V) : Prop := ∀ pid commands c, Arg commands [] c → ∀ w s, AttachToAt pid c w s (p pid commands w s)
theorem attachArgs_proven : AttachArgs attachA := fun _ _ _ h _ _ => by rw [arg_iff.1 h]; exact attachTo_iff.2 rfl
end PyLean.TextLibs.Pdb.Out
