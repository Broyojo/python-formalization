import PyLean.CoreLibs.Syh.Laws

/-! Syh: the functions as they are written have the laws, and the laws leave one answer. -/

namespace PyLean.CoreLibs.Syh
open PyLean.CoreLibs.Flp (T cs)
open PyLean.CoreLibs.Cwx (Err)

section
variable {O S : Type} (W : World O S)
theorem then_error {A R' : Type} {e : Err} {s : S} {r : R'} {raised : Err → S → R'} {next : A → S → Prop} (h : r = raised e s) : Then (.error e, s) r raised next := ⟨fun _ _ q => by cases q; exact h, fun _ _ q => by cases q⟩
theorem then_ok {A R' : Type} {a : A} {s : S} {r : R'} {raised : Err → S → R'} {next : A → S → Prop} (h : next a s) : Then (.ok a, s) r raised next := ⟨fun _ _ q => by (cases q), fun _ _ q => by cases q; exact h⟩
theorem lastDot_none : ∀ {l : List Nat}, lastDot l = none ↔ 46 ∉ l
  | [] => by simp [lastDot]
  | c :: l => by
    have ih := @lastDot_none l
    unfold lastDot
    cases h : lastDot l with
    | some p =>
      have : 46 ∈ l := Classical.byContradiction fun n => by rw [ih.2 n] at h; cases h
      simp [this]
    | none =>
      have := ih.1 h
      by_cases c46 : c = 46
      · simp [c46]
      · simp [c46, this, Ne.symm c46]
theorem lastDot_at : ∀ (a b : List Nat), 46 ∉ b → lastDot (a ++ 46 :: b) = some (a, b)
  | [], b, h => by rw [List.nil_append, lastDot, lastDot_none.2 h]; rfl
  | c :: a, b, h => by rw [List.cons_append, lastDot, lastDot_at a b h]
theorem lastDot_some : ∀ {l a b : List Nat}, lastDot l = some (a, b) → l = a ++ 46 :: b ∧ 46 ∉ b
  | [], _, _, h => by cases h
  | c :: l, a, b, h => by
    unfold lastDot at h
    cases q : lastDot l with
    | some p =>
      obtain ⟨a', b'⟩ := p
      rw [q] at h; cases h
      have := lastDot_some q
      exact ⟨by rw [this.1]; rfl, this.2⟩
    | none =>
      rw [q] at h
      by_cases c46 : c = 46
      · simp only [if_pos c46] at h; cases h; exact ⟨by rw [c46]; rfl, lastDot_none.1 q⟩
      · simp only [if_neg c46] at h; cases h
theorem warn_ok (envar : List Nat) (s : S) : Ignored W envar s (warn_ W envar s) := by
  unfold Ignored warn_
  rcases W.warn (cs "Ignoring unimportable $PYTHONBREAKPOINT: \"") envar (cs "\"") s with ⟨e | u, t⟩
  · exact then_error rfl
  · exact then_ok rfl
/-- The part found of breakpoint_ -/
def calls_ (envar : List Nat) (args : List O) (kwargs : List (O × O)) (modulepath : O) (attrname : List Nat) (s : S) : R O S := match W.import_ modulepath s with
  | (.error e, s) => if W.isImportError e = true then warn_ W envar s else (.error e, s)
  | (.ok module, s) => match W.getattr module attrname s with
    | (.error e, s) => if W.isAttributeError e = true then warn_ W envar s else (.error e, s)
    | (.ok hook, s) => W.call hook args kwargs s
theorem calls_ok (envar : List Nat) (args : List O) (kwargs : List (O × O)) (m : O) (attr : List Nat) (s : S) : Calls W envar m attr args kwargs s (calls_ W envar args kwargs m attr s) := by
  unfold Calls calls_
  rcases W.import_ m s with ⟨e | m, t⟩
  · refine ⟨fun _ _ h => ?_, fun _ _ h => by cases h⟩
    cases h
    exact ⟨fun h => by dsimp only; rw [if_pos h]; exact warn_ok .., fun h => by dsimp only; rw [if_neg (by rw [h]; decide)]⟩
  refine ⟨fun _ _ h => by (cases h), fun _ _ h => ?_⟩
  cases h; dsimp only
  rcases W.getattr m attr t with ⟨e | hook, u⟩
  · refine ⟨fun _ _ h => ?_, fun _ _ h => by cases h⟩
    cases h
    exact ⟨fun h => by dsimp only; rw [if_pos h]; exact warn_ok .., fun h => by dsimp only; rw [if_neg (by rw [h]; decide)]⟩
  exact ⟨fun _ _ h => by (cases h), fun _ _ h => by cases h; rfl⟩
/-- The part go of breakpoint_ -/
def hooked_ (args : List O) (kwargs : List (O × O)) (s : S) (envar : List Nat) : R O S := match lastDot envar with
  | none => calls_ W envar args kwargs W.builtins envar s
  | some (a, b) => if a ≠ [] then match W.str a s with
      | (.error e, s) => (.error e, s)
      | (.ok modulepath, s) => calls_ W envar args kwargs modulepath b s
    else warn_ W envar s
theorem hooked_ok (args : List O) (kwargs : List (O × O)) (s : S) (envar : List Nat) : Hooked W envar args kwargs s (hooked_ W args kwargs s envar) := by
  unfold hooked_
  refine ⟨fun h => by rw [lastDot_none.2 h]; exact calls_ok .., fun a b e h => ?_⟩
  have := lastDot_at a b h
  rw [← e] at this; rw [this]; dsimp only
  refine ⟨fun h => by rw [if_neg (fun x => x h)]; exact warn_ok .., fun h => ?_⟩
  rw [if_pos h]
  rcases W.str a s with ⟨e | m, t⟩
  · exact then_error rfl
  · exact then_ok (calls_ok ..)
theorem breakpoint_eq (args : List O) (kwargs : List (O × O)) (s : S) : breakpoint_ W args kwargs s = match getenv_ W (ascii "PYTHONBREAKPOINT") s with
    | none => hooked_ W args kwargs s (ascii "pdb.set_trace")
    | some e => if e.length = 0 then hooked_ W args kwargs s (ascii "pdb.set_trace") else if e = [48] then (.ok W.nothing, s) else hooked_ W args kwargs s e := rfl
theorem topmost_ok : ∀ stack : List (Option O), Handled stack (topmost_ stack)
  | [] => ⟨fun _ h => by (cases h), fun _ _ h => by cases h⟩
  | [none] => ⟨fun _ h => by (cases h), fun _ x h => by simpa using h⟩
  | none :: y :: l => by
    have ih := topmost_ok (y :: l)
    refine ⟨fun v h => ?_, fun h x m => ?_⟩
    · obtain ⟨pre, post, e, p⟩ := ih.1 v h
      exact ⟨none :: pre, post, by rw [e]; rfl, fun x m => by rcases List.mem_cons.1 m with m | m; exact m; exact p x m⟩
    · rcases List.mem_cons.1 m with m | m
      · exact m
      · exact ih.2 h x m
  | some e :: l => by
    have : topmost_ (some e :: l) = some e := by cases l <;> rfl
    rw [this]
    exact ⟨fun v h => by cases h; exact ⟨[], l, rfl, fun _ m => by cases m⟩, fun h => by cases h⟩
theorem handled_one {stack : List (Option O)} {a b : Option O} (x : Handled stack a) (y : Handled stack b) : a = b := by
  have key : ∀ (stack pre post pre' post' : List (Option O)) (v w : O), stack = pre ++ some v :: post → stack = pre' ++ some w :: post' → (∀ x ∈ pre, x = none) → (∀ x ∈ pre', x = none) → v = w := by
    intro stack pre
    induction pre generalizing stack with
    | nil =>
      intro post pre' post' v w e e' _ h
      subst e
      cases pre' with
      | nil => cases e'; rfl
      | cons p pre' => cases e'; have := h _ List.mem_cons_self; cases this
    | cons p pre ih =>
      intro post pre' post' v w e e' h h'
      subst e
      cases pre' with
      | nil => cases e'; have := h _ List.mem_cons_self; cases this
      | cons p' pre' =>
        have : pre ++ some v :: post = pre' ++ some w :: post' := (List.cons.inj e').2
        exact ih _ post pre' post' v w rfl this (fun x m => h x (List.mem_cons_of_mem _ m)) (fun x m => h' x (List.mem_cons_of_mem _ m))
  cases a with
  | none => cases b with
    | none => rfl
    | some w => obtain ⟨p, q, e, _⟩ := y.1 w rfl; have := x.2 rfl (some w) (by rw [e]; simp); cases this
  | some v => cases b with
    | none => obtain ⟨p, q, e, _⟩ := x.1 v rfl; have := y.2 rfl (some v) (by rw [e]; simp); cases this
    | some w => obtain ⟨p, q, e, h⟩ := x.1 v rfl; obtain ⟨p', q', e', h'⟩ := y.1 w rfl; rw [key _ _ _ _ _ _ _ e e' h h']
/-- The part last of displayhook_ -/
def last_ (builtins outf o : O) (s : S) : R O S := match W.write W.newline outf true s with
  | (.error e, s) => (.error e, s)
  | (.ok _, s) => match W.setUnderscore builtins o s with
    | (.error e, s) => (.error e, s)
    | (.ok _, s) => (.ok W.nothing, s)
theorem last_ok (builtins outf o : O) (s : S) : Last W builtins outf o s (some (last_ W builtins outf o s)) := by
  unfold Last last_
  rcases W.write W.newline outf true s with ⟨e | u, t⟩
  · exact then_error rfl
  refine then_ok ?_
  dsimp only
  rcases W.setUnderscore builtins o t with ⟨e | u, t⟩
  · exact then_error rfl
  · exact then_ok rfl
theorem law : Law fns where
  breakpoint W args kwargs s := by
    dsimp only [fns]
    rw [breakpoint_eq]
    unfold getenv_
    refine ⟨fun h => ?_, fun i => ⟨fun h => ?_, fun e h n1 n2 => ?_⟩⟩
    · by_cases i : W.ignoreEnv s = true
      · rw [if_pos i]; exact hooked_ok ..
      rw [if_neg i]
      rcases h with h | h | h
      · exact absurd h i
      · rw [h]; exact hooked_ok ..
      · rw [h]; exact hooked_ok ..
    · rw [if_neg (by rw [i]; decide), h]; rfl
    · rw [if_neg (by rw [i]; decide), h]; dsimp only
      rw [if_neg (fun x => n1 (List.length_eq_zero_iff.1 x)), if_neg n2]
      exact hooked_ok ..
  unencodable W outf o s := by
    dsimp only [fns]; unfold unencodable_
    rcases W.encoding outf s with ⟨e | enc, s⟩
    · exact then_error rfl
    refine then_ok ?_; dsimp only
    rcases W.utf8 enc s with ⟨e | enc, s⟩
    · exact then_error rfl
    refine then_ok ?_; dsimp only
    rcases W.repr o s with ⟨e | repr, s⟩
    · exact then_error rfl
    refine then_ok ?_; dsimp only
    rcases W.encode repr enc (cs "backslashreplace") s with ⟨e | encoded, s⟩
    · exact then_error rfl
    refine then_ok ?_; dsimp only
    rcases W.buffer outf s with ⟨e | _ | b, s⟩
    · exact then_error rfl
    · refine then_ok ⟨fun _ h => by (cases h), fun _ => ?_⟩; dsimp only
      rcases W.decode encoded enc (cs "strict") s with ⟨e | t, s⟩
      · exact ⟨fun _ _ _ => rfl, fun _ _ h => by cases h⟩
      · exact ⟨fun _ _ h => by (cases h), fun _ _ h => by cases h; rfl⟩
    · refine then_ok ⟨fun _ h => ?_, fun h => by cases h⟩; cases h; dsimp only
      rcases W.callWrite b encoded s with ⟨e | t, s⟩
      · exact then_error rfl
      · exact then_ok rfl
  displayhook W o s := by
    dsimp only [fns]; unfold displayhook_
    rcases W.module s with ⟨e | _ | builtins, s⟩
    · exact then_error rfl
    · exact then_ok ⟨fun _ => rfl, fun _ h => by cases h⟩
    refine then_ok ⟨fun h => by (cases h), fun _ h => ?_⟩
    cases h; dsimp only
    refine ⟨fun h => if_pos h, fun h => ?_⟩
    rw [if_neg h]
    rcases W.setUnderscore builtins W.nothing s with ⟨e | u, s⟩
    · exact then_error rfl
    refine then_ok ?_; dsimp only
    rcases W.stdout s with ⟨e | outf, s⟩
    · exact then_error rfl
    refine then_ok ?_; dsimp only
    refine ⟨fun h => if_pos h, fun h => ?_⟩
    rw [if_neg h]
    rcases W.write o outf false s with ⟨e | u, s⟩
    · refine ⟨fun _ h => by (cases h), fun _ _ h => ?_⟩
      cases h; dsimp only
      refine ⟨fun h => by rw [if_neg (by rw [h]; decide)], fun h => ?_⟩
      rw [if_pos h]
      refine ⟨fun h => by rw [h], fun _ _ h => by rw [h], fun _ h => ?_⟩
      rw [h]; exact last_ok ..
    · exact ⟨fun _ h => by cases h; exact last_ok .., fun _ _ h => by cases h⟩
  excepthook _ _ _ _ _ := rfl
  exception W stack s e h := by
    have := handled_one (topmost_ok stack) h
    dsimp only [fns]; unfold exception_; rw [this]
    exact ⟨fun _ h => by rw [h], fun h => by rw [h]⟩
  excInfo W stack s e h := by
    have := handled_one (topmost_ok stack) h
    dsimp only [fns]; unfold excInfo_; rw [this]
  unraisablehook _ _ _ := rfl
  exit _ _ := ⟨fun _ => rfl, rfl⟩
end

/-! ### The laws leave one answer -/
section
variable {F : Fns} (q : Law F) {O S : Type} (W : World O S)
theorem then_one {A R' : Type} {c : Except Err A × S} {a b : R'} {raised : Err → S → R'} {n n' : A → S → Prop} (x : Then c a raised n) (y : Then c b raised n') (h : ∀ v s, c = (.ok v, s) → n v s → n' v s → a = b) : a = b := by
  obtain ⟨e | v, s⟩ := c
  · exact (x.1 _ _ rfl).trans (y.1 _ _ rfl).symm
  · exact h v s rfl (x.2 _ _ rfl) (y.2 _ _ rfl)
theorem ignored_one {envar : List Nat} {s : S} {a b : R O S} (x : Ignored W envar s a) (y : Ignored W envar s b) : a = b := then_one x y fun _ _ _ p q => p.trans q.symm
theorem calls_one {envar : List Nat} {m : O} {attr : List Nat} {args : List O} {kwargs : List (O × O)} {s : S} {a b : R O S} (x : Calls W envar m attr args kwargs s a) (y : Calls W envar m attr args kwargs s b) : a = b := by
  rcases c : W.import_ m s with ⟨e | m', t⟩
  · have x := x.1 _ _ c; have y := y.1 _ _ c
    cases i : W.isImportError e with
    | true => exact ignored_one W (x.1 i) (y.1 i)
    | false => exact (x.2 i).trans (y.2 i).symm
  · have x := x.2 _ _ c; have y := y.2 _ _ c
    rcases c : W.getattr m' attr t with ⟨e | h, u⟩
    · have x := x.1 _ _ c; have y := y.1 _ _ c
      cases i : W.isAttributeError e with
      | true => exact ignored_one W (x.1 i) (y.1 i)
      | false => exact (x.2 i).trans (y.2 i).symm
    · exact (x.2 _ _ c).trans (y.2 _ _ c).symm
theorem hooked_one {envar : List Nat} {args : List O} {kwargs : List (O × O)} {s : S} {a b : R O S} (x : Hooked W envar args kwargs s a) (y : Hooked W envar args kwargs s b) : a = b := by
  cases h : lastDot envar with
  | none => exact calls_one W (x.1 (lastDot_none.1 h)) (y.1 (lastDot_none.1 h))
  | some p =>
    obtain ⟨u, v⟩ := p
    have h := lastDot_some h
    have x := x.2 u v h.1 h.2; have y := y.2 u v h.1 h.2
    by_cases e : u = []
    · exact ignored_one W (x.1 e) (y.1 e)
    · exact then_one (x.2 e) (y.2 e) fun _ _ _ p q => calls_one W p q
theorem last_one {b' outf o : O} {s : S} {a b : Option (R O S)} (x : Last W b' outf o s a) (y : Last W b' outf o s b) : a = b :=
  then_one x y fun _ _ _ p q => then_one p q fun _ _ _ p q => p.trans q.symm
include q
theorem breakpoint_det (args : List O) (kwargs : List (O × O)) (s : S) : F.breakpoint W args kwargs s = breakpoint_ W args kwargs s := by
  have x := q.breakpoint W args kwargs s; have y := law.breakpoint W args kwargs s
  cases i : W.ignoreEnv s with
  | true => exact hooked_one W (x.1 (.inl i)) (y.1 (.inl i))
  | false =>
  have x2 := x.2 i; have y2 := y.2 i
  cases h : W.environ (ascii "PYTHONBREAKPOINT") s with
  | none => exact hooked_one W (x.1 (.inr (.inl h))) (y.1 (.inr (.inl h)))
  | some e =>
    by_cases e0 : e = []
    · subst e0; exact hooked_one W (x.1 (.inr (.inr h))) (y.1 (.inr (.inr h)))
    by_cases e1 : e = [48]
    · subst e1; exact (x2.1 h).trans (y2.1 h).symm
    · exact hooked_one W (x2.2 e h e0 e1) (y2.2 e h e0 e1)
theorem unencodable_det (outf o : O) (s : S) : F.unencodable W outf o s = unencodable_ W outf o s := by
  have x := q.unencodable W outf o s; have y := law.unencodable W outf o s
  refine then_one x y fun _ _ _ x y => then_one x y fun enc _ _ x y => then_one x y fun _ _ _ x y => then_one x y fun encoded _ _ x y => then_one x y fun b s _ x y => ?_
  cases b with
  | some b => exact then_one (x.1 b rfl) (y.1 b rfl) fun _ _ _ p q => p.trans q.symm
  | none =>
    have x := x.2 rfl; have y := y.2 rfl
    rcases c : W.decode encoded enc (cs "strict") s with ⟨e | t, u⟩
    · exact (x.1 _ _ c).trans (y.1 _ _ c).symm
    · exact (x.2 _ _ c).trans (y.2 _ _ c).symm
theorem displayhook_det [DecidableEq O] (o : O) (s : S) : F.displayhook W o s = displayhook_ W o s := by
  have x := q.displayhook W o s; have y := law.displayhook W o s
  refine then_one x y fun m s _ x y => ?_
  cases m with
  | none => exact (x.1 rfl).trans (y.1 rfl).symm
  | some b =>
    have x := x.2 b rfl; have y := y.2 b rfl
    by_cases h : o = W.nothing
    · exact (x.1 h).trans (y.1 h).symm
    refine then_one (x.2 h) (y.2 h) fun _ _ _ x y => then_one x y fun outf s _ x y => ?_
    by_cases h : outf = W.nothing
    · exact (x.1 h).trans (y.1 h).symm
    have x := x.2 h; have y := y.2 h
    rcases c : W.write o outf false s with ⟨e | u, t⟩
    · have x := x.2 _ _ c; have y := y.2 _ _ c
      cases i : W.isEncodeError e with
      | false => exact (x.1 i).trans (y.1 i).symm
      | true =>
        have x := x.2 i; have y := y.2 i
        rw [unencodable_det q W outf o t] at x
        rw [show fns.unencodable W outf o t = unencodable_ W outf o t from rfl] at y
        rcases c : unencodable_ W outf o t with _ | ⟨e | u, t⟩
        · exact (x.1 c).trans (y.1 c).symm
        · exact (x.2.1 _ _ c).trans (y.2.1 _ _ c).symm
        · exact last_one W (x.2.2 _ c) (y.2.2 _ c)
    · exact last_one W (x.1 _ c) (y.1 _ c)
theorem exception_det (stack : List (Option O)) (s : S) : F.exception W stack s = exception_ W stack s := by
  have x := q.exception W stack s _ (topmost_ok stack); have y := law.exception W stack s _ (topmost_ok stack)
  cases h : topmost_ stack with
  | none => exact (x.2 h).trans (y.2 h).symm
  | some v => exact (x.1 v h).trans (y.1 v h).symm
theorem excInfo_det (stack : List (Option O)) (s : S) : F.excInfo W stack s = excInfo_ W stack s := q.excInfo W stack s _ (topmost_ok stack)
theorem exit_det (status : Option O) (s : S) : F.exit W status s = exit_ W status s := by
  cases status with
  | none => exact (q.exit W s).2
  | some v => exact (q.exit W s).1 v
end
end PyLean.CoreLibs.Syh
