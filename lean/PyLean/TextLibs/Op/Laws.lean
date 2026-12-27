import PyLean.TextLibs.Op.Run

/-! The laws of `parse_args`, of its mirrored body run in the outside of Op/Obj.lean with the bodies of all methods that it calls -/

namespace PyLean.TextLibs.Op

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.Cli (raise tryX cs bind_run pure_run raise_run)

section
variable {S : Type}
/-- The text of an exception of the parsing: what `BadOptionError.__str__`, `AmbiguousOptionError.__str__` and `OptParseError.__str__` give -/
def errText : Ob → Option T
  | .exc "BadOptionError" [.str t] => some (cs "no such option: " ++ t)
  | .exc "AmbiguousOptionError" [.str t, .strs l] => some (cs "ambiguous option: " ++ t ++ cs " (" ++ List.intercalate (cs ", ") l ++ cs "?)")
  | .exc "OptionValueError" [.str t] => some t
  | _ => none
/-- With `_process_args`, `_get_args` and `check_values` too. The copy of the arguments is the list `rargs`, the new empty list is `largs`. -/
def lev4 (E : Env S) : World (CS S) Ob := { lev3 E with call := fun n a => match n, a with
  | "_._process_args(_, _, _)", [p, l, r, v] => do processArgs (lev3 E) (size (← get_).rargs + 1) (p, l, r, v); return .none
  | "_[:]", [.strs l] => do let s ← get_; put_ { s with rargs := l }; return .rargs
  | "_._get_args(_)", [p, .strs l] => getArgs { lev3 E with call := fun n a => match n, a with
      | "_[:]", [.strs l] => do let s ← get_; put_ { s with rargs := l }; return .rargs
      | n, a => (lev3 E).call n a } (p, .strs l)
  | "[]", [] => do let s ← get_; put_ { s with largs := [] }; return .largs
  | "_ + _", [.largs, .rargs] => do let s ← get_; return .strs (s.largs ++ s.rargs)
  | "str(_)", [e] => match errText e with | some t => return .str t | none => odd_
  | "_.check_values(_, _)", [p, v, l] => checkValues (lev3 E) (p, v, l)
  | n, a => (lev3 E).call n a }
/-- `parser.parse_args(args, values)`: the values and the arguments that are left, or the exception -/
def parseArgsRun (E : Env S) (args : List T) (v : S) (its : Nat → List T) (top : Nat) (ra la : List T) : Except Ob (Ob × S) :=
  match parseArgs (lev4 E) (.self, some (.strs args), some .vals) { rargs := ra, largs := la, vals := v, its := its, top := top } with
  | (.ok x, s) => .ok (x, s.vals)
  | (.error e, _) => .error e
theorem parse_run (E : Env S) (args : List T) (v : S) (its : Nat → List T) (top : Nat) (ra la : List T) :
    match parseT E (size args + 1) args [] v with
    | .ok (rest, left, v') => parseArgsRun E args v its top ra la = .ok (.tup [.vals, .strs (left ++ rest)], v')
    | .error _ => ∃ e, parseArgsRun E args v its top ra la = .error e := by
  let s0 : CS S := { rargs := ra, largs := la, vals := v, its := its, top := top }
  let s1 : CS S := { s0 with rargs := args }
  let s2 : CS S := { s1 with largs := [] }
  have hd := args_ends (E := E) (size args + 1) s2
  have hc : ∀ a s', processArgs (lev3 E) (size args + 1) (.self, .largs, .rargs, .vals) s2 = (a, s') → do_ (lev4 E) "_._process_args(_, _, _)" [.self, .largs, .rargs, .vals] s2 = (a, s') := by
    intro a s' h
    show ((processArgs (lev3 E) (size args + 1) (.self, .largs, .rargs, .vals) >>= fun _ => pure Ob.none) >>= fun _ => pure ()) s2 = _
    rw [bind_run, bind_run, h]; cases a <;> rfl
  have hrun : parseArgs (lev4 E) (.self, some (.strs args), some .vals) s0 = (do
      tryX (do_ (lev4 E) "_._process_args(_, _, _)" [.self, .largs, .rargs, .vals]) (onAny (lev4 E) ["BadOptionError", "OptionValueError"] fun e => do do_ (lev4 E) "_.error(_)" [.self, ← (lev4 E).call "str(_)" [e]])
      (lev4 E).call "_.check_values(_, _)" [.self, .vals, ← (lev4 E).call "_ + _" [.largs, .rargs]]) s2 := rfl
  show match parseT E (size args + 1) args [] v with
    | .ok (rest, left, v') => (match parseArgs (lev4 E) (.self, some (.strs args), some .vals) s0 with | (.ok x, s) => Except.ok (x, s.vals) | (.error e, _) => .error e) = .ok (.tup [.vals, .strs (left ++ rest)], v')
    | .error _ => ∃ e, (match parseArgs (lev4 E) (.self, some (.strs args), some .vals) s0 with | (.ok x, s) => Except.ok (x, s.vals) | (.error e, _) => .error e) = .error e
  rw [hrun]
  have e1 : parseT E (size args + 1) s2.rargs s2.largs s2.vals = parseT E (size args + 1) args [] v := rfl
  rw [e1] at hd
  cases hp : parseT E (size args + 1) args [] v with
  | ok p =>
    obtain ⟨rest, left, v'⟩ := p; rw [hp] at hd; obtain ⟨_, s', h, h1, h2, h3⟩ := hd
    dsimp only; rw [bindOk (a := ()) (s' := s') (by unfold tryX; rw [hc _ _ h])]
    show Except.ok (Ob.tup [.vals, .strs (s'.largs ++ s'.rargs)], s'.vals) = _; rw [h1, h2, h3]
  | error e =>
    rw [hp] at hd; obtain ⟨s', h⟩ := hd
    have ht : ∃ e' s'', tryX (do_ (lev4 E) "_._process_args(_, _, _)" [.self, .largs, .rargs, .vals]) (onAny (lev4 E) ["BadOptionError", "OptionValueError"] fun e => do do_ (lev4 E) "_.error(_)" [.self, ← (lev4 E).call "str(_)" [e]]) s2 = (.error e', s'') := by
      unfold tryX; rw [hc _ _ h]; dsimp only; unfold onAny; split
      · rename_i k hk; split at hk
        · cases hk
          cases ht : errText e with
          | some t => exact ⟨.exc "SystemExit" [.str t], s', by dsimp only; rw [bindOk (a := .str t) (s' := s') (by show (match errText e with | some t => pure (.str t) | none => odd_ : CM S Ob) s' = _; rw [ht]; rfl)]; rfl⟩
          | none => exact ⟨.exc "odd" [], s', bindErr (by show (match errText e with | some t => pure (.str t) | none => odd_ : CM S Ob) s' = _; rw [ht]; rfl)⟩
        · cases hk
      · exact ⟨e, s', rfl⟩
    obtain ⟨e', s'', ht⟩ := ht; exact ⟨e', by rw [bindErr ht]⟩
/-- An error of the line itself, an option that is not there, is ambiguous or has a bad value, ends the program with its text. -/
theorem parse_error (E : Env S) (args : List T) (v : S) (its : Nat → List T) (top : Nat) (ra la : List T) {e : Ob} {t : T} (h : parseT E (size args + 1) args [] v = .error e) (ht : errText e = some t) :
    parseArgsRun E args v its top ra la = .error (.exc "SystemExit" [.str t]) := by
  let s0 : CS S := { rargs := ra, largs := la, vals := v, its := its, top := top }
  let s2 : CS S := { s0 with rargs := args, largs := [] }
  have hd := args_ends (E := E) (size args + 1) s2
  rw [show parseT E (size args + 1) s2.rargs s2.largs s2.vals = _ from h] at hd; obtain ⟨s', hd⟩ := hd
  have hc : do_ (lev4 E) "_._process_args(_, _, _)" [.self, .largs, .rargs, .vals] s2 = (.error e, s') := by
    show ((processArgs (lev3 E) (size args + 1) (.self, .largs, .rargs, .vals) >>= fun _ => pure Ob.none) >>= fun _ => pure ()) s2 = _
    rw [bind_run, bind_run, hd]
  have hcl : (["BadOptionError", "OptionValueError"].any ((lev4 E).isExc · e)) = true := by
    unfold errText at ht; split at ht
    · rfl
    · rfl
    · rfl
    · cases ht
  have hrun : parseArgs (lev4 E) (.self, some (.strs args), some .vals) s0 = (do
      tryX (do_ (lev4 E) "_._process_args(_, _, _)" [.self, .largs, .rargs, .vals]) (onAny (lev4 E) ["BadOptionError", "OptionValueError"] fun e => do do_ (lev4 E) "_.error(_)" [.self, ← (lev4 E).call "str(_)" [e]])
      (lev4 E).call "_.check_values(_, _)" [.self, .vals, ← (lev4 E).call "_ + _" [.largs, .rargs]]) s2 := rfl
  have : parseArgs (lev4 E) (.self, some (.strs args), some .vals) s0 = (.error (.exc "SystemExit" [.str t]), s') := by
    rw [hrun]; refine bindErr ?_
    unfold tryX; rw [hc]; dsimp only; unfold onAny; rw [if_pos hcl]; dsimp only
    rw [bindOk (a := .str t) (s' := s') (by show (match errText e with | some t => pure (.str t) | none => odd_ : CM S Ob) s' = _; rw [ht]; rfl)]; rfl
  unfold parseArgsRun; rw [this]

/-- The text of `error`, called where an option has too few arguments or a value that it does not take -/
theorem parse_exit (E : Env S) (args : List T) (v : S) (its : Nat → List T) (top : Nat) (ra la : List T) {x : Ob} (h : parseT E (size args + 1) args [] v = .error (.exc "SystemExit" [x])) :
    parseArgsRun E args v its top ra la = .error (.exc "SystemExit" [x]) := by
  let s0 : CS S := { rargs := ra, largs := la, vals := v, its := its, top := top }
  let s2 : CS S := { s0 with rargs := args, largs := [] }
  have hd := args_ends (E := E) (size args + 1) s2
  rw [show parseT E (size args + 1) s2.rargs s2.largs s2.vals = _ from h] at hd; obtain ⟨s', hd⟩ := hd
  have hc : do_ (lev4 E) "_._process_args(_, _, _)" [.self, .largs, .rargs, .vals] s2 = (.error (.exc "SystemExit" [x]), s') := by
    show ((processArgs (lev3 E) (size args + 1) (.self, .largs, .rargs, .vals) >>= fun _ => pure Ob.none) >>= fun _ => pure ()) s2 = _
    rw [bind_run, bind_run, hd]
  have hrun : parseArgs (lev4 E) (.self, some (.strs args), some .vals) s0 = (do
      tryX (do_ (lev4 E) "_._process_args(_, _, _)" [.self, .largs, .rargs, .vals]) (onAny (lev4 E) ["BadOptionError", "OptionValueError"] fun e => do do_ (lev4 E) "_.error(_)" [.self, ← (lev4 E).call "str(_)" [e]])
      (lev4 E).call "_.check_values(_, _)" [.self, .vals, ← (lev4 E).call "_ + _" [.largs, .rargs]]) s2 := rfl
  have : parseArgs (lev4 E) (.self, some (.strs args), some .vals) s0 = (.error (.exc "SystemExit" [x]), s') := by
    rw [hrun]; refine bindErr ?_
    unfold tryX; rw [hc]; dsimp only; unfold onAny; rw [if_neg (show ¬(["BadOptionError", "OptionValueError"].any ((lev4 E).isExc · (Ob.exc "SystemExit" [x]))) = true from fun h => by cases h)]
  unfold parseArgsRun; rw [this]

/-! ### The laws -/

/-- `parse_args` gives the values `v'` and the arguments `out` if and only if the grammar reads the line as some options, and these, processed one after the other, make `v'` of the values, and `out` is what is left over between them followed by
the rest. For every other line it raises. -/
theorem parse_args_grammar (E : Env S) (hE : E.keys.Nodup) (args out : List T) (v v' : S) (its : Nat → List T) (top : Nat) (ra la : List T) :
    parseArgsRun E args v its top ra la = .ok (.tup [.vals, .strs out], v') ↔ ∃ ev left rest, Cmd E args ev left rest ∧ play E ev v = .ok v' ∧ out = left ++ rest := by
  have h := parse_run E args v its top ra la
  constructor
  · intro k; cases hp : parseT E (size args + 1) args [] v with
    | error e => rw [hp] at h; obtain ⟨e, h⟩ := h; rw [h] at k; cases k
    | ok p =>
      obtain ⟨rest, left, w⟩ := p; rw [hp] at h; dsimp only at h; rw [h] at k; cases k
      obtain ⟨ev, l, e, hc, hpl⟩ := (parseT_iff hE _ (Nat.lt_succ_self _)).1 hp
      exact ⟨ev, l, rest, hc, hpl, by rw [e]; rfl⟩
  · rintro ⟨ev, left, rest, hc, hpl, e⟩
    have hp := (parseT_iff hE _ (Nat.lt_succ_self _)).2 ⟨ev, left, (List.nil_append left).symm, hc, hpl⟩
    rw [hp] at h; rw [e]; exact h
/-- Options that are written out, `--` and any arguments: the values are what the options make of them, one after the other, and the arguments come back as they are. -/
theorem parse_args_written (E : Env S) (hE : E.keys.Nodup) (evs : List Ev) (h : ∀ e ∈ evs, Fits E e) (pos : List T) (v v' : S) (hp : play E evs v = .ok v') (its : Nat → List T) (top : Nat) (ra la : List T) :
    parseArgsRun E (evs.flatMap write ++ dd :: pos) v its top ra la = .ok (.tup [.vals, .strs pos], v') :=
  (parse_args_grammar E hE _ _ _ _ its top ra la).2 ⟨evs, [], pos, write_cmd h pos, hp, rfl⟩
/-- An abbreviation is accepted if and only if it is an option string or exactly one option string begins with it, and it gives that one. -/
theorem match_abbrev_law (E : Env S) (hE : E.keys.Nodup) (t w : T) (s : CS S) :
    (∃ s', matchAbbrev (prim E) (E.long.length + 1) (.str t, .long) s = (.ok (.str w), s')) ↔ Names E t w := by
  obtain ⟨s', h, _⟩ := match_run (E := E) t s; rw [← names_iff hE, h]; constructor
  · rintro ⟨s2, k⟩; cases hm : matchT E t with
    | error e => rw [hm] at k; cases k
    | ok x => rw [hm] at k; cases k; rfl
  · intro k; exact ⟨s', by rw [k]; rfl⟩
/-- The option strings are as `Option` checks them, and no long one has a `=`. -/
structure Good (E : Env S) : Prop where
  short : ∀ k ∈ E.short.map (·.1), ∃ c, c ≠ 45 ∧ k = [45, c]
  long : ∀ k ∈ E.keys, dd <+: k ∧ k ≠ dd ∧ 61 ∉ k
  keys : E.keys.Nodup
theorem fits_of {E : Env S} (hG : Good E) {args : List T} {ev : List Ev} {l rest : List T} (h : Cmd E args ev l rest) : ∀ e ∈ ev, Fits E e := by
  have tk : ∀ {n r v r'} {i : Nat}, Takes n r v r' → E.nargs i = some n → match v, E.nargs i with | .none, none => True | .one _, some n => n = 1 | .many l, some n => n ≠ 1 ∧ l.length = n | _, _ => False := by
    intro n r v r' i h hn; rw [hn]; cases h with
    | one => rfl
    | many n l r h1 h2 => exact ⟨h1, h2⟩
  have lg : ∀ {x w : T} {i : Nat}, Names E x w → look E.long w = some i → (∃ c, c ≠ 45 ∧ w = [45, c] ∧ look E.short w = some i) ∨ dd <+: w ∧ w ≠ dd ∧ 61 ∉ w ∧ look E.long w = some i :=
    fun hw hi => .inr ⟨(hG.long _ hw.1).1, (hG.long _ hw.1).2.1, (hG.long _ hw.1).2.2, hi⟩
  have sg : ∀ {c i : Nat}, look E.short [45, c] = some i → (∃ d, d ≠ 45 ∧ [45, c] = [45, d] ∧ look E.short [45, c] = some i) ∨ dd <+: [45, c] ∧ [45, c] ≠ dd ∧ 61 ∉ [45, c] ∧ look E.long [45, c] = some i := by
    intro c i hi; obtain ⟨d, h1, h2⟩ := hG.short _ (look_key hi); exact .inl ⟨d, h1, h2, hi⟩
  have sh : ∀ {y r ev r'}, Short E y r ev r' → ∀ e ∈ ev, Fits E e := by
    intro y r ev r' h; induction h with
    | nil => intro e he; cases he
    | flag c l r r' ev i hi hn _ ih => exact List.forall_mem_cons.2 ⟨⟨sg hi, by dsimp only; rw [hn]; trivial⟩, ih⟩
    | last c r r' i n v hi hn ht => intro e he; cases List.mem_singleton.1 he; exact ⟨sg hi, tk ht hn⟩
    | joined c l r r' i n v _ hi hn ht => intro e he; cases List.mem_singleton.1 he; exact ⟨sg hi, tk ht hn⟩
  induction h with
  | done => intro e he; cases he
  | stop => intro e he; cases he
  | halt => intro e he; cases he
  | word _ _ _ _ _ _ _ _ ih => exact ih
  | flag x w i r ev l rest _ _ _ hw hi hn _ ih => exact List.forall_mem_cons.2 ⟨⟨lg hw hi, by dsimp only; rw [hn]; trivial⟩, ih⟩
  | apart x w i n v r r' ev l rest _ _ _ hw hi hn ht _ ih => exact List.forall_mem_cons.2 ⟨⟨lg hw hi, tk ht hn⟩, ih⟩
  | joined z x t w i n v r r' ev l rest _ _ _ hw hi hn ht _ ih => exact List.forall_mem_cons.2 ⟨⟨lg hw hi, tk ht hn⟩, ih⟩
  | short y r r' ev ev' l rest _ _ hs _ ih => intro e he; exact (List.mem_append.1 he).elim (sh hs e) (ih e)
/-- Every line that is accepted has a plain form: the full option strings with their values, `--`, and the arguments. It gives the same values and the same arguments, whether or not arguments may stand between the options. (The class
documentation says this of `-ablah foo bar -bboo baz` and `-ablah -bboo -- foo bar baz`.) -/
theorem parse_args_plain (E : Env S) (hG : Good E) (args out : List T) (v v' : S) (its : Nat → List T) (top : Nat) (ra la : List T) (h : parseArgsRun E args v its top ra la = .ok (.tup [.vals, .strs out], v')) :
    ∃ evs, (∀ e ∈ evs, Fits E e) ∧ play E evs v = .ok v' ∧ ∀ b, parseArgsRun { E with inter := b } (evs.flatMap write ++ dd :: out) v its top ra la = .ok (.tup [.vals, .strs out], v') := by
  obtain ⟨ev, l, rest, hc, hp, e⟩ := (parse_args_grammar E hG.keys _ _ _ _ its top ra la).1 h
  have hf := fits_of hG hc
  refine ⟨ev, hf, hp, fun b => ?_⟩
  have hpl : ∀ (ev : List Ev) (v : S), play { E with inter := b } ev v = play E ev v := by
    intro ev; induction ev with
    | nil => intro v; rfl
    | cons x ev ih => intro v; obtain ⟨i, w, a⟩ := x; simp only [play]; cases E.act i w a v with | ok s => exact ih s | error e => rfl
  have hf2 : ∀ e ∈ ev, Fits { E with inter := b } e := fun e he => by have := hf e he; unfold Fits at this ⊢; exact this
  have hk : ({ E with inter := b } : Env S).keys.Nodup := by have := hG.keys; unfold Env.keys at this ⊢; exact this
  exact parse_args_written { E with inter := b } hk ev hf2 out v v' ((hpl ev v).trans hp) its top ra la
end
end PyLean.TextLibs.Op
