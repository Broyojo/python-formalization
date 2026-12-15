import PyLean.TextLibs.ReModuleCompile

/-! The public functions of `Lib/re/__init__.py`, CPython 3.15.2, each against its whole body: the
binding of its arguments (`BindLaw`, `Python/ceval.c:1738-1984`), then `_compile` (`CompileLaw`), then the
`Pattern` method with the exact arguments. The method itself (the SRE engine) is the callback `call`. -/

namespace PyLean.TextLibs.Re.Mod

open PyLean PyLean.TextLibs.Re

/-- What `_compile(pattern, flags).name(*rest)` gives: `_compile`'s exception with its state, or the
method's outcome with the state `_compile` left. -/
def composeSpec {α R : Type} (E : Env) (call : PObj → String → List (Arg α) → Py R)
    (st : St) (pattern : MArg) (flags : FArg) (name : String) (rest : List (Arg α)) : Py R × St :=
  match compileM E st pattern flags with
  | (.error e, st') => (.error e, st')
  | (.ok o, st') => (call o name rest, st')

/-- A function `name(pattern, string, flags=0)` whose body is `return _compile(pattern, flags).name(string)`:
a binding error leaves the state as it is; otherwise `pattern` and `string` are bound (positionally or
by keyword), `flags` is what was passed or the `int` `0`, and the method named `name` (not another one)
gets exactly `string`. -/
def OneShotSpec {α R : Type} (name : String) (E : Env)
    (call : PObj → String → List (Arg α) → Py R) (V : View α) (st : St) (args : List α)
    (kws : List (String × α)) (res : Py R × St) : Prop :=
  (∀ e, bindArgs (sig3 name) args kws = .error e → res = (.error e, st)) ∧
  (bindArgs (sig3 name) args kws = .ok () →
    ∃ p s, pick args kws 0 "pattern" = some p ∧ pick args kws 1 "string" = some s ∧
      res = composeSpec E call st (V.pat p)
        (match pick args kws 2 "flags" with
         | some a => V.flags a
         | none => .int 0) name [.val s])

theorem oneShot_spec {α R : Type} [Inhabited α] (name : String) (E : Env)
    (call : PObj → String → List (Arg α) → Py R) (V : View α) (st : St) (args : List α)
    (kws : List (String × α)) :
    OneShotSpec name E call V st args kws (oneShot name E call V st args kws) := by
  refine ⟨fun e he => ?_, fun he => ?_⟩
  · simp [oneShot, he]
  · obtain ⟨p, hp⟩ := pick_bound (sig3 name) args kws he 0 (by simp [sig3])
    obtain ⟨s, hs⟩ := pick_bound (sig3 name) args kws he 1 (by simp [sig3])
    simp only [sig3, List.getD_cons_zero, List.getD_cons_succ] at hp hs
    refine ⟨p, s, hp, hs, ?_⟩
    simp only [oneShot, he, hp, hs, Option.getD_some, thenCall, composeSpec]
    cases pick args kws 2 "flags" <;> rfl

/-- The signature every one-shot function binds against. -/
theorem sig3_eq (q : String) : sig3 q = ⟨q, ["pattern", "string", "flags"], 1, false, []⟩ := rfl

/-- `prefixmatch(pattern, string, flags=0)`, `Lib/re/__init__.py:163-166` (also bound as `match`, `:169`). -/
def PrefixmatchLaw : Prop :=
  BindLaw ∧ sig3 "prefixmatch" = ⟨"prefixmatch", ["pattern", "string", "flags"], 1, false, []⟩ ∧
  ∀ (α R : Type) [Inhabited α] (E : Env) (call : PObj → String → List (Arg α) → Py R)
    (V : View α) (st : St) (args : List α) (kws : List (String × α)),
    OneShotSpec "prefixmatch" E call V st args kws (prefixmatch E call V st args kws)

theorem prefixmatchLaw_proven : PrefixmatchLaw :=
  ⟨bindLaw_proven, rfl, fun _ _ _ E call V st args kws => oneShot_spec _ E call V st args kws⟩

/-- `fullmatch(pattern, string, flags=0)`, `Lib/re/__init__.py:171-174`. -/
def FullmatchLaw : Prop :=
  BindLaw ∧ sig3 "fullmatch" = ⟨"fullmatch", ["pattern", "string", "flags"], 1, false, []⟩ ∧
  ∀ (α R : Type) [Inhabited α] (E : Env) (call : PObj → String → List (Arg α) → Py R)
    (V : View α) (st : St) (args : List α) (kws : List (String × α)),
    OneShotSpec "fullmatch" E call V st args kws (fullmatch E call V st args kws)

theorem fullmatchLaw_proven : FullmatchLaw :=
  ⟨bindLaw_proven, rfl, fun _ _ _ E call V st args kws => oneShot_spec _ E call V st args kws⟩

/-- `search(pattern, string, flags=0)`, `Lib/re/__init__.py:176-179`. -/
def SearchLaw : Prop :=
  BindLaw ∧ sig3 "search" = ⟨"search", ["pattern", "string", "flags"], 1, false, []⟩ ∧
  ∀ (α R : Type) [Inhabited α] (E : Env) (call : PObj → String → List (Arg α) → Py R)
    (V : View α) (st : St) (args : List α) (kws : List (String × α)),
    OneShotSpec "search" E call V st args kws (search E call V st args kws)

theorem searchLaw_proven : SearchLaw :=
  ⟨bindLaw_proven, rfl, fun _ _ _ E call V st args kws => oneShot_spec _ E call V st args kws⟩

/-- `findall(pattern, string, flags=0)`, `Lib/re/__init__.py:272-280`. -/
def FindallLaw : Prop :=
  BindLaw ∧ sig3 "findall" = ⟨"findall", ["pattern", "string", "flags"], 1, false, []⟩ ∧
  ∀ (α R : Type) [Inhabited α] (E : Env) (call : PObj → String → List (Arg α) → Py R)
    (V : View α) (st : St) (args : List α) (kws : List (String × α)),
    OneShotSpec "findall" E call V st args kws (findall E call V st args kws)

theorem findallLaw_proven : FindallLaw :=
  ⟨bindLaw_proven, rfl, fun _ _ _ E call V st args kws => oneShot_spec _ E call V st args kws⟩

/-- `finditer(pattern, string, flags=0)`, `Lib/re/__init__.py:282-287`. -/
def FinditerLaw : Prop :=
  BindLaw ∧ sig3 "finditer" = ⟨"finditer", ["pattern", "string", "flags"], 1, false, []⟩ ∧
  ∀ (α R : Type) [Inhabited α] (E : Env) (call : PObj → String → List (Arg α) → Py R)
    (V : View α) (st : St) (args : List α) (kws : List (String × α)),
    OneShotSpec "finditer" E call V st args kws (finditer E call V st args kws)

theorem finditerLaw_proven : FinditerLaw :=
  ⟨bindLaw_proven, rfl, fun _ _ _ E call V st args kws => oneShot_spec _ E call V st args kws⟩

/-- `compile(pattern, flags=0)`, `Lib/re/__init__.py:289-291`: bound as `(pattern, flags=0)`, then
exactly `_compile(pattern, flags)` (`CompileLaw`), with `flags` the `int` `0` when not passed. -/
def CompileFnLaw : Prop :=
  BindLaw ∧ CompileLaw ∧
  ∀ (α : Type) [Inhabited α] (E : Env) (V : View α) (st : St) (args : List α)
    (kws : List (String × α)),
    let sg : Sig := ⟨"compile", ["pattern", "flags"], 1, false, []⟩
    (∀ e, bindArgs sg args kws = .error e → compileF E V st args kws = (.error e, st)) ∧
    (bindArgs sg args kws = .ok () → ∃ p, pick args kws 0 "pattern" = some p ∧
      compileF E V st args kws = compileM E st (V.pat p)
        (match pick args kws 1 "flags" with
         | some a => V.flags a
         | none => .int 0))

theorem compileFnLaw_proven : CompileFnLaw := by
  refine ⟨bindLaw_proven, compileLaw_proven, fun α _ E V st args kws => ?_⟩
  intro sg
  refine ⟨fun e he => ?_, fun he => ?_⟩
  · have he' : bindArgs ⟨"compile", ["pattern", "flags"], 1, false, []⟩ args kws = .error e := he
    simp [compileF, he']
  · obtain ⟨p, hp⟩ := pick_bound sg args kws he 0 (by simp [sg])
    simp only [sg, List.getD_cons_zero] at hp
    refine ⟨p, hp, ?_⟩
    have he' : bindArgs ⟨"compile", ["pattern", "flags"], 1, false, []⟩ args kws = .ok () := he
    simp only [compileF, he', hp, Option.getD_some]
    cases pick args kws 1 "flags" <;> rfl

/-! ### `sub`, `subn`, `split` -/

/-- The `*args` handling of `sub`, `subn` and `split`, `Lib/re/__init__.py:192-208`, in its order. A
keyword value counts as passed unless it is `_zero_sentinel` itself. With no extra positional
arguments nothing is checked, nothing warns and the state is untouched. With some: a passed keyword
`first` is a `TypeError`; the first extra is `first`; a second is `flags` (a passed keyword `flags` is
a `TypeError`); a third is the "takes from" `TypeError` (each with the state untouched); then exactly
one call `warnings.warn("'<first>' is passed as positional argument", DeprecationWarning, stacklevel=2)`
runs, from the state as it was: its exception propagates with the state it left, and otherwise the
values go on with the state it left. -/
def ShuffleLaw : Prop :=
  ∀ (α : Type) (V : View α) (warn : WCall → St → Py Unit × St) (fn first : String) (least : Nat)
    (kwFirst kwFlags : Option α) (st : St),
    let set (o : Option α) : Prop := ∃ a, o = some a ∧ V.isZs a = false
    let argOf (a : α) : Arg α := if V.isZs a then .zs else .val a
    let w : WCall := ⟨s!"'{first}' is passed as positional argument", "DeprecationWarning", 2⟩
    let warned (r : Arg α × Option α) : Py (Arg α × Option α) × St :=
      match warn w st with
      | (.error e, st') => (.error e, st')
      | (.ok (), st') => (.ok r, st')
    shuffle V warn fn first least [] kwFirst kwFlags st =
      (.ok ((match kwFirst with
            | some a => argOf a
            | none => .zs), kwFlags), st) ∧
    (∀ a rest, set kwFirst → shuffle V warn fn first least (a :: rest) kwFirst kwFlags st =
      (.error (.typeError s!"{fn}() got multiple values for argument '{first}'"), st)) ∧
    (¬set kwFirst →
      (∀ a, shuffle V warn fn first least [a] kwFirst kwFlags st = warned (argOf a, kwFlags)) ∧
      (∀ a b rest, set kwFlags → shuffle V warn fn first least (a :: b :: rest) kwFirst kwFlags st =
        (.error (.typeError s!"{fn}() got multiple values for argument 'flags'"), st)) ∧
      (¬set kwFlags →
        (∀ a b, shuffle V warn fn first least [a, b] kwFirst kwFlags st = warned (argOf a, some b)) ∧
        (∀ a b c rest, shuffle V warn fn first least (a :: b :: c :: rest) kwFirst kwFlags st =
          (.error (.typeError s!"{fn}() takes from {least} to {least + 2} positional arguments but {least + 3 + rest.length} were given"), st))))

theorem shuffleLaw_proven : ShuffleLaw := by
  intro α V warn fn first least kwFirst kwFlags st set argOf w warned
  have k1 : isSetB V kwFirst = true ↔ set kwFirst := by cases kwFirst <;> simp [isSetB, set]
  have k2 : isSetB V kwFlags = true ↔ set kwFlags := by cases kwFlags <;> simp [isSetB, set]
  have n1 : ¬set kwFirst → isSetB V kwFirst = false := fun h => by
    cases hb : isSetB V kwFirst
    · rfl
    · exact absurd (k1.mp hb) h
  have n2 : ¬set kwFlags → isSetB V kwFlags = false := fun h => by
    cases hb : isSetB V kwFlags
    · rfl
    · exact absurd (k2.mp hb) h
  refine ⟨?_, fun a rest h => ?_, fun h => ⟨fun a => ?_, fun a b rest h2 => ?_,
    fun h2 => ⟨fun a b => ?_, fun a b c rest => ?_⟩⟩⟩
  · cases kwFirst <;> rfl
  · simp [shuffle, k1.mpr h]
  · simp only [shuffle, n1 h, Bool.false_eq_true, ite_false, warned, argOf, w]
    rcases warn _ st with ⟨r, st'⟩
    cases r <;> rfl
  · simp [shuffle, n1 h, k2.mpr h2]
  · simp only [shuffle, n1 h, n2 h2, Bool.false_eq_true, ite_false, List.isEmpty_nil, Bool.not_true,
      warned, argOf, w]
    rcases warn _ st with ⟨r, st'⟩
    cases r <;> rfl
  · simp only [shuffle, n1 h, n2 h2, Bool.false_eq_true, ite_false, List.isEmpty_cons, Bool.not_false,
      ite_true, List.length_cons]
    rw [show least + 2 + (rest.length + 1) = least + 3 + rest.length by omega]

/-- The flags `_compile` gets in `sub`, `subn` and `split`: `_zero_sentinel` (passed or the default) is
the `int` `0`. -/
theorem flagsZ_eq {α : Type} (V : View α) (o : Option α) :
    flagsZ V o = match o with
      | some a => if V.isZs a then .int 0 else V.flags a
      | none => .int 0 := by
  cases o <;> rfl

/-- What `_compile(pattern, flags).name(*rest)` gives when the method may change the module state:
`_compile`'s exception with its state, or the method's outcome and state, the method starting from the
state `_compile` left. -/
def composeSpecS {α R : Type} (E : Env) (call : PObj → String → List (Arg α) → St → Py R × St)
    (st : St) (pattern : MArg) (flags : FArg) (name : String) (rest : List (Arg α)) : Py R × St :=
  match compileM E st pattern flags with
  | (.error e, st') => (.error e, st')
  | (.ok o, st') => call o name rest st'

/-- `sub`/`subn` with `name`: a binding error leaves the state as it is; otherwise `pattern`, `repl`
and `string` are bound, `*args` is sorted out (`ShuffleLaw`: its `TypeError`s leave the state, and the
warning's call changes it as `warn` does), then `_compile(pattern, flags)` from the state after the
warning (`CompileLaw`), then the method `name` with exactly `(repl, string, count)` from the state
`_compile` left, its outcome and its state being the result. -/
def SubSpec {α R : Type} (name : String) (E : Env)
    (call : PObj → String → List (Arg α) → St → Py R × St) (V : View α)
    (warn : WCall → St → Py Unit × St) (st : St) (args : List α) (kws : List (String × α))
    (res : Py R × St) : Prop :=
  let sg : Sig := ⟨name, ["pattern", "repl", "string"], 0, true, ["count", "flags"]⟩
  (∀ e, bindArgs sg args kws = .error e → res = (.error e, st)) ∧
  (bindArgs sg args kws = .ok () → ∃ p r s,
    pick args kws 0 "pattern" = some p ∧ pick args kws 1 "repl" = some r ∧ pick args kws 2 "string" = some s ∧
    res = match shuffle V warn name "count" 3 (args.drop 3) (kws.lookup "count") (kws.lookup "flags") st with
      | (.error e, st') => (.error e, st')
      | (.ok (count, flags), st') =>
        composeSpecS E call st' (V.pat p) (flagsZ V flags) name [.val r, .val s, count])

theorem subLike_spec {α R : Type} [Inhabited α] (name : String) (E : Env)
    (call : PObj → String → List (Arg α) → St → Py R × St) (V : View α)
    (warn : WCall → St → Py Unit × St) (st : St) (args : List α) (kws : List (String × α)) :
    SubSpec name E call V warn st args kws (subLike name E call V warn st args kws) := by
  unfold SubSpec
  intro sg
  refine ⟨fun e he => ?_, fun he => ?_⟩
  · have he' : bindArgs ⟨name, ["pattern", "repl", "string"], 0, true, ["count", "flags"]⟩ args kws = .error e := he
    simp [subLike, he']
  · obtain ⟨p, hp⟩ := pick_bound sg args kws he 0 (by simp [sg])
    obtain ⟨r, hr⟩ := pick_bound sg args kws he 1 (by simp [sg])
    obtain ⟨s, hs⟩ := pick_bound sg args kws he 2 (by simp [sg])
    simp only [sg, List.getD_cons_zero, List.getD_cons_succ] at hp hr hs
    refine ⟨p, r, s, hp, hr, hs, ?_⟩
    have he' : bindArgs ⟨name, ["pattern", "repl", "string"], 0, true, ["count", "flags"]⟩ args kws = .ok () := he
    simp only [subLike, he', hp, hr, hs, Option.getD_some, pickKw]
    rcases shuffle V warn name "count" 3 (args.drop 3) (kws.lookup "count") (kws.lookup "flags") st with ⟨x, st'⟩
    cases x with
    | error e => rfl
    | ok x => rfl

/-- `sub(pattern, repl, string, *args, count=_zero_sentinel, flags=_zero_sentinel)`,
`Lib/re/__init__.py:185-210`, for any `warnings.warn` and any `Pattern.sub`, each free to raise and
to change the module state. -/
def SubLaw : Prop :=
  BindLaw ∧ ShuffleLaw ∧ CompileLaw ∧
  ∀ (α R : Type) [Inhabited α] (E : Env) (call : PObj → String → List (Arg α) → St → Py R × St)
    (V : View α) (warn : WCall → St → Py Unit × St) (st : St) (args : List α) (kws : List (String × α)),
    SubSpec "sub" E call V warn st args kws (sub E call V warn st args kws)

theorem subLaw_proven : SubLaw :=
  ⟨bindLaw_proven, shuffleLaw_proven, compileLaw_proven, fun _ _ _ E call V warn st args kws =>
    subLike_spec _ E call V warn st args kws⟩

/-- `subn(pattern, repl, string, *args, count=_zero_sentinel, flags=_zero_sentinel)`,
`Lib/re/__init__.py:213-240`, for any `warnings.warn` and any `Pattern.subn`, each free to raise and
to change the module state. -/
def SubnLaw : Prop :=
  BindLaw ∧ ShuffleLaw ∧ CompileLaw ∧
  ∀ (α R : Type) [Inhabited α] (E : Env) (call : PObj → String → List (Arg α) → St → Py R × St)
    (V : View α) (warn : WCall → St → Py Unit × St) (st : St) (args : List α) (kws : List (String × α)),
    SubSpec "subn" E call V warn st args kws (subn E call V warn st args kws)

theorem subnLaw_proven : SubnLaw :=
  ⟨bindLaw_proven, shuffleLaw_proven, compileLaw_proven, fun _ _ _ E call V warn st args kws =>
    subLike_spec _ E call V warn st args kws⟩

/-- `split(pattern, string, *args, maxsplit=_zero_sentinel, flags=_zero_sentinel)`,
`Lib/re/__init__.py:243-269`: as `sub`, with `maxsplit` for `count` and two required parameters; the
warning's call may raise and change the state, `_compile` runs from the state it left, and the method
`split` gets exactly `(string, maxsplit)`. -/
def SplitLaw : Prop :=
  BindLaw ∧ ShuffleLaw ∧ CompileLaw ∧
  ∀ (α R : Type) [Inhabited α] (E : Env) (call : PObj → String → List (Arg α) → Py R)
    (V : View α) (warn : WCall → St → Py Unit × St) (st : St) (args : List α) (kws : List (String × α)),
    let sg : Sig := ⟨"split", ["pattern", "string"], 0, true, ["maxsplit", "flags"]⟩
    (∀ e, bindArgs sg args kws = .error e → split E call V warn st args kws = (.error e, st)) ∧
    (bindArgs sg args kws = .ok () → ∃ p s,
      pick args kws 0 "pattern" = some p ∧ pick args kws 1 "string" = some s ∧
      split E call V warn st args kws =
        match shuffle V warn "split" "maxsplit" 2 (args.drop 2) (kws.lookup "maxsplit") (kws.lookup "flags") st with
        | (.error e, st') => (.error e, st')
        | (.ok (maxsplit, flags), st') =>
          composeSpec E call st' (V.pat p) (flagsZ V flags) "split" [.val s, maxsplit])

theorem splitLaw_proven : SplitLaw := by
  refine ⟨bindLaw_proven, shuffleLaw_proven, compileLaw_proven, fun α R _ E call V warn st args kws => ?_⟩
  intro sg
  refine ⟨fun e he => ?_, fun he => ?_⟩
  · have he' : bindArgs ⟨"split", ["pattern", "string"], 0, true, ["maxsplit", "flags"]⟩ args kws = .error e := he
    simp [split, he']
  · obtain ⟨p, hp⟩ := pick_bound sg args kws he 0 (by simp [sg])
    obtain ⟨s, hs⟩ := pick_bound sg args kws he 1 (by simp [sg])
    simp only [sg, List.getD_cons_zero, List.getD_cons_succ] at hp hs
    refine ⟨p, s, hp, hs, ?_⟩
    have he' : bindArgs ⟨"split", ["pattern", "string"], 0, true, ["maxsplit", "flags"]⟩ args kws = .ok () := he
    simp only [split, he', hp, hs, Option.getD_some, pickKw]
    rcases shuffle V warn "split" "maxsplit" 2 (args.drop 2) (kws.lookup "maxsplit") (kws.lookup "flags") st with ⟨x, st'⟩
    cases x with
    | error e => rfl
    | ok x => rfl

/-! ### `purge`, `escape`, `_pickle` -/

/-- `purge()`, `Lib/re/__init__.py:293-297`: with no arguments it empties `_cache` and `_cache2` and
clears `_compile_template`'s cache, hit and miss counts included, and changes nothing else; a keyword
is "unexpected" (there is no parameter to suggest), and a positional argument is "takes 0". -/
def PurgeLaw : Prop :=
  (∀ (α : Type) (st : St) (args : List α) (kws : List (String × α)),
    (args = [] → kws = [] → purge st args kws =
      (.ok (), { st with c1 := .emptyKeys, c2 := .emptyKeys, tpl := ⟨[], [], 0, 0⟩ })) ∧
    (∀ k v rest, kws = (k, v) :: rest → purge st args kws =
      (.error (.typeError s!"purge() got an unexpected keyword argument '{k}'"), st)) ∧
    (kws = [] → args ≠ [] → purge st args kws =
      (.error (.typeError (tooManyMsg ⟨"purge", [], 0, false, []⟩ args.length 0)), st))) ∧
  tooManyMsg ⟨"purge", [], 0, false, []⟩ 1 0 = "purge() takes 0 positional arguments but 1 was given" ∧
  tooManyMsg ⟨"purge", [], 0, false, []⟩ 2 0 = "purge() takes 0 positional arguments but 2 were given"

theorem purgeLaw_proven : PurgeLaw := by
  refine ⟨fun α st args kws => ⟨fun ha hk => ?_, fun k v rest hk => ?_, fun hk ha => ?_⟩, by decide, by decide⟩
  · subst ha; subst hk; rfl
  · subst hk
    have : bindArgs ⟨"purge", [], 0, false, []⟩ args ((k, v) :: rest) =
        .error (.typeError s!"purge() got an unexpected keyword argument '{k}'") := by
      simp only [bindArgs, kwLoop, Sig.names, List.append_nil, List.contains_nil, Bool.not_false, ite_true]
      rfl
    simp only [purge, this]
  · subst hk
    have hl : args.length > 0 := List.length_pos_iff.mpr ha
    have : bindArgs (α := α) ⟨"purge", [], 0, false, []⟩ args [] =
        .error (.typeError (tooManyMsg ⟨"purge", [], 0, false, []⟩ args.length 0)) := by
      have hk0 : kwLoop (α := α) ⟨"purge", [], 0, false, []⟩ (min args.length 0) [] [] = .ok () := rfl
      have hc : (args.length > 0 ∧ (!false) = true) := by simpa using hl
      simp only [bindArgs, hk0, List.filter_nil, List.length_nil]
      rw [if_pos hc]; rfl
    simp only [purge, this]

/-- `_special_chars_map`'s characters, `Lib/re/__init__.py:305`, as code points. -/
theorem specialSet_eq : specialSet = "()[]{}?*+-|^$\\.&~# \t\n\r\x0b\x0c".toList.map Char.toNat := by
  decide

/-- `escape(pattern)`, `Lib/re/__init__.py:307-315`: bound as `(pattern)`; a `str` gets a backslash
before each of `()[]{}?*+-|^$\.&~#`, space, `\t`, `\n`, `\r`, `\v`, `\f` and nothing else changes; a
bytes-like object is decoded as latin-1, escaped the same way and encoded back to `bytes` (which never
fails); anything else is the `TypeError` of `str(pattern, 'latin1')`. The `str` result is the one the
rest of the model uses (`Re.escape`). -/
def EscapeLaw : Prop :=
  BindLaw ∧
  let esc (c : Nat) : List Nat :=
    if c ∈ [40, 41, 91, 93, 123, 125, 63, 42, 43, 45, 124, 94, 36, 92, 46, 38, 126, 35, 32, 9, 10, 13, 11, 12]
    then [92, c] else [c]
  (∀ s, escapeBody (.str s) = .ok (.str (s.flatMap esc))) ∧
  (∀ b, (∀ x ∈ b, x < 256) → escapeBody (.buf b) = .ok (.bytes (b.flatMap esc))) ∧
  (∀ c, escapeBody (.obj c) = .error (.typeError s!"decoding to str: need a bytes-like object, {c} found")) ∧
  (∀ s, translate s = Re.escape s) ∧
  ∀ (α : Type) [Inhabited α] (V : α → EArg) (args : List α) (kws : List (String × α)),
    let sg : Sig := ⟨"escape", ["pattern"], 0, false, []⟩
    (∀ e, bindArgs sg args kws = .error e → escapeF V args kws = .error e) ∧
    (bindArgs sg args kws = .ok () → ∃ p, pick args kws 0 "pattern" = some p ∧
      escapeF V args kws = escapeBody (V p))

theorem translate_eq (s : List Nat) : translate s = s.flatMap (fun c =>
    if c ∈ [40, 41, 91, 93, 123, 125, 63, 42, 43, 45, 124, 94, 36, 92, 46, 38, 126, 35, 32, 9, 10, 13, 11, 12]
    then [92, c] else [c]) := by
  unfold translate specialSet
  congr 1
  funext c
  simp [List.contains_iff_mem]

theorem translate_lt (b : List Nat) (h : ∀ x ∈ b, x < 256) : ∀ x ∈ translate b, x < 256 := by
  intro x hx
  unfold translate at hx
  simp only [List.mem_flatMap] at hx
  obtain ⟨c, hc, hx⟩ := hx
  have hc' := h c hc
  split at hx
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with hx | hx
    · omega
    · omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    omega

theorem escapeLaw_proven : EscapeLaw := by
  refine ⟨bindLaw_proven, ?_⟩
  intro esc
  refine ⟨fun s => ?_, fun b hb => ?_, fun c => rfl, fun s => ?_, fun α _ V args kws => ?_⟩
  · simp only [escapeBody, translate_eq]; rfl
  · have hl : latin1 (translate b) = .ok (translate b) := by
      unfold latin1
      have : (translate b).all (· < 256) = true := by
        simp only [List.all_eq_true, decide_eq_true_eq]; exact translate_lt b hb
      rw [if_pos this]
    simp only [escapeBody, hl]
    rw [translate_eq]; rfl
  · unfold translate Re.escape
    congr 1
  · intro sg
    refine ⟨fun e he => ?_, fun he => ?_⟩
    · have he' : bindArgs ⟨"escape", ["pattern"], 0, false, []⟩ args kws = .error e := he
      simp [escapeF, he']
    · obtain ⟨p, hp⟩ := pick_bound sg args kws he 0 (by simp [sg])
      simp only [sg, List.getD_cons_zero] at hp
      have he' : bindArgs ⟨"escape", ["pattern"], 0, false, []⟩ args kws = .ok () := he
      exact ⟨p, hp, by simp [escapeF, he', hp]⟩

/-- `_pickle(p)`, `Lib/re/__init__.py:385-386`: the module's `_compile` (as found at the call) and the
pair `(p.pattern, p.flags)`, `p.pattern` read first; a compiled pattern gives its source (or `None`) and
its flags, and another object fails at `pattern` with `AttributeError`. -/
def PickleLaw : Prop :=
  (∀ (γ β : Type) (g : γ) (ga : String → Py β),
    pickle g ga = match ga "pattern" with
      | .error e => .error e
      | .ok a => match ga "flags" with
        | .error e => .error e
        | .ok b => .ok (g, a, b)) ∧
  (∀ (γ : Type) (g : γ) (q : Pat) (c : String),
    pickle g (patAttr (some q) c) = .ok (g, .src q.pattern, .flags q.flags)) ∧
  (∀ (γ : Type) (g : γ) (c : String),
    pickle g (patAttr none c) = .error (.named "AttributeError" ("'" ++ c ++ "' object has no attribute 'pattern'")))

theorem pickleLaw_proven : PickleLaw := by
  refine ⟨fun γ β g ga => ?_, fun γ g q c => ?_, fun γ g c => ?_⟩
  · unfold pickle
    cases ga "pattern" with
    | error e => rfl
    | ok a => cases ga "flags" <;> rfl
  · simp [pickle, patAttr]; rfl
  · have : ("' object has no attribute '" ++ ("pattern" ++ "'") : String) = "' object has no attribute 'pattern'" := by
      decide
    simp only [pickle, patAttr, String.append_assoc, this]; rfl

end PyLean.TextLibs.Re.Mod
