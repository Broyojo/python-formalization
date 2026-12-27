import PyLean.CoreLibs.ArgMod.BuildRows

/-! Exact statements for `add_argument`, the groups, the parser and the subparsers, and laws of the defaults and registries. Lib/argparse.py, CPython 3.15.2. -/

namespace PyLean.CoreLibs.ArgMod.Build

open PyLean PyLean.CoreLibs.Cli PyLean.CoreLibs.ArgMod PyLean.CoreLibs.ArgMod.Small
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

section
variable {ω U β : Type} [DecidableEq U] (W : World ω U) (S : Shop ω U)

/-! ### `add_argument` -/

/-- `required` is a TypeError, `nargs` equal to 0 a ValueError; the dest is set, and `required` to True, if `nargs` is not `'?'`, `'*'`, `'...'` or SUPPRESS. -/
def PosIs (dest : PStr) (kw : Attrs U) (s : BSt ω U) (R : Out (Exc U) (BSt ω U) β) (k : Attrs U → BSt ω U → Prop) : Prop :=
  if (kw.lookup "required").isSome then R = (.error (.py "TypeError" (cs "'required' is an invalid argument for positionals")), s)
  else Then (lift (isZero W (attr kw "nargs")) s) R fun z s =>
    if z then R = (.error (.py "ValueError" (cs "nargs for positionals must be != 0")), s)
    else Then (lift (memM W (attr kw "nargs") [.str (cs "?"), .str (cs "*"), .str (cs "..."), .str SUPPRESS]) s) R fun free s =>
      k (put "dest" (.str dest) (if free then kw else put "required" (.bool true) kw)) s
theorem pos_iff (dest : PStr) (kw : Attrs U) (s : BSt ω U) (R : Out (Exc U) (BSt ω U) β) (k : Attrs U → BSt ω U → Prop) : PosIs W dest kw s R k ↔ Then (positionalKw W dest kw s) R k := by
  unfold PosIs positionalKw; stepsB
/-- The first option string that is empty (IndexError) or begins with no prefix character (ValueError) ends it. A dest that is given stays; else it is `destOf`, with `_` for each `-`, and an empty one is a TypeError. -/
def OptIs (chars : PStr) (args : List PStr) (kw : Attrs U) (s : BSt ω U) (R : Out (Exc U) (BSt ω U) β) (k : Attrs U → BSt ω U → Prop) : Prop :=
  match args.find? (badStart chars) with
  | some o => R = (.error (if o = [] then .py "IndexError" (cs "string index out of range") else .py "ValueError" (cs "invalid option string " ++ repr o ++ cs ": must start with a character " ++ repr chars)), s)
  | none =>
    if ¬ isNone (attr kw "dest") then k kw s
    else
      let d := (destOf chars args).getD []
      if d = [] then R = (.error (.py "TypeError" (cs "dest= is required for options like " ++ join (cs ", ") (args.map repr))), s) else k (put "dest" (.str (d.map fun x => if x = 45 then 95 else x)) kw) s
theorem opt_iff (chars : PStr) (args : List PStr) (kw : Attrs U) (s : BSt ω U) (R : Out (Exc U) (BSt ω U) β) (k : Attrs U → BSt ω U → Prop) : OptIs chars args kw s R k ↔ Then (optionalKw chars args kw s) R k := by
  unfold OptIs optionalKw
  rw [infer_eq]
  generalize args.find? (badStart chars) = x
  rcases x with _ | _ | _
  rotate_left
  · dsimp only; stepsB; simp
  · dsimp only; stepsB; simp
  · dsimp only
    by_cases g : isNone (attr kw "dest") = true
    · simp only [g, not_true_eq_false, ite_false]
      rcases h : destOf chars args with _ | _ | ⟨c, d⟩
      · dsimp only [Option.getD]; stepsB; simp
      · dsimp only [Option.getD]; stepsB; simp
      · dsimp only [Option.getD]; stepsB; simp
    · simp only [g, not_false_eq_true, ite_true, Bool.false_eq_true]; stepsB
/-- No argument, or one that begins with no prefix character, is a positional, and `dest` is then not allowed beside it; anything else is a list of option strings. -/
def KwIs (chars : PStr) (args : List PStr) (kw : Attrs U) (s : BSt ω U) (R : Out (Exc U) (BSt ω U) β) (k : List PStr × Attrs U → BSt ω U → Prop) : Prop :=
  let options := OptIs chars args kw s R fun kw s => k (args, kw) s
  match args with
  | [] => match kw.lookup "dest" with
    | some (.str d) => PosIs W d kw s R fun kw s => k ([], kw) s
    | _ => R = (.error (.py "TypeError" (cs "~")), s)
  | [o] =>
    if o = [] then R = (.error (.py "IndexError" (cs "string index out of range")), s)
    else if ∃ c ∈ o.head?, c ∈ chars then options
    else if (kw.lookup "dest").isSome then R = (.error (.py "TypeError" (cs "dest supplied twice for positional argument, did you mean metavar?")), s)
    else PosIs W o kw s R fun kw s => k ([], kw) s
  | _ => options
theorem kw_iff (chars : PStr) (args : List PStr) (kw : Attrs U) (s : BSt ω U) (R : Out (Exc U) (BSt ω U) β) (k : List PStr × Attrs U → BSt ω U → Prop) : KwIs W chars args kw s R k ↔ Then (kwargsOf W chars args kw s) R k := by
  unfold KwIs kwargsOf
  rcases args with _ | ⟨_ | ⟨c, d⟩, _ | ⟨b, l⟩⟩
  · dsimp only
    rcases kw.lookup "dest" with _ | _ | _ | _ | d | _ | _ <;> dsimp only <;> stepsB
    exact pos_iff ..
  · dsimp only; stepsB; simp
  · dsimp only; stepsB; exact opt_iff ..
  · dsimp only; stepsB
    simp only [reduceCtorEq, ite_false, List.head?_cons, Option.mem_def, Option.some.injEq, exists_eq_left']
    exact ite_iff (opt_iff ..) (ite_iff Iff.rfl (pos_iff ..))
  · dsimp only; stepsB; exact opt_iff ..
/-- The order of the checks: the option strings or the dest; the default, from the keyword, else from `set_defaults`, else `argument_default`; the class of the action; its constructor; a positional that takes nothing; the type; the metavar; the help. Then the action is made and added. -/
def ArgIs (c : Nat) (args : List PStr) (kw : Attrs U) (s : BSt ω U) (R : Out (Exc U) (BSt ω U) β) (k : Nat → BSt ω U → Prop) : Prop :=
  let d := s.core c
  KwIs W (s.cont c).chars args kw s R fun r s1 =>
  let kw := withDefault d (s.cont c).argDefault r.2
  ClassIs W S d (attr kw "action") s1 R fun cls s1 => match cls with
  | none => Then (lift (reprM W (attr kw "action")) s1) R fun t s => R = (.error (.py "ValueError" (cs "unknown action " ++ t)), s)
  | some cls => Then (construct W S cls r.1 (kw.filter fun q => q.1 ≠ "action") s1) R fun n s =>
    Then (lift (if n.opts = [] then isZero W (attr n.attrs "nargs") else pure false) s) R fun z s =>
    if z then Then (lift (reprM W (attr kw "action")) s) R fun t s => R = (.error (.py "ValueError" (cs "action " ++ t ++ cs " is not valid for positional arguments")), s)
    else TypeCheckIs W S d (attr n.attrs "type") s R fun s => MetaCheckIs W S c n s R fun s => HelpCheckIs W S c n s R fun s =>
      AddIs W s.acts.length c { s with acts := s.acts ++ [n] } R fun s' => k s.acts.length s'
theorem arg_iff (c : Nat) (args : List PStr) (kw : Attrs U) (s : BSt ω U) (R : Out (Exc U) (BSt ω U) β) (k : Nat → BSt ω U → Prop) : ArgIs W S c args kw s R k ↔ Then (addArgument W S c args kw s) R k := by
  unfold ArgIs addArgument; stepsB
  rw [kw_iff]
  refine then_congr fun r s1 => ?_
  rw [class_iff]
  refine then_congr fun cls s1 => ?_
  cases cls with
  | none => dsimp only; stepsB
  | some cls =>
    dsimp only; stepsB
    refine then_congr fun n s => then_congr fun z s => ite_iff Iff.rfl ?_
    rw [typeCheck_iff]
    refine then_congr fun _ s => ?_
    rw [metaCheck_iff]
    refine then_congr fun _ s => ?_
    rw [helpCheck_iff]
    exact then_congr fun _ s => add_iff ..
/-- The value of `default` after `withDefault`: the given one, else that of the dest in `_defaults`, else `argument_default` if it is not None; nothing else changes. -/
def DefaultLaw (f : ∀ U : Type, Core U → Val U → Attrs U → Attrs U) : Prop := ∀ (U : Type) (k : Core U) (a : Val U) (kw : Attrs U) (d : PStr), kw.lookup "dest" = some (.str d) →
  (∀ n, n ≠ "default" → (f U k a kw).lookup n = kw.lookup n) ∧ (f U k a kw).lookup "default" = (kw.lookup "default").or ((k.defaults.lookup d).or (if isNone a then none else some a))
theorem lookup_put {K A : Type} [DecidableEq K] [BEq K] [LawfulBEq K] (k n : K) (v : A) : ∀ l : List (K × A), (put k v l).lookup n = if n = k then some v else l.lookup n
  | [] => by
    unfold put
    by_cases h : n = k
    · subst h; simp
    · have : (n == k) = false := beq_eq_false_iff_ne.2 h
      simp [List.lookup, this, h]
  | (a, b) :: l => by
    unfold put
    by_cases g : a = k
    · subst g
      rw [if_pos rfl, List.lookup_cons, List.lookup_cons]
      by_cases h : n = a
      · subst h; simp
      · have : (n == a) = false := beq_eq_false_iff_ne.2 h
        simp [this, h]
    · rw [if_neg g, List.lookup_cons, List.lookup_cons, lookup_put k n v l]
      by_cases h : n = a
      · subst h; simp [g]
      · have : (n == a) = false := beq_eq_false_iff_ne.2 h
        simp [this]
theorem defaultLaw : DefaultLaw fun _ => withDefault := by
  intro U k a kw d hd
  have e : isStr (attr kw "dest") = some d := by unfold attr; rw [hd]; rfl
  dsimp only
  unfold withDefault; rw [e]
  dsimp only [Option.bind]
  cases h : kw.lookup "default" with
  | some v => simp [h]
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, ite_false, Option.none_or]
    cases k.defaults.lookup d with
    | some v => exact ⟨fun n hn => by rw [lookup_put, if_neg hn], by rw [lookup_put, if_pos rfl]; rfl⟩
    | none =>
      dsimp only [Option.none_or]
      cases isNone a with
      | true => exact ⟨fun _ _ => rfl, h⟩
      | false => exact ⟨fun n hn => by simp only [Bool.false_eq_true, ite_false]; rw [lookup_put, if_neg hn], by simp only [Bool.false_eq_true, ite_false]; rw [lookup_put, if_pos rfl]⟩

/-- A type that is registered counts as what is registered for it: a str that names a callable passes, and every container that shares the registry knows it. -/
def RegisterLaw (f : ∀ (ω U : Type) [DecidableEq U], Nat → Val U → Val U → BM ω U Unit) : Prop := ∀ (ω U : Type) [DecidableEq U] (W : World ω U) (S : Shop ω U) (s : BSt ω U) (c e : Nat) (v : Val U) (u : U), (s.cont c).core < s.cores.length → (s.cont e).core = (s.cont c).core →
  (∀ l, v ≠ .list l) → W.callable u = true → S.fileType u = false → ∀ s', checkType W S ((f ω U c v (.other u) s).2.core e) v s' = (.ok (), s')
theorem registerLaw : RegisterLaw fun _ _ _ => registerType := by
  intro ω U _ W S s c e v u hc he hv h1 h2 s'
  have one (key : TKey U) (hk : keyOf v = some key) : checkType W S ((registerType c v (.other u) s).2.core e) v s' = (.ok (), s') := by
    have hd : ((registerType c v (.other u) s).2.core e).types.lookup key = some (.val (.other u)) := by
      unfold registerType; rw [hk]
      show ((s.onCore c _).core e).types.lookup key = _
      unfold BSt.core BSt.onCore
      show ((s.cores.modify (s.cont c).core _)[(s.cont e).core]?.getD {}).types.lookup key = _
      rw [he, List.getElem?_modify, List.getElem?_eq_getElem hc]
      simp [lookup_put]
    unfold checkType; rw [hk]; dsimp only; rw [hd]; simp [h1, h2]; rfl
  cases v with
  | list l => exact absurd rfl (hv l)
  | _ => exact one _ rfl
/-- `_SubParsersAction(...)` as a constructor: a keyword that it does not know, or no `prog` or `parser_class`, is a TypeError; else these attributes, with `_color` True. -/
def ParsersMade : Prop := ∀ (ω U : Type) [DecidableEq U] (W : World ω U) (S : Shop ω U) (opts : List PStr) (kw : Attrs U) (s : BSt ω U), construct W S .parsers opts kw s =
  if (∃ q ∈ kw, q.1 ∉ ["dest", "prog", "parser_class", "required", "help", "metavar"]) ∨ (kw.lookup "prog").isNone ∨ (kw.lookup "parser_class").isNone then (.error (.py "TypeError" (cs "~")), s)
  else (.ok ⟨.parsers, opts, [("dest", (kw.lookup "dest").getD (.str SUPPRESS)), ("nargs", .str (cs "A...")), ("const", .none), ("default", .none), ("type", .none), ("choices", .list []), ("required", (kw.lookup "required").getD (.bool false)),
    ("help", attr kw "help"), ("metavar", attr kw "metavar"), ("deprecated", .bool false), ("prog", attr kw "prog"), ("parser_class", attr kw "parser_class"), ("color", .bool true)], 0⟩, s)
theorem parsersMade : ParsersMade := by
  intro ω U _ W S opts kw s
  have e : (∃ q ∈ kw, q.1 ≠ "dest" ∧ q.1 ∉ accepts (.parsers : Cls U)) ↔ ∃ q ∈ kw, q.1 ∉ ["dest", "prog", "parser_class", "required", "help", "metavar"] := by
    constructor <;> rintro ⟨q, h1, h2⟩ <;> refine ⟨q, h1, ?_⟩ <;> simp_all [accepts]
  unfold construct; dsimp only
  by_cases h : ∃ q ∈ kw, q.1 ∉ ["dest", "prog", "parser_class", "required", "help", "metavar"]
  · rw [if_pos (e.2 h), if_pos (.inl h)]; rfl
  · rw [if_neg (fun g => h (e.1 g))]
    by_cases g : (kw.lookup "prog").isNone ∨ (kw.lookup "parser_class").isNone
    · rw [if_pos g, if_pos (.inr g)]; rfl
    · rw [if_neg g, if_neg (by rintro (x | x); exact h x; exact g x)]; rfl

/-! ### Groups -/

/-- With `prefix_chars` the DeprecationWarning is first, and nothing is made if it raises. Then the handler is checked. The new container shares the lists, dicts and registries of `c`, and has its conflict handler, prefix characters and `argument_default`, each unless it is given, and the title and description. -/
def NewGroupIs (c : Nat) (sort : Sort_) (o : GOpts U) (s : BSt ω U) (R : Out (Exc U) (BSt ω U) β) (k : Nat → BSt ω U → Prop) : Prop :=
  let p := s.cont c
  let made (s : BSt ω U) := HandlerIs (o.handler.getD p.handler) s R fun _ s => k s.conts.length { s with
    conts := s.conts ++ [⟨sort, p.core, o.chars.getD p.chars, o.handler.getD p.handler, o.argDefault.getD p.argDefault, o.title, o.description, [], [], 0, 0, none, [], .none⟩] }
  match o.chars with
  | some _ => Then (call (S.host.warn (cs "The use of the undocumented 'prefix_chars' parameter in ArgumentParser.add_argument_group() is deprecated.") "DeprecationWarning" 3) s) R fun _ s => made s
  | none => made s
theorem handler_same (h : PStr) (s : BSt ω U) (b : Bool) (s' : BSt ω U) (e : getHandler h s = (.ok b, s')) : s' = s := by
  unfold getHandler at e
  split at e
  · cases e; rfl
  · split at e
    · cases e; rfl
    · cases e
theorem newGroup_iff (c : Nat) (sort : Sort_) (o : GOpts U) (s : BSt ω U) (R : Out (Exc U) (BSt ω U) β) (k : Nat → BSt ω U → Prop) :
    NewGroupIs S c sort o s R k ↔ Then (newGroup S c sort o s) R k := by
  have made (p : Cont U) (s : BSt ω U) (hp : s.cont c = p) : (HandlerIs (o.handler.getD p.handler) s R fun _ s => k s.conts.length { s with
      conts := s.conts ++ [⟨sort, p.core, o.chars.getD p.chars, o.handler.getD p.handler, o.argDefault.getD p.argDefault, o.title, o.description, [], [], 0, 0, none, [], .none⟩] }) ↔
      Then (getHandler (o.handler.getD (s.cont c).handler) s) R fun _ s' => k s.conts.length { s' with
        conts := s'.conts ++ [⟨sort, (s.cont c).core, o.chars.getD (s.cont c).chars, o.handler.getD (s.cont c).handler, o.argDefault.getD (s.cont c).argDefault, o.title, o.description, [], [], 0, 0, none, [], .none⟩] } := by
    subst hp
    rw [handler_iff]
    rcases h : getHandler (o.handler.getD (s.cont c).handler) s with ⟨e | b, s'⟩
    · rw [then_error, then_error]
    · rw [then_ok, then_ok, handler_same _ _ _ _ h]
  unfold NewGroupIs newGroup
  cases h : o.chars with
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, ite_false]; stepsB
    simp only [h] at made; exact made _ s rfl
  | some x =>
    simp only [Option.isSome_some, ite_true]; stepsB
    rcases hw : call (S.host.warn (cs "The use of the undocumented 'prefix_chars' parameter in ArgumentParser.add_argument_group() is deprecated.") "DeprecationWarning" 3) s with ⟨e | b, s'⟩
    · rw [then_error, then_error]
    · rw [then_ok, then_ok]
      have hc : s'.cont c = s.cont c := by
        have h2 : (_, _).2 = s' := congrArg Prod.snd hw
        rw [← h2]; rfl
      simp only [h] at made; exact made _ s' hc
/-- Only a parser has argument groups; the group is the last of `_action_groups`. -/
def AddGroupIs (c : Nat) (o : GOpts U) (s : BSt ω U) (R : Out (Exc U) (BSt ω U) β) (k : Nat → BSt ω U → Prop) : Prop :=
  if (s.cont c).sort = .parser then NewGroupIs S c .group o s R fun g s => k g (s.onCont c fun p => { p with groups := p.groups ++ [g] })
  else R = (.error (.py "ValueError" (cs "argument groups cannot be nested")), s)
theorem addGroup_iff (c : Nat) (o : GOpts U) (s : BSt ω U) (R : Out (Exc U) (BSt ω U) β) (k : Nat → BSt ω U → Prop) :
    AddGroupIs S c o s R k ↔ Then (addGroup S c o s) R k := by
  unfold AddGroupIs addGroup; stepsB
  exact ite_iff (newGroup_iff ..) Iff.rfl
instance (s : Sort_) : Decidable (∃ p r, s = .mutex p r) := match s with
  | .parser => .isFalse (by rintro ⟨_, _, h⟩; cases h)
  | .group => .isFalse (by rintro ⟨_, _, h⟩; cases h)
  | .mutex p r => .isTrue ⟨p, r, rfl⟩
/-- An exclusive group takes no exclusive group; else the new one is the last of the shared `_mutually_exclusive_groups`. -/
def AddMutexIs (c : Nat) (required : Bool) (s : BSt ω U) (R : Out (Exc U) (BSt ω U) β) (k : Nat → BSt ω U → Prop) : Prop :=
  if ∃ p r, (s.cont c).sort = .mutex p r then R = (.error (.py "ValueError" (cs "mutually exclusive groups cannot be nested")), s)
  else NewGroupIs S c (.mutex c required) {} s R fun g s => k g (s.onCore c fun d => { d with mutex := d.mutex ++ [g] })
theorem addMutex_iff (c : Nat) (required : Bool) (s : BSt ω U) (R : Out (Exc U) (BSt ω U) β) (k : Nat → BSt ω U → Prop) : AddMutexIs S c required s R k ↔ Then (addMutex S c required s) R k := by
  unfold AddMutexIs addMutex; stepsB
  cases (s.cont c).sort with
  | mutex p r => dsimp only; stepsB; rw [if_pos ⟨p, r, rfl⟩]
  | _ => dsimp only; stepsB; rw [if_neg (by rintro ⟨_, _, h⟩; cases h)]; exact newGroup_iff ..

/-! ### Parents -/

/-- The groups by their titles, if no title is there twice; else the first title that is there again. -/
def TitlesLaw : Prop := ∀ (ω U : Type) (s : BSt ω U) (l : List Nat), ((l.map fun g => (s.cont g).title).Nodup → titles s l [] = .ok (l.map fun g => ((s.cont g).title, g))) ∧
  ∀ a g b, l = a ++ g :: b → (a.map fun g => (s.cont g).title).Nodup → (s.cont g).title ∈ a.map (fun g => (s.cont g).title) → titles s l [] = .error (s.cont g).title
theorem lookup_none {K A : Type} [BEq K] [LawfulBEq K] (k : K) : ∀ l : List (K × A), (l.lookup k).isSome = true ↔ k ∈ l.map (·.1)
  | [] => by simp
  | (a, b) :: l => by
    rw [List.lookup_cons]
    by_cases h : k = a
    · subst h; simp
    · have : (k == a) = false := beq_eq_false_iff_ne.2 h
      simp [this, lookup_none k l, h]
theorem titles_run {ω U : Type} (s : BSt ω U) (b : List Nat) : ∀ (l : List Nat) (m : List (Option PStr × Nat)), (m.map (·.1) ++ l.map fun g => (s.cont g).title).Nodup → titles s (l ++ b) m = titles s b (m ++ l.map fun g => ((s.cont g).title, g))
  | [], m, _ => by simp
  | g :: l, m, h => by
    rw [List.cons_append, titles]
    have h1 : ¬ ((m.lookup (s.cont g).title).isSome = true) := by
      rw [lookup_none]
      rw [List.nodup_append] at h
      intro hm
      exact h.2.2 _ hm _ (by simp) rfl
    rw [if_neg h1, titles_run s b l]
    · simp
    · simpa using h
theorem titlesLaw : TitlesLaw := by
  intro ω U s l
  constructor
  · intro h
    have := titles_run s [] l [] (by simpa using h)
    simpa [titles] using this
  · intro a g b h1 h2 h3
    subst h1
    rw [titles_run s (g :: b) a [] (by simpa using h2)]
    rw [titles, if_pos (by rw [lookup_none]; simpa using h3)]
/-- One group of the parent: it gets the group with its title, a new one with its title, description and conflict handler if there is none; and its actions go there. -/
def CopyGroupsIs (c : Nat) : List Nat → List (Option PStr × Nat) → List (Nat × Nat) → BSt ω U → Out (Exc U) (BSt ω U) β → (List (Option PStr × Nat) → List (Nat × Nat) → BSt ω U → Prop) → Prop
  | [], m, g, s, _, k => k m g s
  | x :: l, m, g, s, R, k =>
    let q := s.cont x
    let next (y : Nat) (m : List (Option PStr × Nat)) (s : BSt ω U) := CopyGroupsIs c l m (q.gacts.foldl (fun g a => put a y g) g) s R k
    match m.lookup q.title with
    | some y => next y m s
    | none => AddGroupIs S c { title := q.title, description := q.description, handler := some q.handler } s R fun y s => next y (m ++ [(q.title, y)]) s
theorem lookup_append_new {K A : Type} [BEq K] [LawfulBEq K] (k : K) (v : A) : ∀ l : List (K × A), l.lookup k = none → (l ++ [(k, v)]).lookup k = some v
  | [], _ => by simp [List.lookup]
  | (a, b) :: l, h => by
    rw [List.cons_append, List.lookup_cons]
    rw [List.lookup_cons] at h
    cases g : k == a with
    | true => rw [g] at h; cases h
    | false => rw [g] at h; exact lookup_append_new k v l h
theorem copyGroups_iff (c : Nat) : ∀ (l : List Nat) (m : List (Option PStr × Nat)) (g : List (Nat × Nat)) (s : BSt ω U) (R : Out (Exc U) (BSt ω U) β) (k : List (Option PStr × Nat) → List (Nat × Nat) → BSt ω U → Prop),
    CopyGroupsIs S c l m g s R k ↔ Then (copyGroups S c l m g s) R fun r s => k r.1 r.2 s
  | [], m, g, s, R, k => by unfold CopyGroupsIs copyGroups; stepsB
  | x :: l, m, g, s, R, k => by
    unfold CopyGroupsIs copyGroups; stepsB
    cases h : m.lookup (s.cont x).title with
    | some y => dsimp only; stepsB; rw [h]; exact copyGroups_iff c l _ _ s R k
    | none =>
      dsimp only; stepsB; rw [addGroup_iff]
      refine then_congr fun y s' => ?_
      have e := lookup_append_new _ y _ h
      refine (copyGroups_iff c l _ _ s' R k).trans ?_
      simp only [e, Option.getD_some]
/-- One exclusive group of the parent: a new one, as required as it, in `c` itself or in the group with the title of the group that it is in. -/
def CopyMutexIs (c other : Nat) (m : List (Option PStr × Nat)) : List Nat → List (Nat × Nat) → BSt ω U → Out (Exc U) (BSt ω U) β → (List (Nat × Nat) → BSt ω U → Prop) → Prop
  | [], g, s, _, k => k g s
  | x :: l, g, s, R, k =>
    let (p, r) := match (s.cont x).sort with | .mutex p r => (p, r) | _ => (other, false)
    AddMutexIs S (if p = other then c else (m.lookup (s.cont p).title).getD 0) r s R fun y s' => CopyMutexIs c other m l ((s.cont x).gacts.foldl (fun g a => put a y g) g) s' R k
theorem copyMutex_iff (c other : Nat) (m : List (Option PStr × Nat)) : ∀ (l : List Nat) (g : List (Nat × Nat)) (s : BSt ω U) (R : Out (Exc U) (BSt ω U) β) (k : List (Nat × Nat) → BSt ω U → Prop),
    CopyMutexIs S c other m l g s R k ↔ Then (copyMutex S c other m l g s) R k
  | [], g, s, R, k => by unfold CopyMutexIs copyMutex; stepsB
  | x :: l, g, s, R, k => by
    unfold CopyMutexIs copyMutex; stepsB
    rw [addMutex_iff]
    exact then_congr fun y s' => copyMutex_iff c other m l _ s' R k
/-- `_add_container_actions`: the groups, the exclusive groups, then every action of the parent, in its order, into its new exclusive group or group, or into `c`. The actions are the same objects. -/
def ContainerIs (c other : Nat) (s : BSt ω U) (R : Out (Exc U) (BSt ω U) β) (k : BSt ω U → Prop) : Prop :=
  match titles s (s.cont c).groups [] with
  | .error t => R = (.error (.py "ValueError" (cs "cannot merge actions - two groups are named " ++ titleText t)), s)
  | .ok m => CopyGroupsIs S c (s.cont other).groups m [] s R fun m g s1 => CopyMutexIs S c other m (s.core other).mutex g s1 R fun g s2 =>
    EachB (fun a s R k => AddIs W a ((g.lookup a).getD c) s R k) (s2.core other).acts s2 R k
theorem container_iff (c other : Nat) (s : BSt ω U) (R : Out (Exc U) (BSt ω U) β) (k : BSt ω U → Prop) : ContainerIs W S c other s R k ↔ Then (addContainer W S c other s) R fun _ s => k s := by
  unfold ContainerIs addContainer; stepsB
  split
  · next t h => rw [h]; dsimp only; stepsB
  · next m h =>
    rw [h]; dsimp only; stepsB
    rw [copyGroups_iff]
    refine then_congr fun r s1 => ?_
    rw [copyMutex_iff]
    exact then_congr fun g s2 => eachB_iff (f := fun a s R k => AddIs W a ((g.lookup a).getD c) s R k) (fun a s R k => add_iff W a ((g.lookup a).getD c) s R k) _ s2 R k

/-! ### The parser -/

/-- One parent. Anything but a parser, a group too, is a TypeError; what the parents before it gave stays. Else its actions, and then its `_defaults` over those of the parser. -/
def ParentIs (p : Nat) (q : Option Nat) (s : BSt ω U) (R : Out (Exc U) (BSt ω U) β) (k : BSt ω U → Prop) : Prop :=
  let bad := R = (.error (.py "TypeError" (cs "parents must be a list of ArgumentParser")), s)
  match q with
  | none => bad
  | some q => if (s.cont q).sort = .parser then
      ContainerIs W S p q s R fun s => k (s.onCore p fun d => { d with defaults := (s.core q).defaults.foldl (fun d r => put r.1 r.2 d) d.defaults })
    else bad
theorem parent_iff (p : Nat) (q : Option Nat) (s : BSt ω U) (R : Out (Exc U) (BSt ω U) β) (k : BSt ω U → Prop) : ParentIs W S p q s R k ↔ Then (newParser.parent W S p q s) R fun _ s => k s := by
  unfold ParentIs newParser.parent; stepsB
  cases q with
  | none => dsimp only [Option.filter]; stepsB
  | some q =>
    dsimp only [Option.filter]
    by_cases h : (s.cont q).sort = .parser
    · simp only [h, decide_true, ite_true]; unfold newParser.take; stepsB; exact container_iff ..
    · simp only [h, decide_false, ite_false, Bool.false_eq_true]; stepsB
def helpKw (U : Type) : Attrs U := [("action", .str (cs "help")), ("default", .str SUPPRESS), ("help", .str (cs "show this help message and exit"))]
/-- The handler is checked before anything is made. Then a container with lists of its own, the twelve classes of actions, and the groups "positional arguments" and "options"; None stands for `_identity` as a type. The option for the help begins with `-` if that is a prefix character,
else with the first one; without any, an IndexError, also if there is no help. Then the parents, in their order. The parser keeps `prog`, from `_prog_name`, and nine arguments as they are; an exception of `_prog_name` comes before the groups. -/
def ParserIs (o : Opts_ U) (parents : List (Option Nat)) (s : BSt ω U) (R : Out (Exc U) (BSt ω U) β) (k : Nat → BSt ω U → Prop) : Prop :=
  HandlerIs o.handler s R fun _ s =>
  let p := s.conts.length
  Then (lift (progName S.host o.prog) { s with
      cores := s.cores ++ [⟨[], [], [], false, [], registry, []⟩]
      conts := s.conts ++ [⟨.parser, s.cores.length, o.chars, o.handler, o.argDefault, none, o.description, [], [], 0, 0, none, [], o.cls⟩] }) R fun prog s =>
  AddGroupIs S p { title := some (cs "positional arguments") } (s.onCont p fun c => { c with attrs := [("prog", .str prog), ("usage", o.usage), ("epilog", o.epilog), ("formatter_class", o.formatter),
      ("fromfile_prefix_chars", o.fromfile), ("add_help", .bool o.addHelp), ("allow_abbrev", o.abbrev_), ("exit_on_error", o.exitOnError), ("suggest_on_error", o.suggest), ("color", o.color)] }) R fun a s =>
  AddGroupIs S p { title := some (cs "options") } (s.onCont p fun c => { c with pos := a }) R fun b s =>
  let s := (s.onCont p fun c => { c with opt := b }).onCore p fun d => { d with types := put .none .ident d.types }
  let rest (s : BSt ω U) := EachB (ParentIs W S p) parents s R fun s => k p s
  match (if 45 ∈ o.chars then some 45 else o.chars.head?) with
  | none => R = (.error (.py "IndexError" (cs "string index out of range")), s)
  | some d => if o.addHelp then ArgIs W S p [[d, 104], [d, d, 104, 101, 108, 112]] (helpKw U) s R fun _ s => rest s else rest s
theorem parser_iff (o : Opts_ U) (parents : List (Option Nat)) (s : BSt ω U) (R : Out (Exc U) (BSt ω U) β) (k : Nat → BSt ω U → Prop) : ParserIs W S o parents s R k ↔ Then (newParser W S o parents s) R k := by
  have hh : cs "h" = [104] := by decide
  have he : cs "help" = [104, 101, 108, 112] := by decide
  unfold ParserIs newParser; stepsB
  rw [handler_iff]
  rcases h : getHandler o.handler s with ⟨e | b, s'⟩
  · rw [then_error, then_error]
  · rw [then_ok, then_ok, handler_same _ _ _ _ h]
    refine then_congr fun prog s => ?_
    rw [addGroup_iff]
    refine then_congr fun a s => ?_
    rw [addGroup_iff]
    refine then_congr fun b s => ?_
    generalize (if 45 ∈ o.chars then some 45 else o.chars.head?) = x
    cases x with
    | none => dsimp only; stepsB
    | some d =>
      dsimp only; stepsB
      refine ite_iff ?_ (eachB_iff (fun q s R k => parent_iff W S _ q s R k) _ _ R _)
      rw [arg_iff, hh, he]
      exact then_congr fun _ s => eachB_iff (fun q s R k => parent_iff W S _ q s R k) _ _ R _
/-- `_get_optional_actions` and `_get_positional_actions`: the actions with, and those without option strings, in their order. -/
def ActionsLaw (o p : ∀ (ω U : Type), BSt ω U → Nat → List Nat) : Prop := ∀ (ω U : Type) (s : BSt ω U) (c : Nat),
  (o ω U s c).Sublist (s.core c).acts ∧ (p ω U s c).Sublist (s.core c).acts ∧ (∀ a ∈ o ω U s c, (s.act a).opts ≠ []) ∧ (∀ a ∈ p ω U s c, (s.act a).opts = []) ∧ (o ω U s c).length + (p ω U s c).length = (s.core c).acts.length
theorem actionsLaw : ActionsLaw (fun _ _ => optionalActions) (fun _ _ => positionalActions) := by
  intro ω U s c
  refine ⟨List.filter_sublist, List.filter_sublist, fun a h => ?_, fun a h => ?_, ?_⟩
  · unfold optionalActions at h; simpa using (List.mem_filter.1 h).2
  · unfold positionalActions at h; simpa using (List.mem_filter.1 h).2
  · unfold optionalActions positionalActions
    dsimp only
    induction (s.core c).acts with
    | nil => rfl
    | cons a l ih => by_cases h : (s.act a).opts = [] <;> simp [List.filter_cons, h] at ih ⊢ <;> omega
/-- Once only. `parser_class` is the class of the parser, if it is not given. With a title or description the action has a group of its own, called "subcommands" if no title is given; else it is with the positionals. The prefix of the names is `prog`, else the usage, by the formatter and
the name of the parser, for the required options, the positionals and the exclusive groups. The class of the action is that for `action`, without it the one registered for 'parsers', and it is called without option strings, with all other keywords. The action gets the `color` of the parser;
the help is checked; then it is added. `_subparsers` is set before all of this, and stays if it fails. -/
def SubsIs (c : Nat) (kw : Attrs U) (s : BSt ω U) (R : Out (Exc U) (BSt ω U) β) (k : Nat → BSt ω U → Prop) : Prop :=
  let P := s.cont c
  let kw := if (kw.lookup "parser_class").isSome then kw else kw ++ [("parser_class", P.cls)]
  let rest (g : Nat) (s : BSt ω U) :=
    let s := s.onCont c fun p => { p with sub := some g }
    let kw := kw.filter fun q => q.1 ≠ "title" ∧ q.1 ≠ "description"
    let d := s.core c
    let go (prog : Val U) (s : BSt ω U) :=
      let kw := put "prog" prog kw
      ClassIs W S d ((kw.lookup "action").getD (.str (cs "parsers"))) s R fun cls s => match cls with
      | none => R = (.error (.py "TypeError" (cs "~")), s)
      | some cls => Then (construct W S cls [] (kw.filter fun q => q.1 ≠ "action") s) R fun n s =>
        let n := { n with attrs := put "color" (attr P.attrs "color") n.attrs }
        HelpCheckIs W S c n s R fun s => AddIs W s.acts.length g { s with acts := s.acts ++ [n] } R fun s' => k s.acts.length s'
    let need := (optionalActions s c).filter fun a => truthy (attr (s.act a).attrs "required")
    if isNone (attr kw "prog") then Then (call (S.usage (attr P.attrs "formatter_class") (attr P.attrs "prog") (need ++ positionalActions s c) (s.core c).mutex) s) R fun t s => go (.str t) s
    else go (attr kw "prog") s
  if P.sub.isSome then R = (.error (.py "ValueError" (cs "cannot have multiple subparser arguments")), s)
  else if (kw.lookup "title").isSome ∨ (kw.lookup "description").isSome then
    AddGroupIs S c { title := match kw.lookup "title" with | some t => isStr t | none => some (cs "subcommands"), description := attr kw "description" } s R rest
  else rest P.pos s
theorem subs_iff (c : Nat) (kw : Attrs U) (s : BSt ω U) (R : Out (Exc U) (BSt ω U) β) (k : Nat → BSt ω U → Prop) : SubsIs W S c kw s R k ↔ Then (addSubparsers W S c kw s) R k := by
  have tail (P : Cont U) (g : Nat) (kw : Attrs U) (d : Core U) (s : BSt ω U) :
      (ClassIs W S d ((kw.lookup "action").getD (.str (cs "parsers"))) s R fun cls s => match cls with
        | none => R = (.error (.py "TypeError" (cs "~")), s)
        | some cls => Then (construct W S cls [] (kw.filter fun q => q.1 ≠ "action") s) R fun n s =>
          let n := { n with attrs := put "color" (attr P.attrs "color") n.attrs }
          HelpCheckIs W S c n s R fun s => AddIs W s.acts.length g { s with acts := s.acts ++ [n] } R fun s' => k s.acts.length s') ↔
      Then (actionClass W S d ((kw.lookup "action").getD (.str (cs "parsers"))) s) R fun cls s => Then ((match cls with
        | none => errB "TypeError" (cs "~")
        | some cls => do
          let n ← construct W S cls [] (kw.filter fun q => q.1 ≠ "action")
          let n := { n with attrs := put "color" (attr P.attrs "color") n.attrs }
          checkHelp W S c n
          let s ← getB
          setB fun s => { s with acts := s.acts ++ [n] }
          addAction W s.acts.length g
          pure s.acts.length : BM ω U Nat) s) R k := by
    rw [class_iff]
    refine then_congr fun cls s => ?_
    cases cls with
    | none => dsimp only; stepsB
    | some cls =>
      dsimp only; stepsB
      refine then_congr fun n s => ?_
      rw [helpCheck_iff]
      exact then_congr fun _ s => add_iff ..
  unfold SubsIs addSubparsers; stepsB
  refine ite_iff Iff.rfl (ite_iff ?_ ?_)
  · rw [addGroup_iff]
    exact then_congr fun g s => ite_iff (then_congr fun t s => tail _ _ _ _ _) (tail _ _ _ _ _)
  · exact ite_iff (then_congr fun t s => tail _ _ _ _ _) (tail _ _ _ _ _)

/-! ### Defaults and registries -/

theorem lookup_foldl {K A : Type} [DecidableEq K] [BEq K] [LawfulBEq K] (n : K) : ∀ (kw d : List (K × A)), (kw.map (·.1)).Nodup → (kw.foldl (fun d q => put q.1 q.2 d) d).lookup n = (kw.lookup n).or (d.lookup n)
  | [], d, _ => by simp
  | (a, b) :: l, d, h => by
    rw [List.map_cons, List.nodup_cons] at h
    rw [List.foldl_cons, lookup_foldl n l _ h.2, lookup_put, List.lookup_cons]
    by_cases g : n = a
    · subst g
      have : l.lookup n = none := by
        cases e : l.lookup n with
        | none => rfl
        | some v => exact absurd ((lookup_none n l).1 (by rw [e]; rfl)) h.1
      simp [this]
    · have : (n == a) = false := beq_eq_false_iff_ne.2 g
      simp [g, this]
/-- `set_defaults`: `_defaults` has the new values over the old ones, and each action of the container whose dest is among them has that value as its `default`; nothing else changes. -/
def SetLaw (f : ∀ (ω U : Type), Nat → NS U → BSt ω U → BSt ω U) : Prop := ∀ (ω U : Type) (c : Nat) (kw : NS U) (s : BSt ω U), (kw.map (·.1)).Nodup → (s.cont c).core < s.cores.length →
  (f ω U c kw s).conts = s.conts ∧ (f ω U c kw s).ext = s.ext ∧ (∀ d, ((f ω U c kw s).core c).defaults.lookup d = (kw.lookup d).or ((s.core c).defaults.lookup d)) ∧
  (∀ x : NS U, { (f ω U c kw s).core c with defaults := x } = { s.core c with defaults := x }) ∧ (∀ i, i ≠ (s.cont c).core → (f ω U c kw s).cores[i]? = s.cores[i]?) ∧
  ∀ a, (f ω U c kw s).acts[a]? = s.acts[a]?.map fun n => if a ∈ (s.core c).acts then (match kw.lookup n.dest with | some v => { n with attrs := put "default" v n.attrs } | none => n) else n
def setSt (c : Nat) (kw : NS U) (s : BSt ω U) : BSt ω U := ((setDefaults c kw : BM ω U Unit) s).2
theorem put_put {K A : Type} [DecidableEq K] (k : K) (v : A) : ∀ l : List (K × A), put k v (put k v l) = put k v l
  | [] => by simp [put]
  | (a, b) :: l => by
    rw [put]
    by_cases h : a = k
    · simp [h, put]
    · rw [ite_eq_right h, put, ite_eq_right h, put_put k v l]
omit [DecidableEq U] in
theorem dest_put (n : Node U) (v : Val U) : ({ n with attrs := put "default" v n.attrs } : Node U).dest = n.dest := by
  unfold Node.dest attr; rw [lookup_put, if_neg (by decide)]
theorem setLaw : SetLaw fun _ _ => setSt := by
  intro ω U c kw s hk hc
  let g (n : Node U) : Node U := match kw.lookup n.dest with | some v => { n with attrs := put "default" v n.attrs } | none => n
  let f (s : BSt ω U) (a : Nat) : BSt ω U := match kw.lookup (s.act a).dest with | some v => s.onAct a fun n => { n with attrs := put "default" v n.attrs } | none => s
  have gg : ∀ n, g (g n) = g n := by
    intro n
    show (match kw.lookup (g n).dest with | some v => { g n with attrs := put "default" v (g n).attrs } | none => g n) = g n
    cases h : kw.lookup n.dest with
    | none =>
      have : g n = n := by show (match kw.lookup n.dest with | some v => _ | none => _) = _; rw [h]
      rw [this, h]
    | some v =>
      have : g n = { n with attrs := put "default" v n.attrs } := by show (match kw.lookup n.dest with | some v => _ | none => _) = _; rw [h]
      rw [this, dest_put, h]
      dsimp only; rw [put_put]
  have one : ∀ (s : BSt ω U) (a b : Nat), (f s a).acts[b]? = s.acts[b]?.map fun n => if b = a then g n else n := by
    intro s a b
    show (match kw.lookup (s.act a).dest with | some v => s.onAct a _ | none => s).acts[b]? = _
    by_cases hb : b = a
    · subst hb
      cases hs : s.acts[b]? with
      | none =>
        split
        · unfold BSt.onAct; rw [List.getElem?_modify, hs]; rfl
        · rw [hs]; rfl
      | some n =>
        have hn : s.act b = n := by unfold BSt.act; rw [hs]; rfl
        rw [hn]
        have hg : g n = (match kw.lookup n.dest with | some v => { n with attrs := put "default" v n.attrs } | none => n) := rfl
        simp only [ite_true, Option.map_some]; rw [hg]
        cases kw.lookup n.dest with
        | some v => dsimp only; unfold BSt.onAct; rw [List.getElem?_modify, hs]; simp
        | none => exact hs
    · split
      · unfold BSt.onAct; rw [List.getElem?_modify]
        cases s.acts[b]? <;> simp [hb, Ne.symm hb]
      · cases s.acts[b]? <;> simp [hb]
  have keep : ∀ (l : List Nat) (s : BSt ω U), (l.foldl f s).conts = s.conts ∧ (l.foldl f s).cores = s.cores ∧ (l.foldl f s).ext = s.ext := by
    intro l
    induction l with
    | nil => intro s; exact ⟨rfl, rfl, rfl⟩
    | cons a l ih =>
      intro s
      have : (f s a).conts = s.conts ∧ (f s a).cores = s.cores ∧ (f s a).ext = s.ext := by
        show (match kw.lookup (s.act a).dest with | some v => s.onAct a _ | none => s).conts = _ ∧ (match kw.lookup (s.act a).dest with | some v => s.onAct a _ | none => s).cores = _ ∧ (match kw.lookup (s.act a).dest with | some v => s.onAct a _ | none => s).ext = _
        split <;> exact ⟨rfl, rfl, rfl⟩
      rw [List.foldl_cons]
      exact ⟨(ih _).1.trans this.1, (ih _).2.1.trans this.2.1, (ih _).2.2.trans this.2.2⟩
  have all : ∀ (l : List Nat) (s : BSt ω U) (b : Nat), (l.foldl f s).acts[b]? = s.acts[b]?.map fun n => if b ∈ l then g n else n := by
    intro l
    induction l with
    | nil => intro s b; show s.acts[b]? = _; cases h : s.acts[b]? <;> simp
    | cons a l ih =>
      intro s b
      rw [List.foldl_cons, ih, one]
      cases s.acts[b]? with
      | none => rfl
      | some n => by_cases h1 : b = a <;> by_cases h2 : b ∈ l <;> simp [h1, h2, gg] <;> simp_all
  have e : setSt c kw s = (s.core c).acts.foldl f (s.onCore c fun k => { k with defaults := kw.foldl (fun d q => put q.1 q.2 d) k.defaults }) := by
    show ((s.onCore c _).core c).acts.foldl f _ = _
    congr 1
    unfold BSt.core BSt.onCore BSt.cont
    rw [List.getElem?_modify]
    cases s.cores[(s.conts[c]?.getD {}).core]? <;> simp
  have hc' : s.cores[(s.cont c).core]? = some (s.core c) := by unfold BSt.core; rw [List.getElem?_eq_getElem hc]; rfl
  have core' : (setSt c kw s).core c = { s.core c with defaults := kw.foldl (fun d q => put q.1 q.2 d) (s.core c).defaults } := by
    rw [e]
    have k := keep (s.core c).acts (s.onCore c fun k => { k with defaults := kw.foldl (fun d q => put q.1 q.2 d) k.defaults })
    have hcont : ((s.core c).acts.foldl f (s.onCore c fun k => { k with defaults := kw.foldl (fun d q => put q.1 q.2 d) k.defaults })).cont c = s.cont c := by unfold BSt.cont; rw [k.1]; rfl
    have cc : ∀ t : BSt ω U, t.core c = t.cores[(t.cont c).core]?.getD {} := fun _ => rfl
    refine (cc _).trans ?_
    rw [hcont, k.2.1]
    unfold BSt.onCore
    dsimp only
    rw [List.getElem?_modify, hc']; simp
  dsimp only
  refine ⟨?_, ?_, fun d => ?_, fun x => ?_, fun i hi => ?_, fun a => ?_⟩
  · rw [e, (keep _ _).1]; rfl
  · rw [e, (keep _ _).2.2]; rfl
  · rw [core']; exact lookup_foldl d kw _ hk
  · rw [core']
  · rw [e, (keep _ _).2.1]; unfold BSt.onCore; dsimp only; rw [List.getElem?_modify]; cases s.cores[i]? <;> simp [Ne.symm hi]
  · rw [e, all]; rfl
/-- `get_default`: that of the first action with this dest whose default is not None; without one, that of `set_defaults`; else None. -/
def GetLaw (f : ∀ (ω U : Type), BSt ω U → Nat → PStr → Val U) : Prop := ∀ (ω U : Type) (s : BSt ω U) (c : Nat) (d : PStr),
  let has (a : Nat) := (s.act a).dest = d ∧ isNone (attr (s.act a).attrs "default") = false
  (∀ l a r, (s.core c).acts = l ++ a :: r → (∀ x ∈ l, ¬ has x) → has a → f ω U s c d = attr (s.act a).attrs "default") ∧ ((∀ x ∈ (s.core c).acts, ¬ has x) → f ω U s c d = ((s.core c).defaults.lookup d).getD .none)
theorem getLaw : GetLaw fun _ _ => getDefault := by
  intro ω U s c d
  dsimp only
  constructor
  · intro l a r h h1 h2
    unfold getDefault
    have : (s.core c).acts.find? (fun a => decide ((s.act a).dest = d) && !isNone (attr (s.act a).attrs "default")) = some a := by
      rw [h, List.find?_append, List.find?_eq_none.2 (fun x hx => by have := h1 x hx; simpa using this)]
      simp [h2.1, h2.2]
    rw [this]
  · intro h
    unfold getDefault
    rw [List.find?_eq_none.2 (fun x hx => by have := h x hx; simpa using this)]
/-- `register`, `_registry_get` and `_pop_action_class`: what was registered last for a value is found, all else is as before; without an entry it is the default; a registry that is not there is a KeyError. The class is what is registered for `action`, else the value of `action` itself, and `action` leaves the keywords. -/
structure RegFns where
  reg : ∀ (K V : Type) [DecidableEq K], Regs K V → String → K → V → Regs K V
  get : ∀ (U K V : Type) [DecidableEq K], Regs K V → String → K → V → Except (Exc U) V
  pop : ∀ (U K V : Type) [DecidableEq K], Regs K V → (K → V) → List (String × K) → K → Except (Exc U) (V × List (String × K))
def regFns : RegFns := ⟨fun _ _ _ => register, fun _ _ _ _ => registryGet, fun _ _ _ _ => popClass⟩
def RegLaw (F : RegFns) : Prop := ∀ (U K V : Type) [DecidableEq K] (g : Regs K V) (n : String) (v : K) (o d : V),
  F.get U K V (F.reg K V g n v o) n v d = .ok o ∧ (∀ w, w ≠ v → F.get U K V (F.reg K V g n v o) n w d = .ok ((F.get U K V g n w d).toOption.getD d)) ∧ (∀ m, m ≠ n → ∀ w, F.get U K V (F.reg K V g n v o) m w d = F.get U K V g m w d) ∧
  F.get U K V [] n v d = .error (.py "KeyError" (cs n)) ∧ F.get U K V [(n, [])] n v d = .ok d ∧
  ∀ (inj : K → V) (kw : List (String × K)) (a : K), F.pop U K V g inj kw a = match F.get U K V g "action" ((kw.lookup "action").getD a) (inj ((kw.lookup "action").getD a)) with
    | .ok c => .ok (c, kw.filter fun q => q.1 ≠ "action")
    | .error e => .error e
theorem regLaw : RegLaw regFns := by
  intro U K V _ g n v o d
  show registryGet (register g n v o) n v d = _ ∧ (∀ w, w ≠ v → registryGet (register g n v o) n w d = .ok ((registryGet (U := U) g n w d).toOption.getD d)) ∧ (∀ m, m ≠ n → ∀ w, registryGet (register g n v o) m w d = registryGet g m w d) ∧ _
  refine ⟨?_, fun w hw => ?_, fun m hm w => ?_, rfl, ?_, fun _ _ _ => rfl⟩
  · unfold registryGet register; rw [lookup_put, if_pos rfl]; dsimp only; rw [lookup_put, if_pos rfl]; rfl
  · unfold registryGet register; rw [lookup_put, if_pos rfl]; dsimp only; rw [lookup_put, if_neg hw]
    cases g.lookup n <;> rfl
  · unfold registryGet register; rw [lookup_put, if_neg hm]
  · show registryGet _ _ _ _ = _; unfold registryGet; simp [List.lookup]

/-! ### `_SubParsersAction.add_parser` -/

theorem then_getS (s : SubSt ω U) (R : Out (Exc U) (SubSt ω U) β) (k : SubSt ω U → SubSt ω U → Prop) : Then ((getS : SM ω U (SubSt ω U)) s) R k ↔ k s s := then_ok s s R k
theorem then_setS (f : SubSt ω U → SubSt ω U) (s : SubSt ω U) (R : Out (Exc U) (SubSt ω U) β) (k : Unit → SubSt ω U → Prop) : Then ((setS f : SM ω U Unit) s) R k ↔ k () (f s) := then_ok () (f s) R k
/-- `prog` is the prefix, a space and the name, and `color` that of the action, if they are not given or None. A name, and then an alias, that is there already is a ValueError. With a `help`, even None, a pseudo-action is the last of `_choices_actions`, before the parser is made, and stays
there if that fails; the parser does not see `help`. Then the parser is made, the help is checked, the name and all aliases lead to it, and they are deprecated, if so. -/
def AddParserIs (text : Val U → Op ω U PStr) (make : Attrs U → Op ω U U) (check : U → Attrs U → Op ω U Unit) (name : PStr) (aliases : List PStr) (deprecated : Bool) (kw : Attrs U)
    (s : SubSt ω U) (R : Out (Exc U) (SubSt ω U) β) (k : U → SubSt ω U → Prop) : Prop :=
  let go (kw : Attrs U) (s : SubSt ω U) :=
    let kw := if isNone (attr kw "color") then put "color" s.color kw else kw
    if (s.map.lookup name).isSome then R = (.error (.py "ValueError" (cs "conflicting subparser: " ++ name)), s)
    else match aliases.find? fun a => (s.map.lookup a).isSome with
      | some a => R = (.error (.py "ValueError" (cs "conflicting subparser alias: " ++ a)), s)
      | none =>
        let done (p : U) (s : SubSt ω U) := k p { s with map := (name :: aliases).foldl (fun m n => put n p m) s.map, deprecated := if deprecated then s.deprecated ++ name :: aliases else s.deprecated }
        match kw.lookup "help" with
        | none => Then (callS (make (kw.filter fun q => q.1 ≠ "help")) { s with pseudo := s.pseudo ++ [] }) R done
        | some h => Then (callS (make (kw.filter fun q => q.1 ≠ "help")) { s with pseudo := s.pseudo ++ [pseudo name aliases h] }) R fun p s => Then (callS (check p (pseudo name aliases h)) s) R fun _ s => done p s
  if isNone (attr kw "prog") then Then (callS (text s.pre) s) R fun t s => go (put "prog" (.str (t ++ cs " " ++ name)) kw) s else go kw s
theorem addParser_iff (text : Val U → Op ω U PStr) (make : Attrs U → Op ω U U) (check : U → Attrs U → Op ω U Unit) (name : PStr) (aliases : List PStr) (deprecated : Bool) (kw : Attrs U)
    (s : SubSt ω U) (R : Out (Exc U) (SubSt ω U) β) (k : U → SubSt ω U → Prop) : AddParserIs text make check name aliases deprecated kw s R k ↔ Then (addParser text make check name aliases deprecated kw s) R k := by
  have go : ∀ (kw : Attrs U) (s : SubSt ω U), _ := fun kw s => show ((let kw := if isNone (attr kw "color") then put "color" s.color kw else kw
    if (s.map.lookup name).isSome then R = (.error (.py "ValueError" (cs "conflicting subparser: " ++ name)), s)
    else match aliases.find? fun a => (s.map.lookup a).isSome with
      | some a => R = (.error (.py "ValueError" (cs "conflicting subparser alias: " ++ a)), s)
      | none =>
        let done (p : U) (s : SubSt ω U) := k p { s with map := (name :: aliases).foldl (fun m n => put n p m) s.map, deprecated := if deprecated then s.deprecated ++ name :: aliases else s.deprecated }
        match kw.lookup "help" with
        | none => Then (callS (make (kw.filter fun q => q.1 ≠ "help")) { s with pseudo := s.pseudo ++ [] }) R done
        | some h => Then (callS (make (kw.filter fun q => q.1 ≠ "help")) { s with pseudo := s.pseudo ++ [pseudo name aliases h] }) R fun p s => Then (callS (check p (pseudo name aliases h)) s) R fun _ s => done p s) ↔
    (if (s.map.lookup name).isSome then R = (.error (.py "ValueError" (cs "conflicting subparser: " ++ name)), s)
    else Then ((match aliases.find? fun a => (s.map.lookup a).isSome with
      | some a => (raise (.py "ValueError" (cs "conflicting subparser alias: " ++ a)) : SM ω U U)
      | none => addRest make check name aliases deprecated (fill "color" s.color kw)) s) R k)) from by
    dsimp only
    refine ite_iff Iff.rfl ?_
    cases aliases.find? fun a => (s.map.lookup a).isSome with
    | some a => dsimp only; rw [then_raise]
    | none =>
      dsimp only
      unfold addRest fill
      generalize (if isNone (attr kw "color") = true then put "color" s.color kw else kw) = kw
      simp only [then_bind, then_setS]
      cases kw.lookup "help" with
      | none => dsimp only [Option.map, Option.toList]; exact then_congr fun p s => by simp only [then_bind, then_pure, then_setS]
      | some h => dsimp only [Option.map, Option.toList]; exact then_congr fun p s => by simp only [then_bind, then_pure, then_setS]
  unfold AddParserIs addParser
  simp only [then_bind, then_ite, then_pure, then_getS, then_raise]
  exact ite_iff (then_congr fun t s => go _ s) (go _ s)
end
end PyLean.CoreLibs.ArgMod.Build
