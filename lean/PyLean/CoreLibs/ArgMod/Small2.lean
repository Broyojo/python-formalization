import PyLean.CoreLibs.ArgMod.SmallRows

/-! Objects as text, `Namespace`, `FileType`, `_prog_name`, and what the parser prints. Lib/argparse.py, CPython 3.15.2. -/

namespace PyLean.CoreLibs.ArgMod.Small

open PyLean PyLean.CoreLibs.Cli PyLean.CoreLibs.ArgMod
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-! ### Attributes and text -/

section
variable {ω U β : Type} [DecidableEq U] (W : World ω U) (H : Host ω U)

/-- The pairs of the names and their attributes, in the order of the names; the first name without an attribute is an AttributeError. -/
def PickE (names : List String) (g : ∀ U, Attrs U → String → Except (Exc U) (List (String × Val U))) : Prop := ∀ U (o : Attrs U) (cls : String),
  (∀ f : String → Val U, (∀ n ∈ names, o.lookup n = some (f n)) → g U o cls = .ok (names.map fun n => (n, f n))) ∧
  ∀ a n b, names = a ++ n :: b → (∀ x ∈ a, (o.lookup x).isSome) → o.lookup n = none → g U o cls = .error (.py "AttributeError" (cs ("'" ++ cls ++ "' object has no attribute '" ++ n ++ "'")))
theorem pickE (names : List String) : PickE names fun _ o cls => pick o cls names := by
  intro U o cls
  dsimp only
  constructor
  · intro f h
    induction names with
    | nil => rfl
    | cons n l ih => unfold pick; rw [h n (by simp), ih fun x hx => h x (by simp [hx])]; rfl
  · intro a n b h h1 h2
    subst h
    induction a with
    | nil => rw [List.nil_append]; unfold pick; rw [h2]
    | cons x a ih =>
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (h1 x (by simp))
      rw [List.cons_append]; unfold pick; rw [hv, ih fun y hy => h1 y (by simp [hy])]; rfl
/-- The repr of each argument, and then of each keyword value whose name is an identifier, in order, as `name=repr`. The others are one dict at the end, `**{'name': repr, ...}`, if there are any, and their repr comes last: a name that stands twice among
them is there once, at its first place and with its last value. -/
def HolderIs (ident : PStr → Bool) (cls : PStr) (args : List (Val U)) (kwargs : List (PStr × Val U)) (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : PStr → St ω U → Prop) : Prop :=
  EachIs (fun v s R k => Then (reprM W v s) R k) args s R fun a s =>
  EachIs (fun (q : PStr × Val U) s R k => Then (reprM W q.2 s) R fun r s => k (q.1 ++ cs "=" ++ r) s) (kwargs.filter fun q => ident q.1) s R fun b s =>
    let star := dictOf (kwargs.filter fun q => !ident q.1)
    if star = [] then k (cls ++ cs "(" ++ join (cs ", ") (a ++ b) ++ cs ")") s
    else EachIs (fun (q : PStr × Val U) s R k => Then (reprM W q.2 s) R fun r s => k (repr q.1 ++ cs ": " ++ r) s) star s R fun c s =>
      k (cls ++ cs "(" ++ join (cs ", ") (a ++ b ++ [cs "**{" ++ join (cs ", ") c ++ cs "}"]) ++ cs ")") s
theorem holder_iff (ident : PStr → Bool) (cls : PStr) (args : List (Val U)) (kwargs : List (PStr × Val U)) (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : PStr → St ω U → Prop) :
    HolderIs W ident cls args kwargs s R k ↔ Then (holderRepr W ident cls args kwargs s) R k := by
  have e : ∀ (g : PStr → PStr → PStr) (q : PStr × Val U) (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : PStr → St ω U → Prop), (Then (reprM W q.2 s) R fun r s => k (g q.1 r) s) ↔
      Then ((do
        let r ← reprM W q.2
        pure (g q.1 r) : M ω U PStr) s) R k := by intro g q s R k; steps
  unfold HolderIs holderRepr
  steps
  rw [mapX_iff]
  refine then_congr fun a s => ?_
  rw [each_iff (fun q s R k => e (fun n r => n ++ cs "=" ++ r) q s R k)]
  refine then_congr fun b s => ite_iff Iff.rfl ?_
  rw [each_iff (fun q s R k => e (fun n r => repr n ++ cs ": " ++ r) q s R k)]

/-! ### Namespace -/

/-- Two dicts of the same size: the first pair of `a` whose name is not in `b`, or whose value there is another one, ends it with False. The same object is equal without `==`. -/
def ItemsAre (b : NS U) : NS U → St ω U → Out (Exc U) (St ω U) β → (Bool → St ω U → Prop) → Prop
  | [], s, _, k => k true s
  | (n, v) :: l, s, R, k => match b.lookup n with
    | none => k false s
    | some w => Then (eqM W v w s) R fun e s => if e then ItemsAre b l s R k else k false s
theorem items_iff (b : NS U) : ∀ (a : NS U) (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : Bool → St ω U → Prop), ItemsAre W b a s R k ↔ Then (sameItems W b a s) R k
  | [], s, R, k => by unfold ItemsAre sameItems; steps
  | (n, v) :: l, s, R, k => by
    unfold ItemsAre sameItems
    cases b.lookup n with
    | none => dsimp only; steps
    | some w => dsimp only; steps; exact then_congr fun e s => ite_iff (items_iff b l s R k) Iff.rfl
def NsEqIs (a : NS U) (b : Option (NS U)) (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : Option Bool → St ω U → Prop) : Prop := match b with
  | none => k none s
  | some b => if a.length = b.length then ItemsAre W b a s R fun e s => k (some e) s else k (some false) s
theorem nsEq_iff (a : NS U) (b : Option (NS U)) (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : Option Bool → St ω U → Prop) : NsEqIs W a b s R k ↔ Then (nsEq W a b s) R k := by
  unfold NsEqIs nsEq
  cases b with
  | none => dsimp only; steps
  | some b =>
    dsimp only
    by_cases h : a.length = b.length
    · rw [if_pos h, if_neg (not_not_intro h)]; steps; exact items_iff W b a s R _
    · rw [if_neg h, if_pos h]; steps
/-- `Namespace(**kwargs)` has these attributes and no other; `in` asks for the name alone. -/
def NsE (init : ∀ U, NS U → NS U) (has : ∀ U, NS U → PStr → Bool) : Prop := ∀ U, (∀ l : NS U, (l.map (·.1)).Nodup → init U l = l) ∧ ∀ (ns : NS U) k, has U ns k = true ↔ ∃ v, (k, v) ∈ ns
theorem lookup_mem {A : Type} (k : PStr) : ∀ l : List (PStr × A), (l.lookup k).isSome = true ↔ ∃ v, (k, v) ∈ l
  | [] => by simp
  | (a, b) :: l => by
    rw [List.lookup_cons]
    by_cases h : k = a
    · subst h; simp
    · have : (k == a) = false := by simpa using h
      simp only [this, lookup_mem k l, List.mem_cons, Prod.mk.injEq, h, false_and, false_or]
theorem put_new {A : Type} (k : PStr) (v : A) : ∀ l : List (PStr × A), (∀ q ∈ l, q.1 ≠ k) → put k v l = l ++ [(k, v)]
  | [], _ => rfl
  | (a, b) :: l, h => by unfold put; rw [if_neg (h (a, b) (by simp)), put_new k v l fun q hq => h q (by simp [hq])]; rfl
theorem nsE : NsE (fun _ => nsInit) (fun _ => nsHas) := by
  intro U
  refine ⟨fun l h => ?_, fun ns k => lookup_mem k ns⟩
  have : ∀ (l d : NS U), ((d ++ l).map (·.1)).Nodup → l.foldl (fun ns q => put q.1 q.2 ns) d = d ++ l := by
    intro l
    induction l with
    | nil => intro d _; simp
    | cons q l ih =>
      intro d h
      rw [List.foldl_cons, put_new, ih]
      · simp
      · simpa using h
      · intro x hx e
        rw [List.map_append, List.nodup_append] at h
        exact h.2.2 x.1 (List.mem_map.2 ⟨x, hx, rfl⟩) q.1 (by simp) e
  exact this l [] h

/-! ### FileType, `_prog_name`, `__getattr__` -/

/-- One warning, which may raise; then the four attributes. -/
def FileInitIs (m : PStr) (b : Int) (e r : Option PStr) (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : FileTy → St ω U → Prop) : Prop :=
  Then (run (H.warn (cs "FileType is deprecated. Simply open files after parsing arguments.") "PendingDeprecationWarning" 2) s) R fun _ s => k { mode := m, bufsize := b, encoding := e, errors := r } s
/-- `'-'` is `sys.stdin` for a mode with an `r` in it, else `sys.stdout` for one with a `w`, `a` or `x`, and its `buffer` if there is a `b`; else a ValueError. Any other text is opened with the four attributes; an OSError becomes an ArgumentTypeError with the name and its text. -/
def FileCallIs (t : FileTy) (n : PStr) (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : Val U → St ω U → Prop) : Prop :=
  let std (inp : Bool) := Then (run (H.stdio inp) s) R fun f s => if 98 ∈ t.mode then Then (run (H.buffer f) s) R k else k f s
  if n = cs "-" then
    if 114 ∈ t.mode then std true
    else if ∃ c ∈ cs "wax", c ∈ t.mode then std false
    else R = (.error (.py "ValueError" (cs "argument \"-\" with mode " ++ repr t.mode)), s)
  else Tries (run (H.open_ n t.mode t.bufsize t.encoding t.errors) s) k fun e s =>
    if isExc W e "OSError" then Then (run (H.text e) s) R fun x s => R = (.error (.argType (cs "can't open '" ++ n ++ cs "': " ++ x)), s) else R = (.error e, s)
theorem fileInit_iff (m : PStr) (b : Int) (e r : Option PStr) (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : FileTy → St ω U → Prop) : FileInitIs H m b e r s R k ↔ Then (fileInit H m b e r s) R k := by
  unfold FileInitIs fileInit; steps
theorem fileCall_iff (t : FileTy) (n : PStr) (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : Val U → St ω U → Prop) : FileCallIs W H t n s R k ↔ Then (fileCall W H t n s) R k := by
  have hstd : ∀ b, (Then (run (H.stdio b) s) R fun f s => if 98 ∈ t.mode then Then (run (H.buffer f) s) R k else k f s) ↔ Then (std H b (decide (98 ∈ t.mode)) s) R k := by
    intro b; unfold std; steps; simp only [decide_eq_true_eq]
  have hw : (∃ c ∈ cs "wax", c ∈ t.mode) ↔ (119 ∈ t.mode ∨ 97 ∈ t.mode ∨ 120 ∈ t.mode) := by
    have : cs "wax" = [119, 97, 120] := by decide
    rw [this]; simp
  unfold FileCallIs fileCall
  dsimp only
  steps
  refine ite_iff (ite_iff (hstd true) ?_) ?_
  · simp only [hw]; exact ite_iff (hstd false) (then_raise _ s R k).symm
  · rw [then_try]
    refine tries_congr (fun _ _ => Iff.rfl) fun e s => ?_
    by_cases h : isExc W e "OSError" = true
    · simp only [h, ite_true]; steps
    · simp only [h, ite_false, Bool.false_eq_true]
/-- The name that is given; else, with `sys.argv[0]`: its last part, if `__main__` has no spec, or its spec has another name and another origin than `sys.argv[0]`. Else the last part of `sys.executable`, and ` -m ` with the name of the module without `.__main__` at its
end, or, for a directory or an archive, whose spec is called `__main__`, the whole `sys.argv[0]`. -/
def ProgIs (prog : Option PStr) (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : PStr → St ω U → Prop) : Prop := match prog with
  | some p => k p s
  | none => Then (run H.argv0 s) R fun a s => Then (run H.spec s) R fun sp s => match sp with
    | none => k (H.base a) s
    | some (name, origin) =>
      if name = cs "__main__" then Then (run H.executable s) R fun py s => k (H.base py ++ cs " " ++ a) s
      else if origin = some a then Then (run H.executable s) R fun py s => k (H.base py ++ cs " -m " ++ noMain name) s
      else k (H.base a) s
theorem prog_iff (prog : Option PStr) (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : PStr → St ω U → Prop) : ProgIs H prog s R k ↔ Then (progName H prog s) R k := by
  unfold ProgIs progName
  cases prog with
  | some p => dsimp only; steps
  | none =>
    dsimp only; steps
    refine then_congr fun a s => then_congr fun sp s => ?_
    rcases sp with _ | ⟨name, origin⟩
    · dsimp only; steps
    · dsimp only
      by_cases h1 : name = cs "__main__"
      · subst h1; simp only [ne_eq, not_true_eq_false, false_and, ite_true, ite_false]; steps
      · by_cases h2 : origin = some a
        · simp only [h1, h2, ne_eq, not_false_eq_true, not_true_eq_false, and_false, ite_true, ite_false]; steps
        · simp only [h1, h2, ne_eq, not_false_eq_true, and_self, ite_true, ite_false]; steps
def ModuleIs (n : PStr) (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : Val U → St ω U → Prop) : Prop :=
  if n = cs "__version__" then Then (run (H.warn (cs "'__version__' is deprecated and slated for removal in Python 3.20") "DeprecationWarning" 3) s) R fun _ s => k (.str (cs "1.1")) s
  else R = (.error (.py "AttributeError" (cs "module 'argparse' has no attribute " ++ repr n)), s)
theorem module_iff (n : PStr) (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : Val U → St ω U → Prop) : ModuleIs H n s R k ↔ Then (moduleAttr H n s) R k := by
  unfold ModuleIs moduleAttr; steps
end
/-- `s` without `.__main__` at its end. -/
theorem noMain_spec (s : PStr) : (∀ t, s = t ++ cs ".__main__" → noMain s = t) ∧ ((∀ t, s ≠ t ++ cs ".__main__") → noMain s = s) := by
  unfold noMain
  constructor
  · rintro t rfl
    rw [if_pos (by rw [List.isSuffixOf_iff_suffix]; exact ⟨t, rfl⟩)]
    have : (cs ".__main__").length = 9 := by decide
    rw [List.length_append, this]; simp
  · intro h
    rw [if_neg]
    intro g; rw [List.isSuffixOf_iff_suffix] at g
    obtain ⟨t, ht⟩ := g; exact h t ht.symm

/-! ### What the parser prints -/

structure Theme where
  error : PStr := []
  warning : PStr := []
  message : PStr := []
  reset : PStr := []
/-- The terminal and the formatter class. -/
structure Term (ω U : Type) where
  /-- `sys.stdout`, `sys.stderr`; `bool(file)`; `file.write(text)`. -/
  stdout : Op ω U (Val U)
  stderr : Op ω U (Val U)
  truth : Val U → Op ω U Bool
  write : Val U → PStr → Op ω U Unit
  /-- `_colorize.can_colorize(file=file)`; `_colorize.get_theme(force_color=True).argparse`. -/
  can : Val U → Op ω U Bool
  theme : Op ω U Theme
  /-- `formatter_class(prog=prog)` and the methods of what it gives; the actions are those with these numbers, and the usage has those of the parser. -/
  new : PStr → Op ω U (Val U)
  setColor : Val U → Bool → Option (Val U) → Op ω U Unit
  addUsage : Val U → Val U → Op ω U Unit
  addText : Val U → Val U → Op ω U Unit
  start : Val U → Val U → Op ω U Unit
  addArguments : Val U → List Nat → Op ω U Unit
  stop : Val U → Op ω U Unit
  format : Val U → Op ω U PStr
structure Printer (U : Type) where
  prog : PStr := cs "p"
  color : Bool := true
  usage : Val U := .none
  description : Val U := .none
  epilog : Val U := .none
  /-- `_action_groups`: the title, the description and the actions. -/
  groups : List (Val U × Val U × List Nat) := []
section
variable {ω U β : Type} [DecidableEq U] (W : World ω U) (E : Term ω U) (P : Printer U)
/-- `_print_message`, :2918-2924. -/
def printMessage (t : PStr) (file : Val U) : M ω U Unit :=
  if t = [] then pure ()
  else do
    let b ← (match file with | .none => pure false | f => run (E.truth f))
    let f ← (if b then pure file else run E.stderr)
    tryX (run (E.write f t)) fun e => if isExc W e "AttributeError" ∨ isExc W e "OSError" then some (pure ()) else none
/-- `_get_theme`, :2926-2931, and the attributes of `_ColorlessTheme`, :163-168. -/
def getTheme (file : Val U) : M ω U Theme :=
  if P.color then do
    if ← run (E.can file) then run E.theme else pure {}
  else pure {}
/-- `_ColorlessTheme.__getattr__`. -/
def colorless (n : PStr) : Except (Exc U) PStr := if n.head? = some 95 then .error (.py "AttributeError" n) else .ok []
/-- `_get_formatter`, :2874-2877. -/
def getFormatter (file : Val U) : M ω U (Val U) := do
  let f ← run (E.new P.prog)
  run (E.setColor f P.color (some file))
  pure f
/-- `_get_validation_formatter`, :2879-2888: the formatter, and `_cached_formatter` after it. -/
def validation (cached : Option (Val U)) : M ω U (Val U × Option (Val U)) := match cached with
  | some f => pure (f, some f)
  | none => do
    let f ← run (E.new P.prog)
    run (E.setColor f false none)
    pure (f, some f)
def given (f : Option (Val U)) : M ω U (Val U) := match f with | some f => pure f | none => getFormatter E P .none
/-- `format_usage`, :2843-2848. -/
def formatUsage (f : Option (Val U)) : M ω U PStr := do
  let f ← given E P f
  run (E.addUsage f P.usage)
  run (E.format f)
def section_ (f : Val U) (g : Val U × Val U × List Nat) : M ω U Unit := do
  run (E.start f g.1)
  run (E.addText f g.2.1)
  run (E.addArguments f g.2.2)
  run (E.stop f)
/-- `format_help`, :2850-2872. -/
def formatHelp (f : Option (Val U)) : M ω U PStr := do
  let f ← given E P f
  run (E.addUsage f P.usage)
  run (E.addText f P.description)
  eachX (section_ E f) P.groups
  run (E.addText f P.epilog)
  run (E.format f)
/-- `print_usage` and `print_help`, :2894-2916. -/
def printWith (fmt : Option (Val U) → M ω U PStr) (file : Val U) : M ω U Unit := do
  let file ← (match file with | .none => run E.stdout | f => pure f)
  let f ← getFormatter E P file
  let t ← tryX (fmt (some f)) fun e => if isExc W e "TypeError" then some (fmt none) else none
  printMessage W E t file
def printUsage := printWith W E P (formatUsage E P)
def printHelp := printWith W E P (formatHelp E P)
/-- `exit`, :2937-2940. -/
def exit (status : Int) (t : PStr) : M ω U Unit := do
  if t = [] then pure () else do
    let f ← run E.stderr
    printMessage W E t f
  raise (.exit status)
/-- The line of `error` and `_warning`. -/
def line (kind color : PStr) (th : Theme) (t : PStr) : PStr := P.prog ++ cs ": " ++ color ++ kind ++ cs ":" ++ th.reset ++ cs " " ++ th.message ++ t ++ th.reset ++ cs "\n"
/-- `error`, :2942-2958. -/
def errorM (t : PStr) : M ω U Unit := do
  let f ← run E.stderr
  printUsage W E P f
  let f ← run E.stderr
  let th ← getTheme E P f
  exit W E 2 (line P (cs "error") th.error th t)
/-- `_warning`, :2960-2966. -/
def warningM (t : PStr) : M ω U Unit := do
  let f ← run E.stderr
  let th ← getTheme E P f
  let f ← run E.stderr
  printMessage W E (line P (cs "warning") th.warning th t) f

/-- An empty text is not written, and nothing is called. Else it is written, once, to the file, or to `sys.stderr` if the file is None or counts as false; an AttributeError or OSError of `write` is dropped, any other exception passes. -/
def MessageIs (t : PStr) (file : Val U) (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : St ω U → Prop) : Prop :=
  let put (f : Val U) (s : St ω U) := Tries (run (E.write f t) s) (fun _ s => k s) fun e s => if isExc W e "AttributeError" ∨ isExc W e "OSError" then k s else R = (.error e, s)
  if t = [] then k s else match file with
    | .none => Then (run E.stderr s) R put
    | f => Then (run (E.truth f) s) R fun b s => if b then put f s else Then (run E.stderr s) R put
theorem message_iff (t : PStr) (file : Val U) (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : St ω U → Prop) : MessageIs W E t file s R k ↔ Then (printMessage W E t file s) R fun _ s => k s := by
  have hp : ∀ (f : Val U) (s : St ω U), (Tries (run (E.write f t) s) (fun _ s => k s) fun e s => if isExc W e "AttributeError" ∨ isExc W e "OSError" then k s else R = (.error e, s)) ↔
      Then (tryX (run (E.write f t)) (fun e => if isExc W e "AttributeError" ∨ isExc W e "OSError" then some (pure ()) else none) s) R fun _ s => k s := by
    intro f s; rw [then_try]
    refine tries_congr (fun _ _ => Iff.rfl) fun e s => ?_
    by_cases h : isExc W e "AttributeError" = true ∨ isExc W e "OSError" = true
    · simp only [if_pos h]; steps
    · simp only [if_neg h]
  unfold MessageIs printMessage
  dsimp only
  by_cases h : t = []
  · rw [if_pos h, if_pos h]; steps
  · rw [if_neg h, if_neg h]
    cases file with
    | none => dsimp only; steps; simp only [Bool.false_eq_true, ite_false]; exact then_congr hp
    | _ =>
      dsimp only; steps
      refine then_congr fun b s => ?_
      cases b with
      | true => simp only [ite_true]; exact hp _ s
      | false => simp only [Bool.false_eq_true, ite_false]; exact then_congr hp
/-- The theme of `_colorize`, if the parser has colour and the file can show it; else all texts are empty. Without colour nothing is asked. -/
def ThemeIs (file : Val U) (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : Theme → St ω U → Prop) : Prop :=
  if P.color then Then (run (E.can file) s) R fun b s => if b then Then (run E.theme s) R k else k ⟨[], [], [], []⟩ s else k ⟨[], [], [], []⟩ s
theorem theme_iff (file : Val U) (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : Theme → St ω U → Prop) : ThemeIs E P file s R k ↔ Then (getTheme E P file s) R k := by
  unfold ThemeIs getTheme; steps
def FormatterIs (file : Val U) (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : Val U → St ω U → Prop) : Prop :=
  Then (run (E.new P.prog) s) R fun f s => Then (run (E.setColor f P.color (some file)) s) R fun _ s => k f s
theorem formatter_iff (file : Val U) (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : Val U → St ω U → Prop) : FormatterIs E P file s R k ↔ Then (getFormatter E P file s) R k := by
  unfold FormatterIs getFormatter; steps
/-- The formatter is made once, without colour, and kept if both calls succeed. -/
def ValidationIs (cached : Option (Val U)) (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : Val U × Option (Val U) → St ω U → Prop) : Prop := match cached with
  | some f => k (f, cached) s
  | none => Then (run (E.new P.prog) s) R fun f s => Then (run (E.setColor f false none) s) R fun _ s => k (f, some f) s
theorem validation_iff (cached : Option (Val U)) (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : Val U × Option (Val U) → St ω U → Prop) : ValidationIs E P cached s R k ↔ Then (validation E P cached s) R k := by
  unfold ValidationIs validation; cases cached <;> dsimp only <;> steps
def GivenIs (f : Option (Val U)) (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : Val U → St ω U → Prop) : Prop := match f with
  | some f => k f s
  | none => FormatterIs E P .none s R k
theorem given_iff (f : Option (Val U)) (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : Val U → St ω U → Prop) : GivenIs E P f s R k ↔ Then (given E P f s) R k := by
  unfold GivenIs given; cases f with
  | some f => dsimp only; steps
  | none => exact formatter_iff E P .none s R k
def UsageIs (f : Option (Val U)) (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : PStr → St ω U → Prop) : Prop :=
  GivenIs E P f s R fun f s => Then (run (E.addUsage f P.usage) s) R fun _ s => Then (run (E.format f) s) R k
theorem usage_iff (f : Option (Val U)) (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : PStr → St ω U → Prop) : UsageIs E P f s R k ↔ Then (formatUsage E P f s) R k := by
  unfold UsageIs formatUsage; steps; rw [given_iff]
/-- The usage, the description, one section for each group in order, the epilog; then the text of the formatter. -/
def HelpIs (f : Option (Val U)) (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : PStr → St ω U → Prop) : Prop :=
  GivenIs E P f s R fun f s => Then (run (E.addUsage f P.usage) s) R fun _ s => Then (run (E.addText f P.description) s) R fun _ s =>
    EachIs (fun (g : Val U × Val U × List Nat) s R k => Then (run (E.start f g.1) s) R fun _ s => Then (run (E.addText f g.2.1) s) R fun _ s => Then (run (E.addArguments f g.2.2) s) R fun _ s =>
      Then (run (E.stop f) s) R fun _ s => k () s) P.groups s R fun _ s => Then (run (E.addText f P.epilog) s) R fun _ s => Then (run (E.format f) s) R k
theorem help_iff (f : Option (Val U)) (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : PStr → St ω U → Prop) : HelpIs E P f s R k ↔ Then (formatHelp E P f s) R k := by
  unfold HelpIs formatHelp; steps; rw [given_iff]
  refine then_congr fun f s => then_congr fun _ s => then_congr fun _ s => ?_
  exact eachX_iff (m := section_ E f) (f := fun g s R k => Then (run (E.start f g.1) s) R fun _ s => Then (run (E.addText f g.2.1) s) R fun _ s => Then (run (E.addArguments f g.2.2) s) R fun _ s =>
      Then (run (E.stop f) s) R fun _ s => k s) (fun g s R k => by unfold section_; steps) P.groups s R fun s => Then (run (E.addText f P.epilog) s) R fun _ s => Then (run (E.format f) s) R k
/-- `sys.stdout` for None; the formatter for this file makes the text; if that is a TypeError, a new one for no file makes it, from the beginning; and the text is printed to the file. -/
def PrintIs (fmt : Option (Val U) → St ω U → Out (Exc U) (St ω U) β → (PStr → St ω U → Prop) → Prop) (run1 : Option (Val U) → M ω U PStr) (file : Val U) (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : St ω U → Prop) : Prop :=
  let go (file : Val U) (s : St ω U) := FormatterIs E P file s R fun f s => Tries (run1 (some f) s) (fun t s => MessageIs W E t file s R k) fun e s =>
    if isExc W e "TypeError" then fmt none s R fun t s => MessageIs W E t file s R k else R = (.error e, s)
  match file with
  | .none => Then (run E.stdout s) R go
  | f => go f s
theorem print_iff (fmt : Option (Val U) → St ω U → Out (Exc U) (St ω U) β → (PStr → St ω U → Prop) → Prop) (m : Option (Val U) → M ω U PStr) (h : ∀ f s R k, fmt f s R k ↔ Then (m f s) R k)
    (file : Val U) (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : St ω U → Prop) : PrintIs W E P fmt m file s R k ↔ Then (printWith W E P m file s) R fun _ s => k s := by
  have go : ∀ (file : Val U) (s : St ω U), (FormatterIs E P file s R fun f s => Tries (m (some f) s) (fun t s => MessageIs W E t file s R k) fun e s =>
      if isExc W e "TypeError" then fmt none s R fun t s => MessageIs W E t file s R k else R = (.error e, s)) ↔
      Then (getFormatter E P file s) R fun f s => Then (tryX (m (some f)) (fun e => if isExc W e "TypeError" then some (m none) else none) s) R fun t s => Then (printMessage W E t file s) R fun _ s => k s := by
    intro file s
    rw [formatter_iff]
    refine then_congr fun f s => ?_
    rw [then_try]
    refine tries_congr (fun t s => message_iff W E t file s R k) fun e s => ?_
    by_cases g : isExc W e "TypeError" = true
    · simp only [g, ite_true]; rw [h]; exact then_congr fun t s => message_iff W E t file s R k
    · simp only [g, ite_false, Bool.false_eq_true]
  unfold PrintIs printWith
  cases file with
  | none => dsimp only; steps; exact then_congr go
  | _ => dsimp only; steps; exact go _ s
/-- The text is printed to `sys.stderr`, if there is one; then always SystemExit with the status. -/
def ExitIs (status : Int) (t : PStr) (s : St ω U) (R : Out (Exc U) (St ω U) β) : Prop :=
  if t = [] then R = (.error (.exit status), s) else Then (run E.stderr s) R fun f s => MessageIs W E t f s R fun s => R = (.error (.exit status), s)
theorem exit_iff (status : Int) (t : PStr) (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : Unit → St ω U → Prop) : ExitIs W E status t s R ↔ Then (exit W E status t s) R k := by
  unfold ExitIs exit; steps
  refine ite_iff Iff.rfl (then_congr fun f s => ?_)
  rw [message_iff]
/-- The usage goes to `sys.stderr`; then the theme for `sys.stderr` as it is then; and `exit(2, line)`. So it never comes back. -/
def ErrorMIs (t : PStr) (s : St ω U) (R : Out (Exc U) (St ω U) β) : Prop :=
  Then (run E.stderr s) R fun f s => PrintIs W E P (UsageIs E P) (formatUsage E P) f s R fun s => Then (run E.stderr s) R fun f s => ThemeIs E P f s R fun th s =>
    ExitIs W E 2 (P.prog ++ cs ": " ++ th.error ++ cs "error" ++ cs ":" ++ th.reset ++ cs " " ++ th.message ++ t ++ th.reset ++ cs "\n") s R
theorem errorM_iff (t : PStr) (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : Unit → St ω U → Prop) : ErrorMIs W E P t s R ↔ Then (errorM W E P t s) R k := by
  unfold ErrorMIs errorM; steps
  refine then_congr fun f s => ?_
  rw [print_iff W E P _ _ (usage_iff E P)]
  refine then_congr fun _ s => then_congr fun f s => ?_
  rw [theme_iff]
  exact then_congr fun th s => exit_iff W E 2 _ s R k
/-- The line goes to `sys.stderr`, without the usage. -/
def WarningIs (t : PStr) (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : St ω U → Prop) : Prop :=
  Then (run E.stderr s) R fun f s => ThemeIs E P f s R fun th s => Then (run E.stderr s) R fun f s =>
    MessageIs W E (P.prog ++ cs ": " ++ th.warning ++ cs "warning" ++ cs ":" ++ th.reset ++ cs " " ++ th.message ++ t ++ th.reset ++ cs "\n") f s R k
theorem warning_iff (t : PStr) (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : St ω U → Prop) : WarningIs W E P t s R k ↔ Then (warningM W E P t s) R fun _ s => k s := by
  unfold WarningIs warningM; steps
  refine then_congr fun f s => ?_
  rw [theme_iff]
  refine then_congr fun th s => then_congr fun f s => ?_
  exact message_iff W E _ f s R k
end
end PyLean.CoreLibs.ArgMod.Small
