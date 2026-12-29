import PyLean.TextLibs.Dt.Cases

/-! Lib/doctest.py: script_from_examples, testsource, debug_src, debug_script, debug, _TestClass and _test (:2720-2994), with their laws. The frame is that of Pdb/Out.lean. -/

namespace PyLean.TextLibs.Pdb.Out.Dt

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-! ### script_from_examples (:2720-2800) -/
def itemLines : Item → List T
  | .example src want _ _ _ _ => src.dropLast :: if want = [] then [] else cs "# Expected:" :: (splitC 10 want).dropLast.map (cs "## " ++ ·)
  | .text t => (splitC 10 t).dropLast.map commentLine
/-- Lines that are only # are taken off at both ends. -/
def bare (l : T) : Bool := decide (l = cs "#")
def trimBare (l : List T) : List T := ((l.reverse.dropWhile bare).reverse).dropWhile bare
def scriptFrom (flags : Flags) (s : V) : M V := match s with
  | .str t => do return .str (joinC 10 (trimBare ((← parse flags t (st "<string>")).flatMap itemLines)) ++ [10])
  | v => if plain v = true then raise (noAttrOf v "expandtabs") else raise badShape
/-- The two lists have the same length, and R holds place by place. -/
def Both {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | [], [] => True
  | a :: l, b :: r => R a b ∧ Both R l r
  | _, _ => False
/-- `# ` and the line without the white space at its end; only # when nothing is left -/
def Commented (l r : T) : Prop := ∃ x, Stripped l x ∧ (x = [] → r = cs "#") ∧ (x ≠ [] → r = cs "# " ++ x)
/-- The lines of one piece: the source without its last character, and the want, each line behind `## `; a text becomes comments. What stands behind the last line end is not written. -/
def ItemLines : Item → List T → Prop
  | .example src want _ _ _ _, r => (want = [] → r = [src.dropLast]) ∧ (want ≠ [] → ∀ ls, Parts 10 want ls → r = src.dropLast :: cs "# Expected:" :: ls.dropLast.map (cs "## " ++ ·))
  | .text t, r => ∀ ls, Parts 10 t ls → Both Commented ls.dropLast r
/-- r is l without the lines # at the two ends. -/
def TrimmedOf (l r : List T) : Prop := ∃ a b, l = a ++ r ++ b ∧ (∀ x ∈ a, x = cs "#") ∧ (∀ x ∈ b, x = cs "#") ∧ r.head? ≠ some (cs "#") ∧ r.getLast? ≠ some (cs "#")
def ScriptAt (flags : Flags) (s0 : V) (w : World) (s : S) (y : R V) : Prop :=
  (∀ t, s0 = .str t → Step (ParseAt flags t (.str (cs "<string>")) w s) y fun items s => ∀ parts, Both ItemLines items parts → ∀ r, TrimmedOf parts.flatten r → y = (.ok (.str (joinC 10 r ++ [10])), s)) ∧
  ((∀ t, s0 ≠ .str t) → (plain s0 = true → y = (.error (noAttrOf s0 "expandtabs"), s)) ∧ (¬plain s0 = true → y = (.error badShape, s)))
theorem both_map {α β : Type} {R : α → β → Prop} {f : α → β} (h : ∀ a b, R a b ↔ b = f a) : ∀ l r, Both R l r ↔ r = l.map f
  | [], [] => by simp [Both]
  | [], _ :: _ => by simp [Both]
  | _ :: _, [] => by simp [Both]
  | a :: l, b :: r => by simp only [Both, h, both_map h l r, List.map_cons, List.cons.injEq]
theorem stripped_iff {l x} : Stripped l x ↔ x = Pdb.rstrip l := by
  constructor
  · rintro ⟨b, rfl, h1, h2⟩
    obtain ⟨b', e1, k1, k2⟩ := rstrip_stripped (x ++ b)
    have key : ∀ (u v p q : T), u ++ p = v ++ q → (∀ c ∈ p, UnicodeObj.isSpace c = true) → (∀ c, v.getLast? = some c → UnicodeObj.isSpace c = false) → v.length ≤ u.length := fun u v p q e hp hv => by
      apply Classical.byContradiction; intro n
      have n : u.length < v.length := by omega
      obtain ⟨z, rfl⟩ : u <+: v := List.prefix_of_prefix_length_le ⟨p, e⟩ ⟨q, rfl⟩ (by omega)
      have hz : z ≠ [] := by rintro rfl; simp at n
      have : p = z ++ q := by rw [List.append_assoc] at e; exact List.append_cancel_left e
      have hl := hv (z.getLast hz) (by rw [List.getLast?_append, List.getLast?_eq_some_getLast hz]; rfl)
      rw [hp _ (by rw [this]; exact List.mem_append_left _ (List.getLast_mem hz))] at hl; cases hl
    have l1 := key x _ b b' e1 h1 k2
    have l2 := key _ x b' b e1.symm k1 h2
    exact (List.append_inj e1 (by omega)).1
  · rintro rfl; exact rstrip_stripped l
theorem commented_iff {l r} : Commented l r ↔ r = commentLine l := by
  constructor
  · rintro ⟨x, h, h3, h4⟩
    have e := stripped_iff.1 h; subst e
    unfold commentLine
    by_cases q : Pdb.rstrip l = []
    · simp [q, h3 q]
    · simp [q, h4 q]
  · rintro rfl; exact ⟨_, rstrip_stripped l, fun h => by unfold commentLine; simp [h], fun h => by unfold commentLine; simp [h]⟩
theorem itemLines_iff : ∀ {i r}, ItemLines i r ↔ r = itemLines i
  | .example src want _ _ _ _, r => by
    unfold ItemLines itemLines; simp only [the_iff fun _ => parts_iff]
    by_cases h : want = [] <;> simp [h]
  | .text t, r => by unfold ItemLines itemLines; simp only [the_iff fun _ => parts_iff]; exact both_map (R := Commented) (f := commentLine) (fun _ _ => commented_iff) _ _
theorem dropWhile_all {α : Type} {p : α → Bool} : ∀ {a r : List α}, (∀ x ∈ a, p x = true) → (∀ x, r.head? = some x → p x = false) → (a ++ r).dropWhile p = r
  | [], [], _, _ => rfl
  | [], x :: r, _, h => by simp [List.dropWhile_cons, h x rfl]
  | x :: a, r, h1, h2 => by rw [List.cons_append, List.dropWhile_cons, if_pos (h1 x List.mem_cons_self)]; exact dropWhile_all (fun y hy => h1 y (List.mem_cons_of_mem _ hy)) h2
theorem takeWhile_bare : ∀ {l : List T}, ∀ x ∈ l.takeWhile bare, x = cs "#"
  | [], x, h => by cases h
  | a :: l, x, h => by
    rw [List.takeWhile_cons] at h
    by_cases q : bare a = true
    · rw [if_pos q] at h
      rcases List.mem_cons.1 h with rfl | h
      · exact of_decide_eq_true q
      · exact takeWhile_bare x h
    · rw [if_neg q] at h; cases h
theorem trimmedOf_iff {l r} : TrimmedOf l r ↔ r = trimBare l := by
  have hd : ∀ {m : List T}, (∀ x, m.head? = some x → bare x = false) ↔ m.head? ≠ some (cs "#") := fun {m} => by
    constructor
    · intro h q; have := h _ q; revert this; decide
    · intro h x q; unfold bare; rw [decide_eq_false_iff_not]; rintro rfl; exact h q
  have nh : ∀ m : List T, (m.dropWhile bare).head? ≠ some (cs "#") := fun m => hd.1 fun x hx => by
    have := List.head?_dropWhile_not (p := bare) (l := m); rw [hx] at this; simpa using this
  constructor
  · rintro ⟨a, b, rfl, ha, hb, h1, h2⟩
    have ba : ∀ {m : List T}, (∀ x ∈ m, x = cs "#") → ∀ x ∈ m, bare x = true := fun h x hx => by unfold bare; exact decide_eq_true (h x hx)
    unfold trimBare
    by_cases q : r = []
    · subst q
      rw [List.append_nil, ← List.append_nil (a ++ b).reverse, dropWhile_all (r := []) (fun x hx => (List.mem_append.1 (List.mem_reverse.1 hx)).elim (ba ha x) (ba hb x)) (by simp)]; rfl
    · rw [List.reverse_append, dropWhile_all (fun x hx => ba hb x (List.mem_reverse.1 hx)), List.reverse_reverse, dropWhile_all (ba ha) (hd.2 h1)]
      refine hd.2 ?_
      rw [List.head?_reverse, List.getLast?_append, List.getLast?_eq_some_getLast q]; rw [List.getLast?_eq_some_getLast q] at h2; exact h2
  · rintro rfl
    unfold trimBare
    refine ⟨((l.reverse.dropWhile bare).reverse).takeWhile bare, (l.reverse.takeWhile bare).reverse, ?_, takeWhile_bare, fun x hx => takeWhile_bare x (List.mem_reverse.1 hx), nh _, ?_⟩
    · rw [List.takeWhile_append_dropWhile, ← List.reverse_append, List.takeWhile_append_dropWhile, List.reverse_reverse]
    · intro h
      have nl : (l.reverse.dropWhile bare).reverse.getLast? ≠ some (cs "#") := by rw [List.getLast?_reverse]; exact nh _
      apply nl
      conv => lhs; rw [← List.takeWhile_append_dropWhile (p := bare) (l := (l.reverse.dropWhile bare).reverse)]
      rw [List.getLast?_append, h]; rfl
theorem script_iff {f a w s y} : ScriptAt f a w s y ↔ y = scriptFrom f a w s := by
  by_cases q : ∃ t, a = .str t
  · obtain ⟨t, rfl⟩ := q
    have e : (Step (ParseAt f t (.str (cs "<string>")) w s) y fun items s => ∀ parts, Both ItemLines items parts → ∀ r, TrimmedOf parts.flatten r → y = (.ok (.str (joinC 10 r ++ [10])), s)) ↔ y = scriptFrom f (.str t) w s := by
      unfold scriptFrom; simp only [bind_run]
      refine step_iff (fun _ => parse_iff) fun items s => ?_
      simp only [the_iff fun _ => trimmedOf_iff, List.flatMap_def]
      exact the_iff (P := fun p => Both ItemLines items p) fun _ => both_map (R := ItemLines) (f := itemLines) (fun _ _ => itemLines_iff) _ _
    rw [← e]; exact ⟨fun l => l.1 t rfl, fun l => ⟨fun _ p => (by cases p; exact l), fun n => absurd rfl (n t)⟩⟩
  · have n : ∀ t, a ≠ .str t := fun t p => q ⟨t, p⟩
    have e : scriptFrom f a = if plain a = true then raise (noAttrOf a "expandtabs") else raise badShape := by cases a <;> first | exact absurd rfl (n _) | rfl
    rw [e, ite_run, ← if_iff Iff.rfl Iff.rfl]; exact ⟨fun l => l.2 n, fun l => ⟨fun t p => absurd p (n t), fun _ => l⟩⟩

/-! ### testsource, debug_src, debug_script, debug (:2802-2852) -/
/-- `[t for t in tests if t.name == name]` -/
def withName (name : V) : List V → M (List V)
  | [] => return []
  | t :: l => do
    let b ← eqM (← readA t "name") name
    let r ← withName name l
    return if b.truth = true then t :: r else r
def testSource (module name : V) : M V := do
  let module ← call "_normalize_module" [module]
  let tests ← listM (← call "find" [← call "DocTestFinder", module])
  match ← withName name tests with
  | [] => do raiseV (← call "ValueError" [name, st "not found in tests"])
  | t :: _ => do call "script_from_examples" [← readA t "docstring"]
def debugSrc (src pm globs : V) : M V := do
  let t ← call "script_from_examples" [src]
  let _ ← call "debug_script" [t, pm, globs]
  return .none
def debugSrcA (src : V) (pm globs : Option V) : M V := debugSrc src (dflt pm (.bool false)) (dflt globs .none)
/-- The traceback of an exception, as a value -/
def tbOf (e : X) : V := V.list [.meth (cs "traceback"), excObj e]
def newPdb : M V := call "pdb.Pdb" [] [(cs "nosigint", .bool true)]
def debugScript (src pm globs : V) : M V := do
  let g ← (if globs.truth = true then call "copy" [globs] else return .dict .nil)
  if pm.truth = true then
    tryX (do let _ ← call "exec" [src, g, g]; return .none) ["BaseException"] fun e => do
      let _ ← call "print" [excObj e]
      let p ← newPdb
      let _ ← call "reset" [p]
      let _ ← call "interaction" [p, .none, tbOf e]
      return .none
  else
    let p ← newPdb
    let t ← pctR src
    let _ ← call "run" [p, .str (cs "exec(" ++ (t ++ cs ")")), g, g]
    return .none
def debugScriptA (src : V) (pm globs : Option V) : M V := debugScript src (dflt pm (.bool false)) (dflt globs .none)
def debugOne (module name pm : V) : M V := do
  let module ← call "_normalize_module" [module]
  let t ← call "testsource" [module, name]
  let _ ← call "debug_script" [t, pm, ← readP module "__dict__"]
  return .none
def debugOneA (module name : V) (pm : Option V) : M V := debugOne module name (dflt pm (.bool false))

/-- K holds of the tests whose name is equal to name, in their order; all are asked. -/
def Named {β : Type} (name : V) (w : World) (y : R β) : List V → S → (List V → S → Prop) → Prop
  | [], s, K => K [] s
  | t :: l, s, K => Read t "name" w s y fun n s => Compared n name w s y fun b s => Named name w y l s fun r s => (b.truth = true → K (t :: r) s) ∧ (¬b.truth = true → K r s)
theorem namedAll_iff {β : Type} {name w} {y : R β} : ∀ l s {K : List V → S → Prop} {k : List V → S → R β}, (∀ r s, K r s ↔ y = k r s) → (Named name w y l s K ↔ y = Then (withName name l w s) k)
  | [], _, _, _, h => h _ _
  | t :: l, s, K, k, h => by
    unfold Named withName; simp only [bind_run, then_then, pure_run, then_ok]
    refine read_iff fun _ _ => compared_iff fun b _ => namedAll_iff l _ fun r s => ?_
    by_cases q : b.truth = true <;> simp [q, h]
def TestSourceAt (module name : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "_normalize_module" [module] s) y fun module s => On (w.ask "DocTestFinder" [] s) y fun finder s => On (w.ask "find" [finder, module] s) y fun l s => IsList l s y fun l =>
  Named name w y l s fun found s => (found = [] → On (w.ask "ValueError" [name, .str (cs "not found in tests")] s) y fun v s => Raised v s y) ∧ ∀ t r, found = t :: r → Read t "docstring" w s y fun d s => y = w.ask "script_from_examples" [d] s
theorem testSource_iff {a b w s y} : TestSourceAt a b w s y ↔ y = testSource a b w s := by
  unfold testSource; simp only [bind_run, ask_run, then_then]
  refine on_iff fun _ _ => on_iff fun _ _ => on_iff fun _ _ => isList_iff fun _ => namedAll_iff _ _ fun r s => ?_
  cases r with
  | nil => exact ⟨fun l => (on_iff fun _ _ => raised_v).1 (l.1 rfl), fun l => ⟨fun _ => (on_iff fun _ _ => raised_v).2 l, fun _ _ q => by cases q⟩⟩
  | cons t r => exact ⟨fun l => (read_iff fun _ _ => Iff.rfl).1 (l.2 t r rfl), fun l => ⟨fun q => (by cases q), fun _ _ q => by cases q; exact (read_iff fun _ _ => Iff.rfl).2 l⟩⟩
def DebugSrcAt (src pm globs : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "script_from_examples" [src] s) y fun t s => On (w.ask "debug_script" [t, pm, globs] s) y fun _ s => y = (.ok .none, s)
theorem debugSrc_iff {a b c w s y} : DebugSrcAt a b c w s y ↔ y = debugSrc a b c w s := by unfold debugSrc; simp only [bind_run, ask_run]; exact on_iff fun _ _ => on_iff fun _ _ => Iff.rfl
/-- With pm the text is run, and whatever is raised is printed and looked at by a debugger, with its traceback; without pm the debugger runs exec of the text. The globals are a copy, or a new dict for false ones, and stand for the locals too. -/
def DebugScriptAt (src pm globs : V) (w : World) (s : S) (y : R V) : Prop := Step (Choice (globs.truth = true) (w.ask "copy" [globs] s) (.ok (.dict .nil), s)) y fun g s =>
  (pm.truth = true → Tried (fun x : R V => On (w.ask "exec" [src, g, g] s) x fun _ s => x = (.ok .none, s)) ["BaseException"] y (fun e s => On (w.ask "print" [excObj e] s) y fun _ s => On (w.ask "pdb.Pdb" [] s [(cs "nosigint", .bool true)]) y fun p s =>
    On (w.ask "reset" [p] s) y fun _ s => On (w.ask "interaction" [p, .none, V.list [.meth (cs "traceback"), excObj e]] s) y fun _ s => y = (.ok .none, s)) fun v s => y = (.ok v, s)) ∧
  (¬pm.truth = true → On (w.ask "pdb.Pdb" [] s [(cs "nosigint", .bool true)]) y fun p s => PctR src w s y fun t s => On (w.ask "run" [p, .str (cs "exec(" ++ (t ++ cs ")")), g, g] s) y fun _ s => y = (.ok .none, s))
theorem try_else {α : Type} (m : M α) (c h) (w s) : tryX m c h w s = Else (m w s) c (fun e s => h e w s) fun a s => (.ok a, s) := by
  unfold tryX Else; rcases m w s with ⟨_ | _, _⟩ <;> rfl
theorem debugScript_iff {a b c w s y} : DebugScriptAt a b c w s y ↔ y = debugScript a b c w s := by
  unfold debugScript newPdb; simp only [bind_run, ask_run, ite_run, try_else]
  exact step_iff (fun _ => choice_iff) fun _ _ => if_iff (tried_iff (fun _ => on_iff fun _ _ => Iff.rfl) (fun _ _ => on_iff fun _ _ => on_iff fun _ _ => on_iff fun _ _ => on_iff fun _ _ => Iff.rfl) fun _ _ => Iff.rfl)
    (on_iff fun _ _ => pctR_iff fun _ _ => on_iff fun _ _ => Iff.rfl)
def DebugOneAt (module name pm : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "_normalize_module" [module] s) y fun module s => On (w.ask "testsource" [module, name] s) y fun t s => ReadP module "__dict__" w s y fun d s =>
  On (w.ask "debug_script" [t, pm, d] s) y fun _ s => y = (.ok .none, s)
theorem debugOne_iff {a b c w s y} : DebugOneAt a b c w s y ↔ y = debugOne a b c w s := by
  unfold debugOne; simp only [bind_run, ask_run]; exact on_iff fun _ _ => on_iff fun _ _ => readP_iff fun _ _ => on_iff fun _ _ => Iff.rfl

/-! ### _TestClass (:2871-2899) -/
def tcInit (val : V) : M V := do set "self.val" val; return .none
def powX (v : V) : X := typeX (cs "unsupported operand type(s) for ** or pow(): '" ++ (typeName v ++ cs "' and 'int'"))
def tcSquare : M V := do
  let v ← getA (cs "self.val") "_TestClass"
  let r ← (match numOf v with | some i => return .int (i * i) | none => if plain v = true then raise (powX v) else call "**" [v, .int 2] : M V)
  set "self.val" r
  return me
def tcGet : M V := getA (cs "self.val") "_TestClass"
def TcSquareAt (w : World) (s : S) (y : R V) : Prop := Get s "self.val" "_TestClass" y fun v =>
  (∀ i, numOf v = some i → y = (.ok me, s.put [(cs "self.val", .int (i * i))])) ∧
  (numOf v = none → (plain v = true → y = (.error (typeX (cs "unsupported operand type(s) for ** or pow(): '" ++ (typeName v ++ cs "' and 'int'"))), s)) ∧ (¬plain v = true → On (w.ask "**" [v, .int 2] s) y fun r s => y = (.ok me, s.put [(cs "self.val", r)])))
theorem tcSquare_iff {w s y} : TcSquareAt w s y ↔ y = tcSquare w s := by
  unfold tcSquare; simp only [bind_run, ask_run]
  refine get_iff fun v => ?_
  cases h : numOf v with
  | some i => simp only [Option.some.injEq, forall_eq', reduceCtorEq, false_implies, and_true]; exact Iff.rfl
  | none => simp only [reduceCtorEq, false_implies, implies_true, true_and, true_implies, ite_run, then_ite]; exact if_iff Iff.rfl (on_iff fun _ _ => Iff.rfl)

/-! ### _test (:2952-2994) -/
/-- `options |= OPTIONFLAGS_BY_NAME[option]` for each option -/
def addOptions (flags : Flags) : List T → Nat → M Nat
  | [], n => return n
  | o :: l, n => match flags.lookup o with | some k => addOptions flags l (n ||| k) | none => raise (builtinX "KeyError" ["LookupError"] (UnicodeObj.unicodeRepr o))
/-- One file: the first of the two numbers that testmod or testfile gives -/
def testOne (verbose : V) (options : Nat) (file : T) : M V := do
  if cs ".py" <:+ file then
    let (dir, name) ← pair (← call "os.path.split" [.str file])
    let name ← text name
    let _ ← call "sys.path.insert" [.int 0, dir]
    let m ← call "__import__" [.str (name.take (name.length - 3))]
    let _ ← call "del sys.path[0]"
    return (← pair (← call "testmod" [m] [(cs "verbose", verbose), (cs "optionflags", .int options)])).1
  else return (← pair (← call "testfile" [.str file] [(cs "module_relative", .bool false), (cs "verbose", verbose), (cs "optionflags", .int options)])).1
def testAll (verbose : V) (options : Nat) : List T → M V
  | [] => return .int 0
  | f :: l => do if (← testOne verbose options f).truth = true then return .int 1 else testAll verbose options l
def testMain (flags : Flags) : M V := do
  let p ← call "argparse.ArgumentParser" [] [(cs "description", st "doctest runner")]
  let _ ← call "add_argument" [p, st "-v", st "--verbose"] [(cs "action", st "store_true"), (cs "default", .bool false), (cs "help", st "print very verbose output for all tests")]
  let _ ← call "add_argument" [p, st "-o", st "--option"] [(cs "action", st "append"), (cs "choices", V.list (flags.map fun x => .str x.1)), (cs "default", .nil),
    (cs "help", st "specify a doctest option flag to apply to the test run; may be specified more than once to apply multiple options")]
  let _ ← call "add_argument" [p, st "-f", st "--fail-fast"] [(cs "action", st "store_true"), (cs "help", st "stop running tests after first failure (this is a shorthand for `-o FAIL_FAST`, and is in addition to any other `-o` options)")]
  let _ ← call "add_argument" [p, st "file"] [(cs "nargs", st "+"), (cs "help", st "file containing the tests to run")]
  let args ← call "parse_args" [p]
  let files ← readA args "file"
  let verbose ← readA args "verbose"
  let options ← addOptions flags (← textsM (← readA args "option")) 0
  let options := if (← readA args "fail_fast").truth = true then options ||| 1024 else options
  testAll verbose options (← textsM files)
/-- K holds of the number that has the bits of n and of the flags with the names in l; a name that is no flag is a KeyError. -/
def Options (flags : Flags) (y : R V) (s : S) : List T → Nat → (Nat → Prop) → Prop
  | [], n, K => K n
  | o :: l, n, K => (flags.lookup o = none → y = (.error (builtinX "KeyError" ["LookupError"] (UnicodeObj.unicodeRepr o)), s)) ∧ ∀ k, flags.lookup o = some k → ∀ m, (∀ i, m.testBit i = (n.testBit i || k.testBit i)) → Options flags y s l m K
/-- A name that ends with .py is a module: its directory stands first in sys.path while it is imported, by its name without the .py. Everything else is a file. The options and verbose are given on. -/
def TestOneAt (verbose : V) (options : Nat) (file : T) (w : World) (s : S) (y : R V) : Prop :=
  ((∃ a, a ++ cs ".py" = file) → On (w.ask "os.path.split" [.str file] s) y fun p s => IsPair p s y fun dir name => IsText name s y fun name => On (w.ask "sys.path.insert" [.int 0, dir] s) y fun _ s => On (w.ask "__import__" [.str (name.take (name.length - 3))] s) y fun m s =>
    On (w.ask "del sys.path[0]" [] s) y fun _ s => On (w.ask "testmod" [m] s [(cs "verbose", verbose), (cs "optionflags", .int options)]) y fun r s => IsPair r s y fun failures _ => y = (.ok failures, s)) ∧
  ((¬∃ a, a ++ cs ".py" = file) → On (w.ask "testfile" [.str file] s [(cs "module_relative", .bool false), (cs "verbose", verbose), (cs "optionflags", .int options)]) y fun r s => IsPair r s y fun failures _ => y = (.ok failures, s))
/-- The files in their order, up to the first with failures: 1 then, and else 0 -/
def TestAllAt (verbose : V) (options : Nat) (w : World) (y : R V) : List T → S → Prop
  | [], s => y = (.ok (.int 0), s)
  | f :: l, s => Step (TestOneAt verbose options f w s) y fun n s => (n.truth = true → y = (.ok (.int 1), s)) ∧ (¬n.truth = true → TestAllAt verbose options w y l s)
def TestMainAt (flags : Flags) (w : World) (s : S) (y : R V) : Prop := On (w.ask "argparse.ArgumentParser" [] s [(cs "description", .str (cs "doctest runner"))]) y fun p s =>
  On (w.ask "add_argument" [p, st "-v", st "--verbose"] s [(cs "action", st "store_true"), (cs "default", .bool false), (cs "help", st "print very verbose output for all tests")]) y fun _ s =>
  On (w.ask "add_argument" [p, st "-o", st "--option"] s [(cs "action", st "append"), (cs "choices", V.list (flags.map fun x => .str x.1)), (cs "default", .nil),
    (cs "help", st "specify a doctest option flag to apply to the test run; may be specified more than once to apply multiple options")]) y fun _ s =>
  On (w.ask "add_argument" [p, st "-f", st "--fail-fast"] s [(cs "action", st "store_true"), (cs "help", st "stop running tests after first failure (this is a shorthand for `-o FAIL_FAST`, and is in addition to any other `-o` options)")]) y fun _ s =>
  On (w.ask "add_argument" [p, st "file"] s [(cs "nargs", st "+"), (cs "help", st "file containing the tests to run")]) y fun _ s => On (w.ask "parse_args" [p] s) y fun args s =>
  Read args "file" w s y fun files s => Read args "verbose" w s y fun verbose s => Read args "option" w s y fun l s => IsTexts l s y fun l => Options flags y s l 0 fun n => Read args "fail_fast" w s y fun fast s => IsTexts files s y fun files =>
    ∀ m : Nat, (∀ i, m.testBit i = (n.testBit i || (fast.truth && i == 10))) → TestAllAt verbose m w y files s
theorem or_bits {n k m : Nat} : (∀ i, m.testBit i = (n.testBit i || k.testBit i)) ↔ m = n ||| k := by
  constructor
  · intro h; exact Nat.eq_of_testBit_eq fun i => by rw [h, Nat.testBit_or]
  · rintro rfl i; rw [Nat.testBit_or]
theorem optionsAll_iff {f y s w} : ∀ l n {K : Nat → Prop} {k : Nat → S → R V}, (∀ n, K n ↔ y = k n s) → (Options f y s l n K ↔ y = Then (addOptions f l n w s) k)
  | [], _, _, _, h => h _
  | o :: l, n, K, k, h => by
    unfold Options addOptions; simp only [the_iff fun _ => or_bits]
    cases q : f.lookup o with
    | none => exact ⟨fun l => l.1 rfl, fun l => ⟨fun _ => l, fun _ p => by cases p⟩⟩
    | some j => exact ⟨fun l => (optionsAll_iff _ _ h).1 (l.2 j rfl), fun l => ⟨fun p => (by cases p), fun _ p => by cases p; exact (optionsAll_iff _ _ h).2 l⟩⟩
theorem testOne_iff {v n f w s y} : TestOneAt v n f w s y ↔ y = testOne v n f w s := by
  unfold testOne; simp only [bind_run, ite_run, ask_run, then_then]
  exact if_iff (c := cs ".py" <:+ f) (on_iff fun _ _ => isPair_iff fun _ _ => isText_iff fun _ => on_iff fun _ _ => on_iff fun _ _ => on_iff fun _ _ => on_iff fun _ _ => isPair_iff fun _ _ => Iff.rfl) (on_iff fun _ _ => isPair_iff fun _ _ => Iff.rfl)
theorem testAll_iff {v n w y} : ∀ l s, TestAllAt v n w y l s ↔ y = testAll v n l w s
  | [], _ => Iff.rfl
  | f :: l, s => by unfold testAll; simp only [bind_run, ite_run]; exact step_iff (fun _ => testOne_iff) fun _ _ => if_iff Iff.rfl (testAll_iff l _)
theorem fast_iff {n m : Nat} {b : Bool} : (∀ i, m.testBit i = (n.testBit i || (b && i == 10))) ↔ m = if b = true then n ||| 1024 else n := by
  have h : ∀ i : Nat, (b && i == 10) = (if b = true then 1024 else 0 : Nat).testBit i := fun i => by
    cases b with
    | false => simp
    | true =>
      rw [if_pos rfl, show (1024 : Nat) = 2 ^ 10 from rfl, Nat.testBit_two_pow, Bool.eq_iff_iff]; simp; omega
  simp only [h, or_bits]
  cases b <;> simp
theorem testMain_iff {f w s y} : TestMainAt f w s y ↔ y = testMain f w s := by
  unfold testMain TestMainAt; simp only [bind_run, ask_run, the_iff fun _ => fast_iff]
  exact on_iff fun _ _ => on_iff fun _ _ => on_iff fun _ _ => on_iff fun _ _ => on_iff fun _ _ => on_iff fun _ _ => read_iff fun _ _ => read_iff fun _ _ => read_iff fun _ _ => isTexts_iff fun _ => optionsAll_iff _ _ fun _ => read_iff fun _ _ => isTexts_iff fun _ => testAll_iff _ _
end PyLean.TextLibs.Pdb.Out.Dt
