import PyLean.TextLibs.Ut.Runner
import PyLean.TextLibs.Ut.LoaderDiscover

/-! Lib/unittest/main.py, CPython 3.15.2: the names of tests on the command line (:30-53) and TestProgram (:56-277), with its laws. `c` is the name of the class of self. The functions of os.path, argparse.ArgumentParser, print, and the other methods of self are calls of the outside. -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-- `o.n(args, kw)` -/
def methK (o : V) (n : String) (args : List V) (kw : Names) : M V := do callV (← readP o n) args kw
def MethK {β : Type} (o : V) (n : String) (args : List V) (kw : Names) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop := ReadP o n w s y fun f s => Called f args kw w s y K
theorem methK_iff {β : Type} {o n a b w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : MethK o n a b w s y K ↔ y = Then (methK o n a b w s) k := by unfold MethK methK; rw [bind_run, then_then]; exact readP_iff fun _ _ => called_iff h
def kws (l : List (String × V)) : Names := l.map fun x => (cs x.1, x.2)

/-! ### Names (:30-53) -/
/-- What `str.lower` does to an ASCII letter. No other code point gives one of the letters asked for here, but U+0130, whose lower form has a second code point behind the i. -/
def lower1 (c : Nat) : Nat := if 65 ≤ c ∧ c ≤ 90 then c + 32 else c
/-- `name.lower().endswith('.py')` -/
def endsPy (v : V) : M Bool := match v with
  | .str t => return decide (cs ".py" <:+ t.map lower1)
  | v => if plain v = true then raise (noAttrOf v "lower") else do truthM (← meth (← meth v "lower") "endswith" [st ".py"])
def EndsPy {β : Type} (v : V) (w : World) (s : S) (y : R β) (K : Bool → S → Prop) : Prop := (∀ t, v = .str t → (cs ".py" <:+ t.map lower1 → K true s) ∧ (¬cs ".py" <:+ t.map lower1 → K false s)) ∧
  ((∀ t, v ≠ .str t) → (plain v = true → y = (.error (noAttrOf v "lower"), s)) ∧ (¬plain v = true → Meth v "lower" [] w s y fun l s => Meth l "endswith" [.str (cs ".py")] w s y fun b s => Truth b w s y K))
theorem endsPy_iff {β : Type} {v w s} {y : R β} {K} {k : Bool → S → R β} (h : ∀ b s, K b s ↔ y = k b s) : EndsPy v w s y K ↔ y = Then (endsPy v w s) k := by
  have o : ∀ v, (∀ t, v ≠ V.str t) → (EndsPy v w s y K ↔ y = Then ((if plain v = true then raise (noAttrOf v "lower") else do truthM (← meth (← meth v "lower") "endswith" [st ".py"]) : M Bool) w s) k) := fun v n => by
    unfold EndsPy; rw [ite_run, then_ite]; simp only [bind_run, then_then]
    exact ⟨fun l => (if_iff Iff.rfl (meth_iff fun _ _ => meth_iff fun _ _ => truth_iff h)).1 (l.2 n), fun l => ⟨fun t e => absurd e (n t), fun _ => (if_iff Iff.rfl (meth_iff fun _ _ => meth_iff fun _ _ => truth_iff h)).2 l⟩⟩
  cases v with
  | str t =>
    unfold EndsPy endsPy; dsimp only; rw [pure_run, then_ok]
    by_cases q : cs ".py" <:+ t.map lower1
    · rw [decide_eq_true q]; exact ⟨fun l => (h _ _).1 ((l.1 t rfl).1 q), fun l => ⟨fun u e => (by cases e; exact ⟨fun _ => (h _ _).2 l, fun n => absurd q n⟩), fun n => absurd rfl (n t)⟩⟩
    · rw [decide_eq_false q]; exact ⟨fun l => (h _ _).1 ((l.1 t rfl).2 q), fun l => ⟨fun u e => (by cases e; exact ⟨fun n => absurd n q, fun _ => (h _ _).2 l⟩), fun n => absurd rfl (n t)⟩⟩
  | _ => exact o _ (by intro t e; cases e)
/-- `t.replace('\\', '.').replace('/', '.')` -/
def slashDots (t : T) : T := t.map fun c => if c = 92 ∨ c = 47 then 46 else c
/-- `os.path.normpath(name)[:-3].replace('\\', '.').replace('/', '.')` -/
def dottedName (name : V) : M V := do let t ← asT (← call "os.path.normpath" [name]); return .str (slashDots (t.take (t.length - 3)))
def convertName (name : V) : M V := do
  if (← (do if (← truthM (← call "os.path.isfile" [name])) = true then endsPy name else return false : M Bool)) = true then do
    if (← truthM (← call "os.path.isabs" [name])) = true then do
      let rel ← asT (← call "os.path.relpath" [name, ← call "os.getcwd"])
      if (← (do if (← truthM (← call "os.path.isabs" [.str rel])) = true then return true else return decide (cs ".." <+: rel) : M Bool)) = true then return name else dottedName (.str rel)
    else dottedName name
  else return name
/-- r is t without its last three characters, and shorter texts are empty; each \ and / is a dot, the others stay. -/
def FileDots (t r : T) : Prop := ∃ a b : T, t = a ++ b ∧ b.length = min 3 t.length ∧ r.length = a.length ∧ ∀ (i c : Nat), a[i]? = some c → r[i]? = some (if c = 92 ∨ c = 47 then 46 else c)
theorem fileDots_iff {t r} : FileDots t r ↔ r = slashDots (t.take (t.length - 3)) := by
  unfold FileDots slashDots; constructor
  · rintro ⟨a, b, e, l, n, h⟩
    have : t.take (t.length - 3) = a := by subst e; rw [List.length_append] at *; rw [show a.length + b.length - 3 = a.length by omega]; exact List.take_left
    rw [this]; apply List.ext_getElem?; intro i; rw [List.getElem?_map]
    cases q : a[i]? with
    | some c => exact h i c q
    | none => have := List.getElem?_eq_none_iff.1 q; exact List.getElem?_eq_none_iff.2 (by omega)
  · rintro rfl
    exact ⟨t.take (t.length - 3), t.drop (t.length - 3), (List.take_append_drop _ _).symm, by rw [List.length_drop]; omega, by rw [List.length_map], fun i c q => by rw [List.getElem?_map, q]; rfl⟩
def DottedName (name : V) (w : World) (y : R V) (s : S) : Prop := On (w.ask "os.path.normpath" [name] s) y fun p s => AsT p s y fun t => ∀ r, FileDots t r → y = (.ok (.str r), s)
theorem dottedName_iff {n w y s} : DottedName n w y s ↔ y = dottedName n w s := by
  unfold DottedName dottedName; rw [bind_run]; refine on_iff fun _ _ => ?_; rw [bind_run]; exact asT_iff fun _ => one_iff fun _ => fileDots_iff
def ConvertNameAt (name : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "os.path.isfile" [name] s) y fun f s => Truth f w s y fun b s =>
  (b = true → EndsPy name w s y fun p s => (p = true → On (w.ask "os.path.isabs" [name] s) y fun a s => Truth a w s y fun b s =>
      (b = true → On (w.ask "os.getcwd" [] s) y fun cwd s => On (w.ask "os.path.relpath" [name, cwd] s) y fun rel s => AsT rel s y fun rel => On (w.ask "os.path.isabs" [.str rel] s) y fun a s => Truth a w s y fun b s =>
        (b = true → y = (.ok name, s)) ∧ (¬b = true → (cs ".." <+: rel → y = (.ok name, s)) ∧ (¬cs ".." <+: rel → DottedName (.str rel) w y s))) ∧
      (¬b = true → DottedName name w y s)) ∧ (¬p = true → y = (.ok name, s))) ∧ (¬b = true → y = (.ok name, s))
theorem convertName_iff {n w s y} : ConvertNameAt n w s y ↔ y = convertName n w s := by
  unfold ConvertNameAt convertName; simp only [bind_run, then_then, ite_run, then_ite, pure_run, then_ok, ask_run, if_true]
  refine on_iff fun _ _ => truth_iff fun b _ => if_iff (endsPy_iff fun p _ => if_iff (on_iff fun _ _ => truth_iff fun _ _ => if_iff (on_iff fun _ _ => on_iff fun _ _ => asT_iff fun rel => on_iff fun _ _ => truth_iff fun _ _ => if_iff Iff.rfl ?_) dottedName_iff) Iff.rfl) Iff.rfl
  by_cases q : cs ".." <+: rel
  · simp only [q, decide_true, if_true, not_true_eq_false, false_implies, and_true, forall_const]
  · simp only [q, decide_false, not_false_eq_true, false_implies, true_and, forall_const, Bool.false_eq_true, if_false]; exact dottedName_iff

/-- One turn of the comprehension over names: what is left of them, and what came out. The answer is a new list. -/
abbrev Conv := Ats × List V
def namesStep (names : V) : Conv → M (Conv ⊕ V)
  | (.start, out) => match itemsU names with
    | some l => return .inl (.items l, out)
    | none => if plain names = true then raise (iterX names) else do return .inl (.iter (← call "iter" [names]), out)
  | (.items [], out) => do return .inr (← newM 0 (V.list out))
  | (.items (n :: l), out) => do return .inl (.items l, out ++ [← call "_convert_name" [n]])
  | (.iter it, out) => do match ← tryE (call "next" [it]) ["StopIteration"] with | .inl _ => return .inr (← newM 0 (V.list out)) | .inr n => do return .inl (.iter it, out ++ [← call "_convert_name" [n]])
def NamesStepAt (names : V) (w : World) (c : Conv) (s : S) (y : R (Conv ⊕ V)) : Prop :=
  let Done : S → Prop := fun s => y = (.ok (.inr (newV s 0 (V.list c.2))), s)
  (c.1 = .start → (∀ l, itemsU names = some l → y = (.ok (.inl (.items l, c.2)), s)) ∧ (itemsU names = none → (plain names = true → y = (.error (iterX names), s)) ∧ (¬plain names = true → On (w.ask "iter" [names] s) y fun it s => y = (.ok (.inl (.iter it, c.2)), s)))) ∧
  (c.1 = .items [] → Done s) ∧
  (∀ n l, c.1 = .items (n :: l) → On (w.ask "_convert_name" [n] s) y fun r s => y = (.ok (.inl (.items l, c.2 ++ [r])), s)) ∧
  ∀ it, c.1 = .iter it → Or (w.ask "next" [it] s) ["StopIteration"] y (fun _ s => Done s) fun n s => On (w.ask "_convert_name" [n] s) y fun r s => y = (.ok (.inl (.iter it, c.2 ++ [r])), s)
theorem namesStep_iff {names} : ∀ w c s y, NamesStepAt names w c s y ↔ y = namesStep names c w s := by
  intro w ⟨c, out⟩ s y; unfold NamesStepAt; dsimp only
  rcases c with _ | (_ | ⟨t, l⟩) | it
  · refine Iff.trans ⟨fun l => l.1 rfl, fun l => ⟨fun _ => l, fun q => (by cases q), fun _ _ q => (by cases q), fun _ q => by cases q⟩⟩ ?_
    unfold namesStep; rw [opt_iff]; cases itemsU names with
    | some l => exact Iff.rfl
    | none => dsimp only; rw [ite_run]; exact if_iff Iff.rfl (by rw [bind_run]; exact on_iff fun _ _ => Iff.rfl)
  · exact ⟨fun l => l.2.1 rfl, fun l => ⟨fun q => (by cases q), fun _ => l, fun _ _ q => (by cases q), fun _ q => by cases q⟩⟩
  · refine Iff.trans ⟨fun k => k.2.2.1 t l rfl, fun k => ⟨fun q => (by cases q), fun q => (by cases q), fun _ _ q => (by cases q; exact k), fun _ q => by cases q⟩⟩ ?_
    unfold namesStep; simp only [bind_run, pure_run]; exact on_iff fun _ _ => Iff.rfl
  · refine Iff.trans ⟨fun k => k.2.2.2 it rfl, fun k => ⟨fun q => (by cases q), fun q => (by cases q), fun _ _ q => (by cases q), fun _ q => by cases q; exact k⟩⟩ ?_
    unfold namesStep; dsimp only; rw [bind_run, tryE_run]; refine or_iff (fun _ _ => Iff.rfl) fun _ _ => ?_; dsimp only; rw [bind_run]; exact on_iff fun _ _ => Iff.rfl

def notContainer (v : V) : X := typeX (cs "argument of type '" ++ (typeName v ++ cs "' is not a container or iterable"))
/-- Whether one of the members is '*' -/
def anyStar : List V → M Bool | [] => return false | v :: l => do if (← truthM (← eqM v (st "*"))) = true then return true else anyStar l
def AnyStar {β : Type} (w : World) (y : R β) (K : Bool → S → Prop) : List V → S → Prop | [], s => K false s | v :: l, s => Compared v (.str (cs "*")) w s y fun r s => Truth r w s y fun b s => (b = true → K true s) ∧ (¬b = true → AnyStar w y K l s)
theorem anyStar_iff {β : Type} {w} {y : R β} {K} {k : Bool → S → R β} (h : ∀ b s, K b s ↔ y = k b s) : ∀ {l s}, AnyStar w y K l s ↔ y = Then (anyStar l w s) k
  | [], _ => h _ _
  | v :: l, s => by unfold AnyStar anyStar; simp only [bind_run, then_then, ite_run, then_ite, pure_run, then_ok]; exact compared_iff fun _ _ => truth_iff fun _ _ => if_iff (h _ _) (anyStar_iff h)
/-- A dict with a key that is no text, int, bool or None: a dict asks for the hash first, and only a key with this hash for ==, so that `in` is one call. -/
def oddKeys (v : V) : Bool := match zeroOf v with | .pairs l => l.any fun p => !plain p.1 | _ => false
/-- `'*' in pattern` -/
def hasStar (v : V) : M Bool := match v with
  | .str t => return decide (42 ∈ t)
  | v => if oddKeys v = true then do truthM (← call "in" [st "*", v]) else match itemsU v with | some l => anyStar l | none => if plain v = true then raise (notContainer v) else do truthM (← call "in" [st "*", v])
def HasStar {β : Type} (v : V) (w : World) (s : S) (y : R β) (K : Bool → S → Prop) : Prop := (∀ t, v = .str t → (42 ∈ t → K true s) ∧ (42 ∉ t → K false s)) ∧
  ((∀ t, v ≠ .str t) → (oddKeys v = true → Ask "in" (.str (cs "*")) v w s y K) ∧ (¬oddKeys v = true → (∀ l, itemsU v = some l → AnyStar w y K l s) ∧ (itemsU v = none → (plain v = true → y = (.error (notContainer v), s)) ∧ (¬plain v = true → Ask "in" (.str (cs "*")) v w s y K))))
theorem hasStar_iff {β : Type} {v w s} {y : R β} {K} {k : Bool → S → R β} (h : ∀ b s, K b s ↔ y = k b s) : HasStar v w s y K ↔ y = Then (hasStar v w s) k := by
  have o : ∀ v, (∀ t, v ≠ V.str t) → (HasStar v w s y K ↔ y = Then ((if oddKeys v = true then do truthM (← call "in" [st "*", v]) else match itemsU v with | some l => anyStar l | none => if plain v = true then raise (notContainer v) else do truthM (← call "in" [st "*", v]) : M Bool) w s) k) := fun v n => by
    have a : Ask "in" (.str (cs "*")) v w s y K ↔ y = Then ((do truthM (← call "in" [st "*", v]) : M Bool) w s) k := ask_iff h
    refine Iff.trans ⟨fun l => l.2 n, fun l => ⟨fun t e => absurd e (n t), fun _ => l⟩⟩ ?_
    rw [ite_run, then_ite]; refine if_iff a ?_
    rw [opt_iff]; cases itemsU v with
    | some l => exact anyStar_iff h
    | none => dsimp only; rw [ite_run, then_ite]; exact if_iff Iff.rfl a
  cases v with
  | str t =>
    unfold HasStar hasStar; dsimp only; rw [pure_run, then_ok]
    by_cases q : 42 ∈ t
    · rw [decide_eq_true q]; exact ⟨fun l => (h _ _).1 ((l.1 t rfl).1 q), fun l => ⟨fun u e => (by cases e; exact ⟨fun _ => (h _ _).2 l, fun n => absurd q n⟩), fun n => absurd rfl (n t)⟩⟩
    · rw [decide_eq_false q]; exact ⟨fun l => (h _ _).1 ((l.1 t rfl).2 q), fun l => ⟨fun u e => (by cases e; exact ⟨fun n => absurd n q, fun _ => (h _ _).2 l⟩), fun n => absurd rfl (n t)⟩⟩
  | _ => exact o _ (by intro t e; cases e)
def selectPattern (pattern : V) : M V := do if (← hasStar pattern) = true then return pattern else do let t ← oneS pattern; return .str (cs "*" ++ (t ++ cs "*"))
def SelectPatternAt (pattern : V) (w : World) (s : S) (y : R V) : Prop := HasStar pattern w s y fun b s => (b = true → y = (.ok pattern, s)) ∧ (¬b = true → OneS pattern w s y fun t s => y = (.ok (.str (cs "*" ++ (t ++ cs "*"))), s))
theorem selectPattern_iff {p w s y} : SelectPatternAt p w s y ↔ y = selectPattern p w s := by
  unfold SelectPatternAt selectPattern; simp only [bind_run, ite_run]; exact hasStar_iff fun _ _ => if_iff Iff.rfl (oneS_iff fun _ _ => Iff.rfl)

/-! ### The parsers (:156-229) -/
def newOf (s : S) (l : List V) : V := newV s 0 (V.list l)
def addArg (p : V) (a : List String × List (String × V)) : M Unit := do let _ ← methK p "add_argument" (a.1.map st) (kws a.2); return ()
def giveOpts (p : V) : List (List String × List (String × V)) → M Unit | [] => return () | a :: l => do addArg p a; giveOpts p l
def OptsGiven {β : Type} (p : V) (w : World) (y : R β) (K : S → Prop) : List (List String × List (String × V)) → S → Prop | [], s => K s | a :: l, s => MethK p "add_argument" (a.1.map fun t => .str (cs t)) (a.2.map fun x => (cs x.1, x.2)) w s y fun _ s => OptsGiven p w y K l s
theorem giveOpts_iff {β : Type} {p w} {y : R β} {K} {k : Unit → S → R β} (h : ∀ s, K s ↔ y = k () s) : ∀ {l s}, OptsGiven p w y K l s ↔ y = Then (giveOpts p l w s) k
  | [], _ => h _
  | a :: l, s => by unfold OptsGiven giveOpts addArg; simp only [bind_run, then_then, pure_run, then_ok]; exact methK_iff fun _ _ => giveOpts_iff h
def fixedArgs : List (List String × List (String × V)) := [
  (["-v", "--verbose"], [("dest", st "verbosity"), ("action", st "store_const"), ("const", .int 2), ("help", st "Verbose output")]),
  (["-q", "--quiet"], [("dest", st "verbosity"), ("action", st "store_const"), ("const", .int 0), ("help", st "Quiet output")]),
  (["--locals"], [("dest", st "tb_locals"), ("action", st "store_true"), ("help", st "Show local variables in tracebacks")]),
  (["--durations"], [("dest", st "durations"), ("type", cls "int"), ("default", .none), ("metavar", st "N"), ("help", st "Show the `N` slowest test cases (`N=0` for all)")])]
/-- An option that is there only while the attribute is None, and then gives it a value -/
structure Opt where
  name : String
  args : List String × List (String × V)
  value : List V ⊕ V
def openOpts : List Opt := [
  ⟨"failfast", (["-f", "--failfast"], [("dest", st "failfast"), ("action", st "store_true"), ("help", st "Stop on first fail or error")]), .inr (.bool false)⟩,
  ⟨"catchbreak", (["-c", "--catch"], [("dest", st "catchbreak"), ("action", st "store_true"), ("help", st "Catch `Ctrl-C` and display results so far")]), .inr (.bool false)⟩,
  ⟨"buffer", (["-b", "--buffer"], [("dest", st "buffer"), ("action", st "store_true"), ("help", st "Buffer `stdout` and `stderr` during tests")]), .inr (.bool false)⟩,
  ⟨"testNamePatterns", (["-k"], [("dest", st "testNamePatterns"), ("action", st "append"), ("type", cls "_convert_select_pattern"), ("help", st "Only run tests which match the given substring")]), .inl []⟩]
def Opt.start (o : Opt) (s : S) : V := match o.value with | .inr v => v | .inl l => newOf s l
def addOpts (p : V) : List Opt → M Unit
  | [] => return ()
  | o :: l => do
    if (← orClass ("self." ++ o.name) .none) = .none then do addArg p o.args; (fun _ s => (.ok (), s.put [(cs ("self." ++ o.name), o.start s)]) : M Unit); addOpts p l
    else addOpts p l
def AddOpts {β : Type} (p : V) (w : World) (y : R β) (K : S → Prop) : List Opt → S → Prop
  | [], s => K s
  | o :: l, s => OrClass s ("self." ++ o.name) .none fun v => (v = .none → OptsGiven p w y (fun s => AddOpts p w y K l (s.put [(cs ("self." ++ o.name), o.start s)])) [o.args] s) ∧ (¬v = .none → AddOpts p w y K l s)
theorem addOpts_iff {β : Type} {p w} {y : R β} {K} {k : Unit → S → R β} (h : ∀ s, K s ↔ y = k () s) : ∀ {l s}, AddOpts p w y K l s ↔ y = Then (addOpts p l w s) k
  | [], _ => h _
  | o :: l, s => by
    unfold AddOpts addOpts; rw [bind_run, then_then]; refine orClass_iff fun v => ?_
    rw [ite_run, then_ite]; refine if_iff ?_ (addOpts_iff h)
    rw [bind_run, then_then]
    rw [giveOpts_iff (k := fun _ s => Then (addOpts p l w (s.put [(cs ("self." ++ o.name), o.start s)])) k) fun s => addOpts_iff h]
    unfold giveOpts; simp only [bind_run, then_then, giveOpts, pure_run, then_ok]
def parentParser : M V := do
  let p ← call "argparse.ArgumentParser" [] [(cs "add_help", .bool false)]
  giveOpts p fixedArgs
  addOpts p openOpts
  return p
def ParentParserAt (w : World) (s : S) (y : R V) : Prop := On (w.ask "argparse.ArgumentParser" [] s [(cs "add_help", .bool false)]) y fun p s => OptsGiven p w y (fun s => AddOpts p w y (fun s => y = (.ok p, s)) openOpts s) fixedArgs s
theorem parentParser_iff {w s y} : ParentParserAt w s y ↔ y = parentParser w s := by
  unfold ParentParserAt parentParser; simp only [bind_run, ask_run]; exact on_iff fun p _ => giveOpts_iff fun _ => addOpts_iff (k := fun _ s => (.ok p, s)) fun _ => Iff.rfl
/-- `argparse.ArgumentParser(parents=[parent])` -/
def childParser (parent : V) : M V := do call "argparse.ArgumentParser" [] [(cs "parents", ← newM 0 (V.list [parent]))]
def ChildParser {β : Type} (parent : V) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop := On (w.ask "argparse.ArgumentParser" [] s [(cs "parents", newOf s [parent])]) y K
theorem childParser_iff {β : Type} {a w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : ChildParser a w s y K ↔ y = Then (childParser a w s) k := on_iff h
def testsArg : List String × List (String × V) := (["tests"], [("nargs", st "*"), ("help", st "a list of any number of test modules, classes and test methods.")])
def mainParser (parent : V) : M V := do
  let p ← childParser parent
  let _ ← setV p "prog" (← orClass "self.progName" .none)
  let _ ← setV p "print_help" (cls "self._print_help")
  giveOpts p [testsArg]
  return p
def MainParserAt (parent : V) (w : World) (s : S) (y : R V) : Prop := ChildParser parent w s y fun p s => OrClass s "self.progName" .none fun n => Put p "prog" n w s y fun s => Put p "print_help" (.meth (cs "self._print_help")) w s y fun s => OptsGiven p w y (fun s => y = (.ok p, s)) [testsArg] s
theorem mainParser_iff {a w s y} : MainParserAt a w s y ↔ y = mainParser a w s := by
  unfold MainParserAt mainParser; simp only [bind_run]; exact childParser_iff fun p _ => orClass_iff fun _ => put_iff fun _ _ => put_iff fun _ _ => giveOpts_iff (k := fun _ s => (.ok p, s)) fun _ => Iff.rfl
def suppress : V := st "==SUPPRESS=="
def discoverArgs : List (List String × List (String × V)) := [
  (["-s", "--start-directory"], [("dest", st "start"), ("help", st "Directory to start discovery (`.` default)")]),
  (["-p", "--pattern"], [("dest", st "pattern"), ("help", st "Pattern to match tests (`test*.py` default)")]),
  (["-t", "--top-level-directory"], [("dest", st "top"), ("help", st "Top level directory of project (defaults to start directory)")]),
  (["start"], [("nargs", st "?"), ("default", suppress), ("help", suppress)]), (["pattern"], [("nargs", st "?"), ("default", suppress), ("help", suppress)]), (["top"], [("nargs", st "?"), ("default", suppress), ("help", suppress)])]
def epilog : String := "For test discovery all test modules must be importable from the top level directory of the project."
def discoveryParser (parent : V) : M V := do
  let p ← childParser parent
  let t ← oneS (← orClass "self.progName" .none)
  let _ ← setV p "prog" (.str (t ++ cs " discover"))
  let _ ← setV p "epilog" (st epilog)
  giveOpts p discoverArgs
  return p
def DiscoveryParserAt (parent : V) (w : World) (s : S) (y : R V) : Prop := ChildParser parent w s y fun p s => OrClass s "self.progName" .none fun n => OneS n w s y fun t s => Put p "prog" (.str (t ++ cs " discover")) w s y fun s => Put p "epilog" (.str (cs epilog)) w s y fun s =>
  OptsGiven p w y (fun s => y = (.ok p, s)) discoverArgs s
theorem discoveryParser_iff {a w s y} : DiscoveryParserAt a w s y ↔ y = discoveryParser a w s := by
  unfold DiscoveryParserAt discoveryParser; simp only [bind_run]; exact childParser_iff fun p _ => orClass_iff fun _ => oneS_iff fun _ _ => put_iff fun _ _ => put_iff fun _ _ => giveOpts_iff (k := fun _ s => (.ok p, s)) fun _ => Iff.rfl
def initParsers : M V := do
  let p ← call "self._getParentArgParser"
  set "self._main_parser" (← call "self._getMainArgParser" [p])
  set "self._discovery_parser" (← call "self._getDiscoveryArgParser" [p])
  return .none
def InitParsersAt (w : World) (s : S) (y : R V) : Prop := On (w.ask "self._getParentArgParser" [] s) y fun p s => On (w.ask "self._getMainArgParser" [p] s) y fun m s => On (w.ask "self._getDiscoveryArgParser" [p] (s.put [(cs "self._main_parser", m)])) y fun d s => y = (.ok .none, s.put [(cs "self._discovery_parser", d)])
theorem initParsers_iff {w s y} : InitParsersAt w s y ↔ y = initParsers w s := by
  unfold InitParsersAt initParsers; simp only [bind_run, then_then, ask_run, then_set]; exact on_iff fun _ _ => on_iff fun _ _ => on_iff fun _ _ => Iff.rfl

/-! ### The help (:13-28, 106-113) -/
/-- The parts of the text between the places of `%(prog)s` -/
def mainExamples : String × String × String × String × String := ("Examples:\n  ", " test_module               - run tests from test_module\n  ", " module.TestClass          - run tests from module.TestClass\n  ", " module.Class.test_method  - run specified test method\n  ", " path/to/test_file.py      - run tests from test_file.py\n")
def moduleExamples : String × String × String × String × String := ("Examples:\n  ", "                           - run default set of tests\n  ", " MyTestSuite               - run suite 'MyTestSuite'\n  ", " MyTestCase.testSomething  - run MyTestCase.testSomething\n  ", " MyTestCase                - run all 'test*' test methods\n                                       in MyTestCase\n")
/-- The name is made a text at each of the four places. -/
def fillProg (t : String × String × String × String × String) (p : V) : M T := do
  let a ← strM p; let b ← strM p; let c ← strM p; let d ← strM p
  return cs t.1 ++ (a ++ (cs t.2.1 ++ (b ++ (cs t.2.2.1 ++ (c ++ (cs t.2.2.2.1 ++ (d ++ cs t.2.2.2.2)))))))
def FillProg {β : Type} (t : String × String × String × String × String) (p : V) (w : World) (s : S) (y : R β) (K : T → S → Prop) : Prop := Str p w s y fun a s => Str p w s y fun b s => Str p w s y fun c s => Str p w s y fun d s =>
  K (cs t.1 ++ (a ++ (cs t.2.1 ++ (b ++ (cs t.2.2.1 ++ (c ++ (cs t.2.2.2.1 ++ (d ++ cs t.2.2.2.2)))))))) s
theorem fillProg_iff {β : Type} {t p w s} {y : R β} {K} {k : T → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : FillProg t p w s y K ↔ y = Then (fillProg t p w s) k := by
  unfold FillProg fillProg; simp only [bind_run, then_then, pure_run, then_ok]; exact str_iff fun _ _ => str_iff fun _ _ => str_iff fun _ _ => str_iff fun _ _ => h _ _
def helpOf (c : T) (t : String × String × String × String × String) : M Unit := do
  let _ ← call "print" [← meth (← sf c "_main_parser") "format_help"]
  let _ ← call "print" [.str (← fillProg t (← orClass "self.progName" .none))]
def printHelp (c : T) (_ : List V × Names) : M V := do
  if (← orClass "self.module" .none) = .none then do helpOf c mainExamples; let _ ← meth (← orClass "self._discovery_parser" .none) "print_help"; return .none
  else do helpOf c moduleExamples; return .none
def HelpOf {β : Type} (c : T) (t : String × String × String × String × String) (w : World) (s : S) (y : R β) (K : S → Prop) : Prop := Self s c "_main_parser" y fun p => Meth p "format_help" [] w s y fun h s => On (w.ask "print" [h] s) y fun _ s => OrClass s "self.progName" .none fun n =>
  FillProg t n w s y fun u s => On (w.ask "print" [.str u] s) y fun _ s => K s
theorem helpOf_iff {β : Type} {c t w s} {y : R β} {K} {k : Unit → S → R β} (h : ∀ s, K s ↔ y = k () s) : HelpOf c t w s y K ↔ y = Then (helpOf c t w s) k := by
  unfold HelpOf helpOf; simp only [bind_run, then_then, ask_run, pure_run, then_ok]; exact self_iff fun _ => meth_iff fun _ _ => on_iff fun _ _ => orClass_iff fun _ => fillProg_iff fun _ _ => on_iff fun _ _ => h _
/-- The arguments are not looked at. -/
def PrintHelpAt (c : T) (_ : List V × Names) (w : World) (s : S) (y : R V) : Prop := OrClass s "self.module" .none fun m =>
  (m = .none → HelpOf c mainExamples w s y fun s => OrClass s "self._discovery_parser" .none fun p => Meth p "print_help" [] w s y fun _ s => y = (.ok .none, s)) ∧ (¬m = .none → HelpOf c moduleExamples w s y fun s => y = (.ok .none, s))
theorem printHelp_iff {c a w s y} : PrintHelpAt c a w s y ↔ y = printHelp c a w s := by
  unfold PrintHelpAt printHelp; simp only [bind_run, ite_run]; exact orClass_iff fun _ => if_iff (helpOf_iff fun _ => orClass_iff fun _ => meth_iff fun _ _ => Iff.rfl) (helpOf_iff fun _ => Iff.rfl)
end PyLean.TextLibs.Pdb.Out.Dt.Ut
