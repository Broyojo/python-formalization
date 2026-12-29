import PyLean.TextLibs.Pyd.TextModule

/-! Lib/pydoc.py: TextDoc.docclass (:1367-1515), with its law. The other functions of the module and the methods of self are calls; those of self give texts. -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-! ### The top (:1367-1401) -/
def textClassTitle (name realname : T) : M T := if name = realname then do let b ← told "self.bold" [.str realname]; return cs "class " ++ b
  else do let b ← told "self.bold" [.str name]; return b ++ (cs " = class " ++ realname)
def TextClassTitle (name realname : T) (w : World) (s : S) (y : R V) (K : T → S → Prop) : Prop := (name = realname → Told "self.bold" [.str realname] w s y fun b s => K (cs "class " ++ b) s) ∧
  (¬name = realname → Told "self.bold" [.str name] w s y fun b s => K (b ++ (cs " = class " ++ realname)) s)
theorem textClassTitle_iff {n m w s y} {K : T → S → Prop} {k : T → S → R V} (h : ∀ t s, K t s ↔ y = k t s) : TextClassTitle n m w s y K ↔ y = Then (textClassTitle n m w s) k := by
  unfold textClassTitle; simp only [bind_run, ite_run, then_then, then_ite, pure_run, then_ok]; exact if_iff (told_iff_ fun _ _ => h _ _) (told_iff_ fun _ _ => h _ _)
def textBases (m : V) (bases : List V) : M T := if bases = [] then return [] else do let l ← tellTill "classname" [m] bases []; return cs "(" ++ (joinS (cs ", ") l ++ cs ")")
/-- The names of the bases come from `map`: a StopIteration of classname ends them without a word. -/
def TextBases (m : V) (bases : List V) (w : World) (s : S) (y : R V) (K : T → S → Prop) : Prop := (bases = [] → K [] s) ∧ (¬bases = [] → TellTill "classname" [m] w y (fun l s => K (cs "(" ++ (joinS (cs ", ") l ++ cs ")")) s) bases [] s)
theorem textBases_iff {m b w s y} {K : T → S → Prop} {k : T → S → R V} (h : ∀ t s, K t s ↔ y = k t s) : TextBases m b w s y K ↔ y = Then (textBases m b w s) k := by
  unfold textBases; simp only [bind_run, ite_run, then_then, then_ite, pure_run, then_ok]; exact if_iff (h _ _) (tellTill_iff (fun _ _ => h _ _) _ _ _)
/-- The lines for the arguments and the documentation -/
def textDecl (o : V) (name : T) : M (List T) := do
  let a ← call "_getargspec" [o]
  let l ← (if a.truth = true ∧ a ≠ st "()" then do return [name ++ ((← text a) ++ [10])] else return [])
  let d ← call "getdoc" [o]
  if d.truth = true then do return l ++ [(← text d) ++ [10]] else return l
def DocLine (o : V) (l : List T) (w : World) (s : S) (y : R V) (K : List T → S → Prop) : Prop := On (w.ask "getdoc" [o] s) y fun d s => (d.truth = true → IsText d s y fun d => K (l ++ [d ++ cs "\n"]) s) ∧ (¬d.truth = true → K l s)
def TextDecl (o : V) (name : T) (w : World) (s : S) (y : R V) (K : List T → S → Prop) : Prop := On (w.ask "_getargspec" [o] s) y fun a s =>
  (a.truth = true ∧ a ≠ .str (cs "()") → IsText a s y fun a => DocLine o [name ++ (a ++ cs "\n")] w s y K) ∧ (¬(a.truth = true ∧ a ≠ .str (cs "()")) → DocLine o [] w s y K)
theorem textDecl_iff {o n w s y} {K : List T → S → Prop} {k : List T → S → R V} (h : ∀ t s, K t s ↔ y = k t s) : TextDecl o n w s y K ↔ y = Then (textDecl o n w s) k := by
  unfold textDecl TextDecl DocLine; simp only [bind_run, ask_run, ite_run, then_then, then_ite, pure_run, then_ok]
  exact on_iff fun _ _ => if_iff (isText_iff fun _ => on_iff fun _ _ => if_iff (isText_iff fun _ => h _ _) (h _ _)) (on_iff fun _ _ => if_iff (isText_iff fun _ => h _ _) (h _ _))
def textMro (m : V) (mro : List V) (l : List T) : M (List T) := if 2 < mro.length then do
    let ns ← tellAll "classname" [m] mro []
    return l ++ (cs "Method resolution order:" :: (ns.map fun n => cs "    " ++ n) ++ [[]])
  else return l
/-- The order of the classes is shown when there is more than the class and object. -/
def TextMro (m : V) (mro : List V) (l : List T) (w : World) (s : S) (y : R V) (K : List T → S → Prop) : Prop := (2 < mro.length → TellAll "classname" [m] w y (fun ns s => K (l ++ (cs "Method resolution order:" :: (ns.map fun n => cs "    " ++ n) ++ [[]])) s) mro [] s) ∧ (¬2 < mro.length → K l s)
theorem textMro_iff {m r l w s y} {K : List T → S → Prop} {k : List T → S → R V} (h : ∀ t s, K t s ↔ y = k t s) : TextMro m r l w s y K ↔ y = Then (textMro m r l w s) k := by
  unfold textMro; simp only [bind_run, ite_run, then_then, then_ite, pure_run, then_ok]; exact if_iff (tellAll_iff (fun _ _ => h _ _) _ _ _) (h _ _)

/-! ### The built-in subclasses (:1403-1420) -/
def subclassStep (c : V) (a : List T) : M (List T) := do
  let n ← asText (← readP c "__name__") "startswith"
  if starts [95] n then return a else
    let m ← call "getattr" [c, st "__module__", st ""]
    if m = st "builtins" then
      let t ← strM (← readP c "__name__")
      return a ++ [t]
    else return a
/-- A subclass whose name has no underscore in front and whose module is builtins; its name is read again. -/
def SubclassStep (w : World) (y : R V) (c : V) (a : List T) (s : S) (K : List T → S → Prop) : Prop := ReadP c "__name__" w s y fun n s => AsText n "startswith" s y fun n => ((∃ u, n = cs "_" ++ u) → K a s) ∧ ((¬∃ u, n = cs "_" ++ u) →
  On (w.ask "getattr" [c, .str (cs "__module__"), .str []] s) y fun m s => (m = .str (cs "builtins") → ReadP c "__name__" w s y fun n s => Str n w s y fun t s => K (a ++ [t]) s) ∧ (¬m = .str (cs "builtins") → K a s))
theorem subclassStep_iff {w y c a s} {K : List T → S → Prop} {k : List T → S → R V} (h : ∀ a s, K a s ↔ y = k a s) : SubclassStep w y c a s K ↔ y = Then (subclassStep c a w s) k := by
  have e : ∀ t : T, (∃ u, t = cs "_" ++ u) ↔ starts [95] t := fun t => ⟨fun ⟨u, h⟩ => ⟨u, h.symm⟩, fun ⟨u, h⟩ => ⟨u, h.symm⟩⟩
  unfold subclassStep SubclassStep; simp only [bind_run, ask_run, ite_run, then_then, then_ite, pure_run, then_ok, e]
  exact readP_iff fun _ _ => asText_iff fun _ => if_iff (h _ _) (on_iff fun _ _ => if_iff (readP_iff fun _ _ => str_iff fun _ _ => h _ _) (h _ _))
/-- `str.lower` of each name -/
def lowered : List T → Option (List (T × T))
  | [] => some []
  | t :: l => match UnicodeObj.unicodeLower t, lowered l with | .ok u, some r => some ((u, t) :: r) | _, _ => none
def subclassLines (r : List T) : M (List T) := do
  let n ← numT ((r.length : Int) - 4)
  return (cs "Built-in subclasses:" :: ((r.take 4).map fun n => cs "    " ++ n)) ++ (if 4 < r.length then [cs "    ... and " ++ (n ++ cs " other subclasses")] else []) ++ [[]]
def textSubclasses (o : V) (l : List T) : M (List T) := do
  let names ← genTexts (fold subclassStep (← listM (← call "type.__subclasses__" [o])) [])
  match lowered names with
  | none => raise badShape
  | some ks =>
    if names = [] then return l else
      let r ← subclassLines ((sortK (fun x => ((0 : Int), x.1)) ks).map (·.2))
      return l ++ r
/-- The names come from a generator, where a StopIteration is a RuntimeError. Sorted by the names in small letters, where names that differ in the case only keep their order; at most four are shown, and then how many others there are. -/
def TextSubclasses (o : V) (l : List T) (w : World) (s : S) (y : R V) (K : List T → S → Prop) : Prop := On (w.ask "type.__subclasses__" [o] s) y fun c s => IsList c s y fun c => GenTexts (fun x K => Fold (SubclassStep w x) K c [] s) y fun names s =>
  (lowered names = none → y = (.error badShape, s)) ∧ ∀ ks, lowered names = some ks → (names = [] → K l s) ∧ (¬names = [] → ∀ r, SortedBy (fun x : T × T => ((0 : Int), x.1)) ks r → IsNumT ((r.length : Int) - 4) s y fun n =>
    ∀ more, (4 < r.length → more = [cs "    ... and " ++ (n ++ cs " other subclasses")]) ∧ (¬4 < r.length → more = []) → K (l ++ ((cs "Built-in subclasses:" :: (((r.map (·.2)).take 4).map fun n => cs "    " ++ n)) ++ more ++ [[]])) s)
theorem textSubclasses_iff {o l w s y} {K : List T → S → Prop} {k : List T → S → R V} (h : ∀ t s, K t s ↔ y = k t s) : TextSubclasses o l w s y K ↔ y = Then (textSubclasses o l w s) k := by
  have e : ∀ {c : Prop} [Decidable c] {a b r : List T}, ((c → r = a) ∧ (¬c → r = b)) ↔ r = if c then a else b := fun {c} _ {a b r} => by by_cases h : c <;> simp [h]
  unfold textSubclasses TextSubclasses; simp only [bind_run, ask_run, then_then]
  refine on_iff fun _ _ => isList_iff fun _ => genTexts_iff (fun x _ _ h => fold_iff (P := SubclassStep w x) (f := subclassStep) (fun _ _ _ _ _ h => subclassStep_iff h) h _ _ _) fun names _ => ?_
  cases lowered names with
  | none => simp only [reduceCtorEq, false_implies, implies_true, and_true, true_implies]; exact Iff.rfl
  | some ks =>
    unfold subclassLines
    simp only [reduceCtorEq, false_implies, true_and, Option.some.injEq, forall_eq', ite_run, bind_run, then_ite, then_then, pure_run, then_ok, sorted_the, the_iff fun _ => e, List.length_map]
    exact if_iff (h _ _) (isNumT_iff fun _ => h _ _)

/-! ### The attributes (:1422-1510) -/
/-- The lines so far, and whether a rule is needed in front of the next section -/
abbrev Sheet := List T × Bool
def textGroup (f : V → List T → M (List T)) (msg : T) (kind : String) (l : List V) (c : Sheet) : M Sheet :=
  if l.filter (kindIs kind) = [] then return c else do
    let t ← fold f (l.filter (kindIs kind)) (c.1 ++ ((if c.2 = true then [List.replicate 70 45] else []) ++ [msg]))
    return (t, true)
/-- The attributes of the kind, when there are any, under the message; a rule of 70 dashes parts them from the group above. -/
def TextGroup (P : V → List T → S → (List T → S → Prop) → Prop) (msg : T) (kind : String) (l : List V) (c : Sheet) (s : S) (K : Sheet → S → Prop) : Prop :=
  ∀ m, m = l.filter (fun x => match x.members with | some [_, .str t, _, _] => decide (t = cs kind) | _ => false) → (m = [] → K c s) ∧ (¬m = [] → ∀ r, (c.2 = true → r = [List.replicate 70 45]) ∧ (¬c.2 = true → r = []) → Fold P (fun t s => K (t, true) s) m (c.1 ++ (r ++ [msg])) s)
theorem textGroup_iff {P : V → List T → S → (List T → S → Prop) → Prop} {f msg kind l c w s} {y : R V} {K : Sheet → S → Prop} {k : Sheet → S → R V}
    (hP : ∀ x a s (K : List T → S → Prop) (k : List T → S → R V), (∀ a s, K a s ↔ y = k a s) → (P x a s K ↔ y = Then (f x a w s) k)) (h : ∀ a s, K a s ↔ y = k a s) : TextGroup P msg kind l c s K ↔ y = Then (textGroup f msg kind l c w s) k := by
  have e : ∀ {c : Prop} [Decidable c] {a b r : List T}, ((c → r = a) ∧ (¬c → r = b)) ↔ r = if c then a else b := fun {c} _ {a b r} => by by_cases h : c <;> simp [h]
  unfold textGroup TextGroup; simp only [bind_run, ite_run, then_then, then_ite, pure_run, then_ok, forall_eq, the_iff fun _ => e]
  exact if_iff (h _ _) (fold_iff hP (fun _ _ => h _ _) _ _ _)
/-- :1432-1447 -/
def textSpill (o mod x : V) (c : List T) : M (List T) := do
  let (n, _, home, v) ← quad x
  let t ← tryElse (call "getattr" [o, n]) ["Exception"] (told "self.docdata" [v, n, mod]) fun v => told "self.document" [v, n, mod, o, home]
  return c ++ [t]
/-- An attribute that cannot be had is shown as data. -/
def TextSpill (o mod : V) (w : World) (y : R V) (x : V) (c : List T) (s : S) (K : List T → S → Prop) : Prop := IsQuad x s y fun n _ home v => Or (w.ask "getattr" [o, n] s) ["Exception"] y
  (fun _ s => Told "self.docdata" [v, n, mod] w s y fun t s => K (c ++ [t]) s) fun v s => Told "self.document" [v, n, mod, o, home] w s y fun t s => K (c ++ [t]) s
theorem textSpill_iff {o m w y x c s} {K : List T → S → Prop} {k : List T → S → R V} (h : ∀ a s, K a s ↔ y = k a s) : TextSpill o m w y x c s K ↔ y = Then (textSpill o m x c w s) k := by
  unfold textSpill; simp only [bind_run, ask_run, tryElse_run, then_then, then_else, pure_run, then_ok]
  exact quad_iff fun _ _ _ _ => or_iff (fun _ _ => told_iff_ fun _ _ => h _ _) fun _ _ => told_iff_ fun _ _ => h _ _
/-- :1449-1456 -/
def textDesc (mod x : V) (c : List T) : M (List T) := do
  let (n, _, _, v) ← quad x
  let t ← told "self.docdata" [v, n, mod]
  return c ++ [t]
def TextDesc (mod : V) (w : World) (y : R V) (x : V) (c : List T) (s : S) (K : List T → S → Prop) : Prop := IsQuad x s y fun n _ _ v => Told "self.docdata" [v, n, mod] w s y fun t s => K (c ++ [t]) s
theorem textDesc_iff {m w y x c s} {K : List T → S → Prop} {k : List T → S → R V} (h : ∀ a s, K a s ↔ y = k a s) : TextDesc m w y x c s K ↔ y = Then (textDesc m x c w s) k := by
  unfold textDesc; simp only [bind_run, then_then, pure_run, then_ok]; exact quad_iff fun _ _ _ _ => told_iff_ fun _ _ => h _ _
/-- :1458-1471 -/
def textAttr (o mod x : V) (c : List T) : M (List T) := do
  let (n, _, home, v) ← quad x
  let d ← call "getdoc" [v]
  let z ← tryX (call "getattr" [o, n]) ["AttributeError"] fun _ => do call "getitem" [← readP home "__dict__", n]
  let t ← text (← call "self.docother" [z, n, mod] [(cs "maxlen", .int 70), (cs "doc", d)])
  return c ++ [t ++ [10]]
/-- An attribute that is not there is taken from the `__dict__` of the class that has it. The documentation is that of the entry. -/
def TextAttr (o mod : V) (w : World) (y : R V) (x : V) (c : List T) (s : S) (K : List T → S → Prop) : Prop := IsQuad x s y fun n _ home v => On (w.ask "getdoc" [v] s) y fun d s =>
  let Shown (z : V) (s : S) : Prop := On (w.ask "self.docother" [z, n, mod] s [(cs "maxlen", .int 70), (cs "doc", d)]) y fun t s => IsText t s y fun t => K (c ++ [t ++ cs "\n"]) s
  Or (w.ask "getattr" [o, n] s) ["AttributeError"] y (fun _ s => ReadP home "__dict__" w s y fun e s => On (w.ask "getitem" [e, n] s) y Shown) Shown
theorem textAttr_iff {o m w y x c s} {K : List T → S → Prop} {k : List T → S → R V} (h : ∀ a s, K a s ↔ y = k a s) : TextAttr o m w y x c s K ↔ y = Then (textAttr o m x c w s) k := by
  unfold textAttr; simp only [bind_run, ask_run, try_else, then_then, then_else, pure_run, then_ok]
  exact quad_iff fun _ _ _ _ => on_iff fun _ _ => or_iff (fun _ _ => readP_iff fun _ _ => on_iff fun _ _ => on_iff fun _ _ => isText_iff fun _ => h _ _) fun _ _ => on_iff fun _ _ => isText_iff fun _ => h _ _
def textTag (o c : V) : M T := if c = o then return cs "defined here" else do let l ← told "classname" [c, ← readP o "__module__"]; return cs "inherited from " ++ l
def TextTag (o c : V) (w : World) (s : S) (y : R V) (K : T → S → Prop) : Prop := (c = o → K (cs "defined here") s) ∧ (¬c = o → ReadP o "__module__" w s y fun m s => Told "classname" [c, m] w s y fun l s => K (cs "inherited from " ++ l) s)
theorem textTag_iff {o c w s y} {K : T → S → Prop} {k : T → S → R V} (h : ∀ a s, K a s ↔ y = k a s) : TextTag o c w s y K ↔ y = Then (textTag o c w s) k := by
  unfold textTag; simp only [bind_run, ite_run, then_then, then_ite, pure_run, then_ok]; exact if_iff (h _ _) (readP_iff fun _ _ => told_iff_ fun _ _ => h _ _)
/-- One round of `while attrs:` -/
def textRound (o mod : V) (r : V × List V) (c : Sheet) : M Sheet := do
  if o ≠ .meth (cs "object") ∧ r.1 = .meth (cs "object") then return c else
    let tag ← textTag o r.1
    let (_, l) ← pair (← sortAttrs (V.list r.2) o)
    let l ← listM l
    let c ← textGroup (textSpill o mod) (cs "Methods " ++ (tag ++ cs ":\n")) "method" l c
    let c ← textGroup (textSpill o mod) (cs "Class methods " ++ (tag ++ cs ":\n")) "class method" l c
    let c ← textGroup (textSpill o mod) (cs "Static methods " ++ (tag ++ cs ":\n")) "static method" l c
    let c ← textGroup (textDesc mod) (cs "Readonly properties " ++ (tag ++ cs ":\n")) "readonly property" l c
    let c ← textGroup (textDesc mod) (cs "Data descriptors " ++ (tag ++ cs ":\n")) "data descriptor" l c
    let c ← textGroup (textAttr o mod) (cs "Data and other attributes " ++ (tag ++ cs ":\n")) "data" l c
    if (l.all fun x => kinds.any fun k => kindIs k x) = true then return c else raise assertX
/-- The attributes of `object` are not shown but for `object` itself. The attributes of a class are sorted, and shown by their kind; one of another kind is an AssertionError behind all calls. -/
def TextRound (o mod : V) (w : World) (y : R V) (r : V × List V) (c : Sheet) (s : S) (K : Sheet → S → Prop) : Prop :=
  (o ≠ .meth (cs "object") ∧ r.1 = .meth (cs "object") → K c s) ∧ (¬(o ≠ .meth (cs "object") ∧ r.1 = .meth (cs "object")) → TextTag o r.1 w s y fun tag s => Step (SortAttrsAt (V.list r.2) o w s) y fun q s => IsPair q s y fun _ l => IsList l s y fun l =>
    TextGroup (TextSpill o mod w y) (cs "Methods " ++ (tag ++ cs ":\n")) "method" l c s fun c s => TextGroup (TextSpill o mod w y) (cs "Class methods " ++ (tag ++ cs ":\n")) "class method" l c s fun c s => TextGroup (TextSpill o mod w y) (cs "Static methods " ++ (tag ++ cs ":\n")) "static method" l c s fun c s =>
    TextGroup (TextDesc mod w y) (cs "Readonly properties " ++ (tag ++ cs ":\n")) "readonly property" l c s fun c s => TextGroup (TextDesc mod w y) (cs "Data descriptors " ++ (tag ++ cs ":\n")) "data descriptor" l c s fun c s => TextGroup (TextAttr o mod w y) (cs "Data and other attributes " ++ (tag ++ cs ":\n")) "data" l c s fun c s =>
    ((∀ x ∈ l, ∃ k ∈ ["method", "class method", "static method", "readonly property", "data descriptor", "data"], ∃ n h v, x.members = some [n, .str (cs k), h, v]) → K c s) ∧
    ((¬∀ x ∈ l, ∃ k ∈ ["method", "class method", "static method", "readonly property", "data descriptor", "data"], ∃ n h v, x.members = some [n, .str (cs k), h, v]) → y = (.error (builtinX "AssertionError" [] []), s)))
theorem textRound_iff {o m w y r c s} {K : Sheet → S → Prop} {k : Sheet → S → R V} (h : ∀ a s, K a s ↔ y = k a s) : TextRound o m w y r c s K ↔ y = Then (textRound o m r c w s) k := by
  have e : ∀ l : List V, (∀ x ∈ l, ∃ k ∈ ["method", "class method", "static method", "readonly property", "data descriptor", "data"], ∃ n h v, x.members = some [n, .str (cs k), h, v]) ↔ (l.all fun x => kinds.any fun k => kindIs k x) = true := fun l => by
    simp only [List.all_eq_true, List.any_eq_true, kindIs_iff]; exact Iff.rfl
  unfold textRound TextRound; simp only [bind_run, ite_run, then_then, then_ite, pure_run, then_ok, e]
  refine if_iff (h _ _) (textTag_iff fun _ _ => step_iff (fun _ => sortAttrs_iff) fun _ _ => isPair_iff fun _ _ => isList_iff fun _ => ?_)
  refine textGroup_iff (fun _ _ _ _ _ h => textSpill_iff h) fun _ _ => textGroup_iff (fun _ _ _ _ _ h => textSpill_iff h) fun _ _ => textGroup_iff (fun _ _ _ _ _ h => textSpill_iff h) fun _ _ => ?_
  exact textGroup_iff (fun _ _ _ _ _ h => textDesc_iff h) fun _ _ => textGroup_iff (fun _ _ _ _ _ h => textDesc_iff h) fun _ _ => textGroup_iff (fun _ _ _ _ _ h => textAttr_iff h) fun _ _ => if_iff (h _ _) Iff.rfl
def textClassEnd (title : T) (l : List T) : M V :=
  if joinC 10 l = [] then return .str (title ++ [10]) else do
    let i ← told "self.indent" [.str (Pdb.rstrip (joinC 10 l)), st " |  "]
    return .str (title ++ (10 :: (i ++ [10])))
def TextClassEnd (title : T) (l : List T) (w : World) (s : S) (y : R V) : Prop := (joinC 10 l = [] → y = (.ok (.str (title ++ cs "\n")), s)) ∧
  (¬joinC 10 l = [] → ∀ u, Stripped (joinC 10 l) u → Told "self.indent" [.str u, .str (cs " |  ")] w s y fun i s => y = (.ok (.str (title ++ (cs "\n" ++ (i ++ cs "\n")))), s))
theorem textClassEnd_iff {t l w s y} : TextClassEnd t l w s y ↔ y = textClassEnd t l w s := by
  unfold textClassEnd TextClassEnd; simp only [bind_run, ite_run, the_iff fun _ => stripped_iff]; exact if_iff Iff.rfl (told_iff_ fun _ _ => Iff.rfl)
def textClass (o name mod : V) : M V := do
  let realname ← text (← readP o "__name__")
  let name ← orName name realname
  let bases ← listM (← readP o "__bases__")
  let m ← readP o "__module__"
  let t ← textClassTitle name realname
  let b ← textBases m bases
  let l ← textDecl o name
  let mro ← listM (← call "inspect.getmro" [o])
  let l ← textMro m mro l
  let l ← textSubclasses o l
  let attrs ← fold (shownStep o) (← listM (← call "classify_class_attrs" [o])) []
  let c ← fold (textRound o mod) (rounds (mro.length + attrs.length) mro attrs) (l, false)
  textClassEnd (t ++ b) c.1
/-- All further arguments are not looked at. -/
def textClassA (o : V) (name mod : Option V) (_ignored : List V) : M V := textClass o (dflt name .none) (dflt mod .none)
/-- The title with the bases, the arguments, the documentation, the mro, the built-in subclasses, and the classes with their attributes -/
def TextClassAt (o name mod : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "__name__" w s y fun r s => IsText r s y fun realname => OrName name realname s y fun name => ReadP o "__bases__" w s y fun b s => IsList b s y fun bases => ReadP o "__module__" w s y fun m s =>
  TextClassTitle name realname w s y fun t s => TextBases m bases w s y fun b s => TextDecl o name w s y fun l s => On (w.ask "inspect.getmro" [o] s) y fun r s => IsList r s y fun mro => TextMro m mro l w s y fun l s => TextSubclasses o l w s y fun l s =>
  On (w.ask "classify_class_attrs" [o] s) y fun a s => IsList a s y fun a => Fold (ShownStep o w y) (fun attrs s => ∀ r, Rounds mro attrs r → Fold (TextRound o mod w y) (fun c s => TextClassEnd (t ++ b) c.1 w s y) r (l, false) s) a [] s
theorem textClass_iff {o n m w s y} : TextClassAt o n m w s y ↔ y = textClass o n m w s := by
  unfold textClass TextClassAt; simp only [bind_run, ask_run, the_iff fun r => rounds_iff _ _ _ r (Nat.le_refl _)]
  exact readP_iff fun _ _ => isText_iff fun _ => orName_iff fun _ => readP_iff fun _ _ => isList_iff fun _ => readP_iff fun _ _ => textClassTitle_iff fun _ _ => textBases_iff fun _ _ => textDecl_iff fun _ _ => on_iff fun _ _ => isList_iff fun _ => textMro_iff fun _ _ =>
    textSubclasses_iff fun _ _ => on_iff fun _ _ => isList_iff fun _ => fold_iff (P := ShownStep o w y) (f := shownStep o) (fun _ _ _ _ _ h => shownStep_iff h) (fun _ _ =>
      fold_iff (P := TextRound o _ w y) (f := textRound o _) (fun _ _ _ _ _ h => textRound_iff h) (fun _ _ => textClassEnd_iff) _ _ _) _ _ _
end PyLean.TextLibs.Pdb.Out.Dt.Pd
