import PyLean.TextLibs.Pyd.Class

/-! Lib/pydoc.py: TextRepr and the short methods of TextDoc (:1193-1264, 1517-1624, 1626-1629), with the laws. The other functions of the module and the methods of self are calls; those of self give texts. -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-! ### TextRepr (:1193-1223) -/
def textReprInit : M V := do
  let _ ← call "Repr.__init__" [me]
  puts [(cs "self.maxlist", .int 20), (cs "self.maxtuple", .int 20), (cs "self.maxdict", .int 10), (cs "self.maxstring", .int 100), (cs "self.maxother", .int 100)]
  return .none
theorem textReprInit_iff {w s y} : HtmlReprInitAt w s y ↔ y = textReprInit w s := by unfold textReprInit; simp only [bind_run, ask_run]; exact on_iff fun _ _ => Iff.rfl
/-- `cram(stripid(repr(x)), self.n)` -/
def shortText (n : String) (x : V) : M V := do
  let t ← reprM x
  let m ← getA (cs n) "TextRepr"
  cram (.str (stripT t)) m
def textRepr1 (x level : V) : M V := do
  if (← call "hasattr" [← call "type" [x], st "__name__"]).truth = true then
    let n ← asText (← readP (← call "type" [x]) "__name__") "split"
    let name := V.str (cs "repr_" ++ joinC 95 (wordsOf (n.length + 1) n))
    if (← call "hasattr" [me, name]).truth = true then call "call" [← call "getattr" [me, name], x, level] else shortText "self.maxother" x
  else shortText "self.maxother" x
def ShortText (n : String) (x : V) (w : World) (s : S) (y : R V) : Prop := Repr x w s y fun t s => ∀ u, StripT t u → Get s n "TextRepr" y fun m => CramAt (.str u) m s y
theorem shortText_iff {n x w s y} : ShortText n x w s y ↔ y = shortText n x w s := by
  unfold shortText ShortText; simp only [bind_run, the_iff fun _ => stripT_iff]; exact repr_iff fun _ _ => get_iff fun _ => cram_iff
/-- The method `repr_` with the name of the type, whose words are joined by `_`, writes x when there is one; else the repr of x without its id, cut to maxother. -/
def TextRepr1At (x level : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "type" [x] s) y fun c s => On (w.ask "hasattr" [c, .str (cs "__name__")] s) y fun b s =>
  (b.truth = true → On (w.ask "type" [x] s) y fun c s => ReadP c "__name__" w s y fun n s => AsText n "split" s y fun n => ∀ ws, Words ws n →
    On (w.ask "hasattr" [me, .str (cs "repr_" ++ joinC 95 ws)] s) y fun h s => (h.truth = true → On (w.ask "getattr" [me, .str (cs "repr_" ++ joinC 95 ws)] s) y fun m s => y = w.ask "call" [m, x, level] s) ∧ (¬h.truth = true → ShortText "self.maxother" x w s y)) ∧
  (¬b.truth = true → ShortText "self.maxother" x w s y)
theorem textRepr1_iff {x l w s y} : TextRepr1At x l w s y ↔ y = textRepr1 x l w s := by
  unfold textRepr1 TextRepr1At; simp only [bind_run, ite_run, ask_run, the_iff (words_iff _ _ (Nat.lt_succ_self _))]
  exact on_iff fun _ _ => on_iff fun _ _ => if_iff (on_iff fun _ _ => readP_iff fun _ _ => asText_iff fun _ => on_iff fun _ _ => if_iff (on_iff fun _ _ => Iff.rfl) shortText_iff) shortText_iff
def textReprString (x : V) : M V := do
  let test ← text (← cram x (← getA (cs "self.maxstring") "TextRepr"))
  let rep := UnicodeObj.unicodeRepr test
  if raw test rep then return .str (114 :: rep.head?.toList ++ (test ++ rep.head?.toList)) else return .str rep
/-- A text with backslashes whose repr has only double ones is written raw, between the quote of the repr; any other one as its repr. -/
def TextReprStringAt (x : V) (s : S) (y : R V) : Prop := Get s "self.maxstring" "TextRepr" y fun m => Step (CramAt x m s) y fun c s => IsText c s y fun test =>
  let rep := UnicodeObj.unicodeRepr test
  let Raw : Prop := 92 ∈ test ∧ ∀ ls, Split [92, 92] rep ls → ¬92 ∈ joinS [] ls
  (Raw → ∀ q, q = rep.take 1 → y = (.ok (.str (cs "r" ++ q ++ (test ++ q))), s)) ∧ (¬Raw → y = (.ok (.str rep), s))
theorem textReprString_iff {x w s y} : TextReprStringAt x s y ↔ y = textReprString x w s := by
  unfold textReprString TextReprStringAt; simp only [bind_run, ite_run, raw_iff, forall_eq]
  refine get_iff fun _ => step_iff (fun _ => cram_iff) fun _ _ => isText_iff fun test => if_iff ?_ Iff.rfl
  have : (UnicodeObj.unicodeRepr test).head?.toList = (UnicodeObj.unicodeRepr test).take 1 := by cases UnicodeObj.unicodeRepr test <;> rfl
  rw [this]; exact Iff.rfl
def textReprInstance (x : V) : M V := tryX (shortText "self.maxstring" x) ["BaseException"] fun _ => do pct "<" (← classOf x) " instance>"
/-- Any exception gives the name of the class. -/
def TextReprInstanceAt (x : V) (w : World) (s : S) (y : R V) : Prop := Tried (ShortText "self.maxstring" x w s) ["BaseException"] y (fun _ s => ClassOf x w s y fun n s => Pct "<" n " instance>" w s y) fun v s => y = (.ok v, s)
theorem textReprInstance_iff {x w s y} : TextReprInstanceAt x w s y ↔ y = textReprInstance x w s := by
  unfold textReprInstance; simp only [try_else, bind_run]
  exact tried_iff (fun _ => shortText_iff) (fun _ _ => classOf_iff fun _ _ => pct_iff) fun _ _ => Iff.rfl

/-! ### bold, indent, section (:1233-1246, 1628-1629) -/
def noIter (v : V) : X := typeX (cs "'" ++ (typeName v ++ cs "' object is not iterable"))
def bold (t : V) : M V := do let t ← textOr t noIter; return .str (t.flatMap fun c => [c, 8, c])
/-- Each character stands twice, with a backspace between. -/
def Struck : T → T → Prop
  | [], r => r = []
  | c :: t, r => ∃ q, r = c :: 8 :: c :: q ∧ Struck t q
theorem struck_iff : ∀ {t r}, Struck t r ↔ r = t.flatMap fun c => [c, 8, c]
  | [], _ => Iff.rfl
  | c :: t, r => ⟨fun ⟨q, e, h⟩ => by rw [e, struck_iff.1 h]; rfl, fun e => ⟨_, e, struck_iff.2 rfl⟩⟩
def BoldAt (t : V) (s : S) (y : R V) : Prop := TextOr t (fun v => typeX (cs "'" ++ (typeName v ++ cs "' object is not iterable"))) s y fun t => ∀ r, Struck t r → y = (.ok (.str r), s)
theorem bold_iff {t w s y} : BoldAt t s y ↔ y = bold t w s := by unfold bold BoldAt; simp only [bind_run, the_iff fun _ => struck_iff]; exact textOr_iff fun _ => Iff.rfl
/-- The text is not looked at. -/
def plainBold (t : V) : M V := return t
def noPlus (v : V) : X := typeX (cs "unsupported operand type(s) for +: '" ++ (typeName v ++ cs "' and 'str'"))
def indent (t pre : V) : M V := if t.truth = true then do
    let t ← asText t "split"
    let p ← textOr pre noPlus
    return .str (joinC 10 ((splitC 10 t).map fun l => Pdb.rstrip (p ++ l)))
  else return .str []
def indentA (t : V) (pre : Option V) : M V := indent t (dflt pre (st "    "))
/-- Each member of the second list belongs to that of the first. -/
def Each2 {A : Type} (P : A → T → Prop) : List A → List T → Prop
  | [], r => r = []
  | l :: ls, r => ∃ x q, r = x :: q ∧ P l x ∧ Each2 P ls q
theorem each2_iff {A : Type} {P : A → T → Prop} {f : A → T} (h : ∀ l x, P l x ↔ x = f l) : ∀ {ls r}, Each2 P ls r ↔ r = ls.map f
  | [], _ => Iff.rfl
  | l :: ls, r => ⟨fun ⟨x, q, e, h1, h2⟩ => by rw [e, (h _ _).1 h1, (each2_iff h).1 h2]; rfl, fun e => ⟨_, _, e, (h _ _).2 rfl, (each2_iff h).2 rfl⟩⟩
/-- The prefix stands in front of each line, an empty one too, and then the blanks at its end go away. -/
def IndentAt (t pre : V) (s : S) (y : R V) : Prop := (t.truth = true → AsText t "split" s y fun t => TextOr pre (fun v => typeX (cs "unsupported operand type(s) for +: '" ++ (typeName v ++ cs "' and 'str'"))) s y fun p =>
  ∀ ls, Parts 10 t ls → ∀ rs, Each2 (fun l r => Stripped (p ++ l) r) ls rs → y = (.ok (.str (joinC 10 rs)), s)) ∧ (¬t.truth = true → y = (.ok (.str []), s))
theorem indent_iff {t p w s y} : IndentAt t p s y ↔ y = indent t p w s := by
  unfold indent IndentAt; simp only [bind_run, ite_run, the_iff fun _ => parts_iff]
  exact if_iff (asText_iff fun _ => textOr_iff fun p => by rw [the_iff fun _ => each2_iff (f := fun l => Pdb.rstrip (p ++ l)) fun _ _ => stripped_iff]; exact Iff.rfl) Iff.rfl
def textSection (title contents : V) : M V := do
  let t ← told "self.indent" [contents]
  let b ← told "self.bold" [title]
  return .str (b ++ (10 :: (Pdb.rstrip t ++ [10, 10])))
def TextSectionAt (title contents : V) (w : World) (s : S) (y : R V) : Prop := Told "self.indent" [contents] w s y fun t s => ∀ u, Stripped t u → Told "self.bold" [title] w s y fun b s => y = (.ok (.str (b ++ (cs "\n" ++ (u ++ cs "\n\n")))), s)
theorem textSection_iff {t c w s y} : TextSectionAt t c w s y ↔ y = textSection t c w s := by
  unfold textSection TextSectionAt; simp only [bind_run, the_iff fun _ => stripped_iff]; exact told_iff_ fun _ _ => told_iff_ fun _ _ => Iff.rfl

/-! ### formattree (:1250-1264) -/
def textTreeGo (modname parent : V) (pre : T) : List V → T → Option V → M V
  | [], r, _ => return .str r
  | e :: l, r, c => match tupleOf e with
    | some [c, bases] => do
      let k ← told "classname" [c, modname]
      match tupleOf bases with
      | none => raise badShape
      | some bs =>
        let ps ← (if bs ≠ [] ∧ bs ≠ [parent] then do return cs "(" ++ (joinT (cs ", ") (← genTexts (tellAll "classname" [modname] bs [])) ++ cs ")") else return [])
        textTreeGo modname parent pre l (r ++ (pre ++ (k ++ (ps ++ cs "\n")))) (some c)
    | some _ => raise badShape
    | none => if e.members = none then textTreeGo modname parent pre l r c else match c with
      | none => raise unboundX
      | some k => do
        let t ← told "self.formattree" [e, modname, k, .str (pre ++ cs "    ")]
        textTreeGo modname parent pre l (r ++ t) c
def textTree (tree modname parent pre : V) : M V := do
  let l ← listM tree
  let p ← text pre
  textTreeGo modname parent p l [] none
def textTreeA (tree modname : V) (parent pre : Option V) : M V := textTree tree modname (dflt parent .none) (dflt pre (st ""))
/-- A pair is a class with its bases, which are written when there are any others than the parent (their names come from a generator, where a StopIteration is a RuntimeError); a list has the classes below the last one, four blanks further, and is an error when there is none. -/
def TextTreeGo (modname parent : V) (pre : T) (w : World) (y : R V) : List V → T → Option V → S → Prop
  | [], r, _, s => y = (.ok (.str r), s)
  | e :: l, r, c, s =>
    (∀ c bases, tupleOf e = some [c, bases] → Told "classname" [c, modname] w s y fun k s => (tupleOf bases = none → y = (.error badShape, s)) ∧ ∀ bs, tupleOf bases = some bs →
      let On_ (ps : T) (s : S) : Prop := TextTreeGo modname parent pre w y l (r ++ (pre ++ (k ++ (ps ++ cs "\n")))) (some c) s
      (bs ≠ [] ∧ bs ≠ [parent] → GenTexts (fun x K => TellAll "classname" [modname] w x K bs [] s) y fun ps s => On_ (cs "(" ++ (joinS (cs ", ") ps ++ cs ")")) s) ∧ (¬(bs ≠ [] ∧ bs ≠ [parent]) → On_ [] s)) ∧
    (∀ x, tupleOf e = some x → x.length ≠ 2 → y = (.error badShape, s)) ∧
    (tupleOf e = none → (e.members = none → TextTreeGo modname parent pre w y l r c s) ∧ (¬e.members = none →
      (c = none → y = (.error (builtinX "UnboundLocalError" ["NameError"] (cs "cannot access local variable 'c' where it is not associated with a value")), s)) ∧
      ∀ k, c = some k → Told "self.formattree" [e, modname, k, .str (pre ++ cs "    ")] w s y fun t s => TextTreeGo modname parent pre w y l (r ++ t) c s))
def TextTreeAt (tree modname parent pre : V) (w : World) (s : S) (y : R V) : Prop := IsList tree s y fun l => IsText pre s y fun p => TextTreeGo modname parent p w y l [] none s
theorem textTreeGo_iff {m p q w y} : ∀ l r c s, TextTreeGo m p q w y l r c s ↔ y = textTreeGo m p q l r c w s
  | [], _, _, _ => Iff.rfl
  | e :: l, r, c, s => by
    unfold TextTreeGo textTreeGo
    cases tupleOf e with
    | none =>
      simp only [reduceCtorEq, false_implies, implies_true, true_and, true_implies, ite_run]
      refine if_iff (textTreeGo_iff l r c s) ?_
      cases c with
      | none => simp only [reduceCtorEq, false_implies, implies_true, and_true, true_implies]; exact Iff.rfl
      | some k => simp only [Option.some.injEq, forall_eq', reduceCtorEq, false_implies, true_and, bind_run]; exact told_iff_ fun _ _ => textTreeGo_iff l _ _ _
    | some x =>
      match x with
      | [] => simp only [Option.some.injEq, reduceCtorEq, false_implies, implies_true, true_and, forall_eq', and_true]; exact ⟨fun h => h (by simp), fun h _ => h⟩
      | [a] => simp only [Option.some.injEq, List.cons.injEq, reduceCtorEq, and_false, false_implies, implies_true, true_and, forall_eq', and_true]; exact ⟨fun h => h (by simp), fun h _ => h⟩
      | a :: b :: d :: t => simp only [Option.some.injEq, List.cons.injEq, reduceCtorEq, and_false, false_implies, implies_true, true_and, forall_eq', and_true]; exact ⟨fun h => h (by simp), fun h _ => h⟩
      | [a, b] =>
        have e2 : (∀ x, some [a, b] = some x → x.length ≠ 2 → y = (.error badShape, s)) ↔ True := ⟨fun _ => trivial, fun _ x h n => by cases h; exact absurd rfl n⟩
        have e3 : ∀ (P : V → V → Prop), (∀ c bases, some [a, b] = some [c, bases] → P c bases) ↔ P a b := fun P => ⟨fun h => h a b rfl, fun h _ _ q => by cases q; exact h⟩
        rw [e2, e3]
        simp only [reduceCtorEq, false_implies, and_true, bind_run]
        refine told_iff_ fun k s => ?_
        cases tupleOf b with
        | none => simp only [reduceCtorEq, false_implies, implies_true, and_true, true_implies]; exact Iff.rfl
        | some bs =>
          simp only [Option.some.injEq, forall_eq', reduceCtorEq, false_implies, true_and, bind_run, ite_run, then_ite, then_then, pure_run, then_ok]
          exact if_iff (genTexts_iff (fun _ _ _ h => tellAll_iff h _ _ _) fun _ _ => textTreeGo_iff l _ _ _) (textTreeGo_iff l _ _ _)
theorem textTree_iff {t m p q w s y} : TextTreeAt t m p q w s y ↔ y = textTree t m p q w s := by unfold textTree; simp only [bind_run]; exact isList_iff fun _ => isText_iff fun _ => textTreeGo_iff _ _ _ _

/-! ### formatvalue, docdata, docother (:1517-1519, 1595-1624) -/
def textValue (o : V) : M V := do let t ← told "self.repr" [o]; return .str (61 :: t)
def TextValueAt (o : V) (w : World) (s : S) (y : R V) : Prop := Told "self.repr" [o] w s y fun t s => y = (.ok (.str (cs "=" ++ t)), s)
theorem textValue_iff {o w s y} : TextValueAt o w s y ↔ y = textValue o w s := by unfold textValue; rw [bind_run]; exact told_iff_ fun _ _ => Iff.rfl
def textData (o name : V) : M V := do
  let a ← (if Full name then do return (← told "self.bold" [name]) ++ [10] else return [])
  let doc ← call "getdoc" [o]
  let b ← (if doc.truth = true then do return (← told "self.indent" [doc]) ++ [10] else return [])
  return .str (a ++ b)
/-- mod, cl and all further arguments are not looked at. -/
def textDataA (o : V) (name _mod _cl : Option V) (_ignored : List V) : M V := textData o (dflt name .none)
def Documented (o : V) (a : T) (w : World) (s : S) (y : R V) : Prop := On (w.ask "getdoc" [o] s) y fun d s => (d.truth = true → Told "self.indent" [d] w s y fun t s => y = (.ok (.str (a ++ (t ++ cs "\n"))), s)) ∧ (¬d.truth = true → y = (.ok (.str (a ++ [])), s))
def TextDataAt (o name : V) (w : World) (s : S) (y : R V) : Prop := (Full name → Told "self.bold" [name] w s y fun b s => Documented o (b ++ cs "\n") w s y) ∧ (¬Full name → Documented o [] w s y)
theorem textData_iff {o n w s y} : TextDataAt o n w s y ↔ y = textData o n w s := by
  unfold textData; simp only [bind_run, ite_run, ask_run, then_ite, then_then, pure_run, then_ok]
  have h : ∀ {a s}, Documented o a w s y ↔ y = Then (w.ask "getdoc" [o] s) fun d s => if d.truth = true then Then (told "self.indent" [d] w s) (fun t s => (.ok (.str (a ++ (t ++ [10]))), s)) else (.ok (.str (a ++ [])), s) := fun {_ _} =>
    on_iff fun _ _ => if_iff (told_iff_ fun _ _ => Iff.rfl) Iff.rfl
  exact if_iff (told_iff_ fun _ _ => h) h
/-- What docother gets behind the object -/
structure Oth (α : Type) where
  name : α
  mod : α
  parent : α
  maxlen : α
  doc : α
def nameText (name : V) : M T := if Full name then text name else return []
/-- `t[:chop] + '...'` for a line of name, ` = ` and t that is longer than maxlen -/
def cutLine (n t : T) (maxlen : V) : M T := match numOf maxlen with
  | some m =>
    let len : Int := (if n = [] then 0 else (n.length : Int) + 3) + t.length
    return if m ≠ 0 ∧ m < len then t.take (t.length - (len - m).toNat) ++ cs "..." else t
  | none => if maxlen = .none then return t else raise badShape
def otherEnd (o doc : V) (l : T) : M V := do
  let doc ← (if Full doc then return doc else call "getdoc" [o])
  if Full doc then
    let d ← strM doc
    let i ← told "self.indent" [.str d]
    return .str (l ++ (10 :: (i ++ [10])))
  else return .str l
def textOther (o name maxlen doc : V) : M V := do
  let t ← told "self.repr" [o]
  let n ← nameText name
  let t ← cutLine n t maxlen
  let l ← (if n = [] then return t else do return (← told "self.bold" [.str n]) ++ (cs " = " ++ t))
  otherEnd o doc l
/-- mod, parent and all further arguments are not looked at. -/
def textOtherA (o : V) (a : Oth (Option V)) (_ignored : List V) : M V := textOther o (dflt a.name .none) (dflt a.maxlen .none) (dflt a.doc .none)
/-- The line is cut when it is longer than a maxlen that is not 0: as many characters as it is too long go away at the end of the text of the object, and three dots stand there. -/
def CutLine (n t : T) (maxlen : V) (s : S) (y : R V) (K : T → Prop) : Prop :=
  (∀ m, numOf maxlen = some m → ∀ len : Int, (n = [] → len = t.length) ∧ (¬n = [] → len = n.length + 3 + t.length) →
    (m ≠ 0 ∧ m < len → (∀ a b, t = a ++ b → (b.length : Int) = len - m → K (a ++ cs "...")) ∧ ((t.length : Int) < len - m → K (cs "..."))) ∧ (¬(m ≠ 0 ∧ m < len) → K t)) ∧
  (numOf maxlen = none → (maxlen = .none → K t) ∧ (¬maxlen = .none → y = (.error badShape, s)))
theorem cutLine_iff {n t m w s y} {K : T → Prop} {k : T → S → R V} (h : ∀ t, K t ↔ y = k t s) : CutLine n t m s y K ↔ y = Then (cutLine n t m w s) k := by
  unfold CutLine cutLine
  cases numOf m with
  | none => simp only [reduceCtorEq, false_implies, implies_true, true_and, true_implies, ite_run, then_ite]; exact if_iff (h _) Iff.rfl
  | some m =>
    simp only [Option.some.injEq, forall_eq', reduceCtorEq, false_implies, and_true]
    show _ ↔ y = k _ s
    rw [← h]
    have e : ∀ len : Int, ((n = [] → len = t.length) ∧ (¬n = [] → len = n.length + 3 + t.length)) ↔ len = (if n = [] then 0 else (n.length : Int) + 3) + t.length := fun len => by by_cases q : n = [] <;> simp [q]
    rw [the_iff e]
    generalize (if n = [] then 0 else (n.length : Int) + 3) + (t.length : Int) = len
    by_cases q : m ≠ 0 ∧ m < len
    · simp only [if_pos q, q, not_true_eq_false, false_implies, and_true, ne_eq, not_false_eq_true, true_implies]
      by_cases z : (t.length : Int) < len - m
      · have e1 : t.take (t.length - (len - m).toNat) = [] := by rw [show t.length - (len - m).toNat = 0 by omega]; rfl
        rw [e1]
        refine ⟨fun l => l.2 z, fun l => ⟨fun a b e2 e3 => ?_, fun _ => l⟩⟩
        subst e2; rw [List.length_append] at z; omega
      · constructor
        · intro l
          exact l.1 _ (t.drop (t.length - (len - m).toNat)) (List.take_append_drop _ _).symm (by rw [List.length_drop]; omega)
        · intro l; refine ⟨fun a b e2 e3 => ?_, fun q => absurd q z⟩
          subst e2
          rw [List.length_append, show a.length + b.length - (len - m).toNat = a.length by omega, List.take_left] at l; exact l
    · rw [if_neg q]; simp only [q, not_false_eq_true, false_implies, true_and, true_implies]
def NameText (name : V) (s : S) (y : R V) (K : T → Prop) : Prop := (Full name → IsText name s y K) ∧ (¬Full name → K [])
/-- The line, and the documentation that is given, or else that of the object, below it -/
def OtherEnd (o doc : V) (l : T) (w : World) (s : S) (y : R V) : Prop :=
  let End (d : V) (s : S) : Prop := (Full d → Str d w s y fun d s => Told "self.indent" [.str d] w s y fun i s => y = (.ok (.str (l ++ (cs "\n" ++ (i ++ cs "\n")))), s)) ∧ (¬Full d → y = (.ok (.str l), s))
  (Full doc → End doc s) ∧ (¬Full doc → On (w.ask "getdoc" [o] s) y End)
def TextOtherAt (o name maxlen doc : V) (w : World) (s : S) (y : R V) : Prop := Told "self.repr" [o] w s y fun t s => NameText name s y fun n => CutLine n t maxlen s y fun t =>
  (n = [] → OtherEnd o doc t w s y) ∧ (¬n = [] → Told "self.bold" [.str n] w s y fun b s => OtherEnd o doc (b ++ (cs " = " ++ t)) w s y)
theorem otherEnd_iff {o d l w s y} : OtherEnd o d l w s y ↔ y = otherEnd o d l w s := by
  unfold otherEnd; simp only [bind_run, ite_run, ask_run, then_ite, pure_run, then_ok]
  have e : ∀ (d : V) (s : S), ((Full d → Str d w s y fun d s => Told "self.indent" [.str d] w s y fun i s => y = (.ok (.str (l ++ (cs "\n" ++ (i ++ cs "\n")))), s)) ∧ (¬Full d → y = (.ok (.str l), s))) ↔
      y = if Full d then Then (strM d w s) fun d s => Then (told "self.indent" [.str d] w s) fun i s => (.ok (.str (l ++ (10 :: (i ++ [10])))), s) else (.ok (.str l), s) := fun d s =>
    if_iff (str_iff fun _ _ => told_iff_ fun _ _ => Iff.rfl) Iff.rfl
  exact if_iff (e _ _) (on_iff fun _ _ => e _ _)
theorem textOther_iff {o n m d w s y} : TextOtherAt o n m d w s y ↔ y = textOther o n m d w s := by
  unfold textOther nameText; simp only [bind_run, ite_run, then_ite, then_then, pure_run, then_ok]
  refine told_iff_ fun t s => if_iff (isText_iff fun _ => ?_) ?_
  · exact cutLine_iff fun t => if_iff otherEnd_iff (told_iff_ fun b s => otherEnd_iff)
  · exact cutLine_iff fun t => if_iff otherEnd_iff (told_iff_ fun b s => otherEnd_iff)

/-! ### docroutine (:1521-1593) -/
structure RtT (α : Type) where
  name : α
  mod : α
  cl : α
  homecls : α
def RtT.fill (a : RtT (Option V)) : RtT V := ⟨dflt a.name .none, dflt a.mod .none, dflt a.cl .none, dflt a.homecls .none⟩
/-- :1565-1573 -/
def textTitle (o cl : V) (realname name note : T) : M (T × T × Bool) := do
  if name = realname then
    let b ← told "self.bold" [.str realname]
    return (b, note, false)
  else
    let same ← (if cl ≠ .none then do return decide ((← call "inspect.getattr_static" [cl, .str realname, .nil]) = o) else return false)
    let b ← told "self.bold" [.str name]
    return (b ++ (cs " = " ++ realname), if same = true then (if starts (cs " from ") note then [] else note) else note, same)
/-- For another name the real one stands behind it. When the class has the same function under the real name, a note of the form " from ..." goes away and the documentation is not repeated. -/
def TextTitle (o cl : V) (realname name note : T) (w : World) (s : S) (y : R V) (K : T → T → Bool → S → Prop) : Prop :=
  let Two (note : T) (same : Bool) (s : S) : Prop := Told "self.bold" [.str name] w s y fun b s => K (b ++ (cs " = " ++ realname)) note same s
  (name = realname → Told "self.bold" [.str realname] w s y fun b s => K b note false s) ∧ (¬name = realname → (cl ≠ .none → On (w.ask "inspect.getattr_static" [cl, .str realname, .nil] s) y fun x s =>
      (x = o → ∀ note', ((∃ u, note = cs " from " ++ u) → note' = []) ∧ ((¬∃ u, note = cs " from " ++ u) → note' = note) → Two note' true s) ∧ (¬x = o → Two note false s)) ∧ (¬cl ≠ .none → Two note false s))
theorem textTitle_iff {o c r n t w s y} {K : T → T → Bool → S → Prop} {k : T × T × Bool → S → R V} (hk : ∀ a b c s, K a b c s ↔ y = k (a, b, c) s) : TextTitle o c r n t w s y K ↔ y = Then (textTitle o c r n t w s) k := by
  have e : ∀ note', ((∃ u, t = cs " from " ++ u) → note' = []) ∧ ((¬∃ u, t = cs " from " ++ u) → note' = t) ↔ note' = if starts (cs " from ") t then [] else t := fun note' => by
    have : (∃ u, t = cs " from " ++ u) ↔ starts (cs " from ") t := ⟨fun ⟨u, h⟩ => ⟨u, h.symm⟩, fun ⟨u, h⟩ => ⟨u, h.symm⟩⟩
    rw [this]; by_cases h : starts (cs " from ") t <;> simp [h]
  unfold textTitle TextTitle; simp only [bind_run, ask_run, ite_run, then_then, then_ite, pure_run, then_ok, the_iff e]
  refine if_iff (told_iff_ fun _ _ => hk _ _ _ _) (if_iff (on_iff fun x _ => ?_) (told_iff_ fun _ _ => hk _ _ _ _))
  by_cases q : x = o
  · simp only [q, true_implies, not_true_eq_false, false_implies, and_true, decide_true, if_true]; exact told_iff_ fun _ _ => hk _ _ _ _
  · simp only [q, true_implies, not_false_eq_true, false_implies, true_and, decide_false, reduceCtorEq, if_false]; exact told_iff_ fun _ _ => hk _ _ _ _
/-- :1574-1586 -/
def textSpec (o : V) (realname name title : T) : M (T × T) := do
  if (← call "inspect.isroutine" [o]).truth = true then
    let a ← call "_getargspec" [o]
    if a.truth = true then
      let a ← text a
      if realname = cs "<lambda>" then
        let b ← told "self.bold" [.str name]
        if (← readP o "__annotations__").truth = true then return (b ++ cs " lambda ", orDots a) else return (b ++ cs " lambda ", orDots (a.drop 1).dropLast)
      else return (title, orDots a)
    else return (title, cs "(...)")
  else return (title, cs "(...)")
/-- Without a signature there are dots. For a lambda without annotations the brackets go away. -/
def TextSpec (o : V) (realname name title : T) (w : World) (s : S) (y : R V) (K : T → T → S → Prop) : Prop :=
  let Out_ (title a : T) (s : S) : Prop := (a = [] → K title (cs "(...)") s) ∧ (¬a = [] → K title a s)
  On (w.ask "inspect.isroutine" [o] s) y fun b s => (b.truth = true → On (w.ask "_getargspec" [o] s) y fun a s =>
    (a.truth = true → IsText a s y fun a => (realname = cs "<lambda>" → Told "self.bold" [.str name] w s y fun b s => ReadP o "__annotations__" w s y fun n s => (n.truth = true → Out_ (b ++ cs " lambda ") a s) ∧
      (¬n.truth = true → ∀ u, Unwrapped a u → Out_ (b ++ cs " lambda ") u s)) ∧ (¬realname = cs "<lambda>" → Out_ title a s)) ∧ (¬a.truth = true → K title (cs "(...)") s)) ∧ (¬b.truth = true → K title (cs "(...)") s)
theorem textSpec_iff {o r n t w s y} {K : T → T → S → Prop} {k : T × T → S → R V} (hk : ∀ a b s, K a b s ↔ y = k (a, b) s) : TextSpec o r n t w s y K ↔ y = Then (textSpec o r n t w s) k := by
  have e : ∀ t a s, ((a = [] → K t (cs "(...)") s) ∧ (¬a = [] → K t a s)) ↔ y = k (t, orDots a) s := fun t a s => by
    unfold orDots; by_cases h : a = [] <;> simp only [h, if_true, if_false, true_implies, false_implies, not_true_eq_false, not_false_eq_true, true_and, and_true] <;> exact hk _ _ _
  unfold textSpec TextSpec; simp only [bind_run, ask_run, ite_run, then_then, then_ite, pure_run, then_ok, the_iff fun _ => unwrapped_iff]
  exact on_iff fun _ _ => if_iff (on_iff fun _ _ => if_iff (isText_iff fun _ => if_iff (told_iff_ fun _ _ => readP_iff fun _ _ => if_iff (e _ _ _) (e _ _ _)) (e _ _ _)) (hk _ _ _)) (hk _ _ _)
def textRoutineEnd (o cl : V) (realname name note q : T) : M V := do
  let (title, note, skip) ← textTitle o cl realname name note
  let (title, spec) ← textSpec o realname name title
  let decl := q ++ (title ++ (spec ++ note))
  if skip = true then return .str (decl ++ [10])
  else
    let d ← call "getdoc" [o]
    if d.truth = true then
      let i ← told "self.indent" [d]
      return .str (decl ++ (10 :: (Pdb.rstrip i ++ [10])))
    else return .str (decl ++ [10])
def textRoutine (o : V) (a : RtT V) : M V := do
  let realname ← text (← readP o "__name__")
  let name ← orName a.name realname
  let homecls := if a.homecls = .none then a.cl else a.homecls
  let (note, f) ← routineNote "classname" o a.mod a.cl homecls
  let note ← routineFrom "parentname" a.mod homecls realname note f
  let q ← anyOf o ["inspect.iscoroutinefunction", "inspect.isasyncgenfunction"]
  textRoutineEnd o a.cl realname name note (if q = true then cs "async " else [])
def textRoutineA (o : V) (a : RtT (Option V)) : M V := textRoutine o a.fill
/-- The declaration, and below it the documentation unless this is a second name in the class or there is none -/
def TextRoutineEnd (o cl : V) (realname name note q : T) (w : World) (s : S) (y : R V) : Prop :=
  TextTitle o cl realname name note w s y fun title note skip s => TextSpec o realname name title w s y fun title spec s =>
    (skip = true → y = (.ok (.str (q ++ (title ++ (spec ++ note)) ++ cs "\n")), s)) ∧
      (¬skip = true → On (w.ask "getdoc" [o] s) y fun d s => (d.truth = true → Told "self.indent" [d] w s y fun i s => ∀ u, Stripped i u → y = (.ok (.str (q ++ (title ++ (spec ++ note)) ++ (cs "\n" ++ (u ++ cs "\n")))), s)) ∧
        (¬d.truth = true → y = (.ok (.str (q ++ (title ++ (spec ++ note)) ++ cs "\n")), s)))
/-- The class counts as the home when no home is given. -/
def TextRoutineAt (o : V) (a : RtT V) (w : World) (s : S) (y : R V) : Prop := ReadP o "__name__" w s y fun r s => IsText r s y fun realname => OrName a.name realname s y fun name =>
  ∀ homecls, (a.homecls = .none → homecls = a.cl) ∧ (¬a.homecls = .none → homecls = a.homecls) →
  NoteAt "classname" o a.mod a.cl homecls w s y fun note f s => FromAt "parentname" a.mod homecls realname note f w s y fun note s =>
    Asked o w y (TextRoutineEnd o a.cl realname name note (cs "async ") w · y) (TextRoutineEnd o a.cl realname name note [] w · y) ["inspect.iscoroutinefunction", "inspect.isasyncgenfunction"] s
theorem textRoutineEnd_iff {o c r n t q w s y} : TextRoutineEnd o c r n t q w s y ↔ y = textRoutineEnd o c r n t q w s := by
  unfold textRoutineEnd TextRoutineEnd; simp only [bind_run, ask_run, ite_run, the_iff fun _ => stripped_iff]
  exact textTitle_iff fun _ _ _ _ => textSpec_iff fun _ _ _ => if_iff Iff.rfl (on_iff fun _ _ => if_iff (told_iff_ fun _ _ => Iff.rfl) Iff.rfl)
theorem textRoutine_iff {o a w s y} : TextRoutineAt o a w s y ↔ y = textRoutine o a w s := by
  unfold textRoutine TextRoutineAt; simp only [bind_run, ask_run, ite_run, the_iff fun _ => either]
  refine readP_iff fun _ _ => isText_iff fun r => orName_iff fun n => note_iff fun _ _ _ => from_iff fun note _ => ?_
  exact asked_iff (fun _ => by rw [if_pos rfl]; exact textRoutineEnd_iff) (fun _ => by rw [if_neg (by decide)]; exact textRoutineEnd_iff) _ _
end PyLean.TextLibs.Pdb.Out.Dt.Pd
