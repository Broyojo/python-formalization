import PyLean.TextLibs.Pyd.DocBaseWrong

/-! Lib/pydoc.py: pager, render_doc, doc, writedoc and writedocs (:1633-1637, 1709-1788), with the laws. The other functions of the module are calls. -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-! ### pager (:1633-1637) -/
def pager (text title : V) : M V := do
  let p ← call "get_pager"
  set "pydoc.pager" p
  let _ ← call "call" [p, text, title]
  return .none
def pagerA (text : V) (title : Option V) : M V := pager text (dflt title (st ""))
/-- The global name pager is another function from then on, also when this one raises. -/
def PagerAt (text title : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "get_pager" [] s) y fun p s => On (w.ask "call" [p, text, title] (s.put [(cs "pydoc.pager", p)])) y fun _ s => y = (.ok .none, s)
theorem pager_iff {a b w s y} : PagerAt a b w s y ↔ y = pager a b w s := by unfold pager; simp only [bind_run, ask_run, set_run, then_ok]; exact on_iff fun _ _ => on_iff fun _ _ => Iff.rfl

/-! ### `title % desc` for a text desc -/
def allX : X := typeX (cs "not all arguments converted during string formatting (required 0, got 1)")
def fewX : X := typeX (cs "not enough arguments for format string (got 1)")
def strayX (n : Nat) : X := valueX (cs "stray % at position " ++ cs (toString n))
def before (a : T) : Except X T → Except X T | .ok r => .ok (a ++ r) | .error e => .error e
def fill (d : T) : Bool → Nat → T → Except X T
  | used, _, [] => if used = true then .ok [] else .error allX
  | used, n, c :: r => if c = 37 then match r with
      | [] => .error (strayX n)
      | e :: r => if e = 37 then before [37] (fill d used (n + 2) r) else if e = 115 then (if used = true then .error fewX else before d (fill d true (n + 2) r)) else .error badShape
    else before [c] (fill d used (n + 1) r)
/-- What stands from the place n on, when a %s has or has not been there before: %% is one %, the first %s is the text d, and other conversions are outside. -/
inductive Filled (d : T) : Bool → Nat → T → Except X T → Prop
  | all {n} : Filled d true n [] (.ok [])
  | none_ {n} : Filled d false n [] (.error (builtinX "TypeError" [] (cs "not all arguments converted during string formatting (required 0, got 1)")))
  | stray {b n} : Filled d b n [37] (.error (builtinX "ValueError" [] (cs "stray % at position " ++ cs (toString n))))
  | percent {b n r x} : Filled d b (n + 2) r x → Filled d b n (37 :: 37 :: r) (before (cs "%") x)
  | text {n r x} : Filled d true (n + 2) r x → Filled d false n (37 :: 115 :: r) (before d x)
  | few {n r} : Filled d true n (37 :: 115 :: r) (.error (builtinX "TypeError" [] (cs "not enough arguments for format string (got 1)")))
  | other {b n c r} : c ≠ 37 → c ≠ 115 → Filled d b n (37 :: c :: r) (.error badShape)
  | char {b n c r x} : c ≠ 37 → Filled d b (n + 1) r x → Filled d b n (c :: r) (before [c] x)
theorem fill_ok {d} : ∀ {b n t}, Filled d b n t (fill d b n t)
  | b, n, [] => by unfold fill; cases b <;> simp <;> constructor
  | b, n, [c] => by
    unfold fill
    by_cases h : c = 37
    · subst h; simp only [↓reduceIte]; exact .stray
    · rw [if_neg h]; exact .char h fill_ok
  | b, n, c :: e :: r => by
    unfold fill
    by_cases h : c = 37
    · subst h; simp only [↓reduceIte]
      by_cases h1 : e = 37
      · subst h1; rw [if_pos rfl]; exact .percent fill_ok
      · rw [if_neg h1]
        by_cases h2 : e = 115
        · subst h2; rw [if_pos rfl]; cases b
          · exact .text fill_ok
          · exact .few
        · rw [if_neg h2]; exact .other h1 h2
    · rw [if_neg h]; exact .char h fill_ok
theorem fill_one {d b n t x} (h : Filled d b n t x) : x = fill d b n t := by
  induction h with
  | percent _ ih => rw [ih]; conv => rhs; unfold fill
                    rfl
  | text _ ih => rw [ih]; conv => rhs; unfold fill
                 rfl
  | other h1 h2 => unfold fill; simp [h1, h2]
  | char h1 _ ih => rw [ih]; conv => rhs; unfold fill
                    rw [if_neg h1]
  | _ => unfold fill; first | rfl | simp [allX, fewX, strayX, typeX, valueX]
theorem filled_iff {d b n t x} : Filled d b n t x ↔ x = fill d b n t := ⟨fill_one, fun h => h ▸ fill_ok⟩
def modX_ (v : V) : X := typeX (cs "unsupported operand type(s) for %: '" ++ (typeName v ++ cs "' and 'str'"))
def percentM (title : V) (d : T) : M T := match title with
  | .str t => fun _ s => (fill d false 0 t, s)
  | v => if plain v = true then raise (modX_ v) else told "%" [v, .str d]
def PercentAt (title : V) (d : T) (w : World) (s : S) (y : R V) (K : T → S → Prop) : Prop :=
  (∀ t, title = .str t → ∀ r, Filled d false 0 t r → On (r, s) y K) ∧ ((∀ t, title ≠ .str t) → (plain title = true → y = (.error (modX_ title), s)) ∧ (¬plain title = true → Told "%" [title, .str d] w s y K))
theorem percent_iff {v d w s} {y : R V} {K : T → S → Prop} {k : T → S → R V} (h : ∀ t s, K t s ↔ y = k t s) : PercentAt v d w s y K ↔ y = Then (percentM v d w s) k := by
  unfold PercentAt; simp only [the_iff fun _ => filled_iff]
  by_cases q : ∃ t, v = .str t
  · obtain ⟨t, rfl⟩ := q
    have z := on_iff (r := (fill d false 0 t, s)) h
    exact ⟨fun l => z.1 (l.1 t rfl), fun l => ⟨fun _ p => (by cases p; exact z.2 l), fun n => absurd rfl (n t)⟩⟩
  · have n : ∀ t, v ≠ .str t := fun t p => q ⟨t, p⟩
    have e : percentM v d = if plain v = true then raise (modX_ v) else told "%" [v, .str d] := by cases v <;> first | exact absurd rfl (n _) | rfl
    rw [e, ite_run, then_ite]
    have z := if_iff (c := plain v = true) (y := y) (A := y = (.error (modX_ v), s)) Iff.rfl (told_iff_ (n := "%") (a := [v, .str d]) (w := w) (s := s) h)
    exact ⟨fun l => z.1 (l.2 n), fun l => ⟨fun t p => absurd p (n t), fun _ => z.2 l⟩⟩

/-! ### render_doc (:1709-1741) -/
/-- What stands before the last dot of a name that has one -/
def dotted (n : V) : Option T := match n with | .str t => if 46 ∈ t then some (beforeDot t) else none | _ => none
def whereM (o n m : V) (d : T) : M T := match dotted n with
  | some b => return d ++ (cs " in " ++ b)
  | none => if m.truth = true ∧ m ≠ o then do return d ++ (cs " in module " ++ (← textOr (← readP m "__name__") concatX)) else return d
def anyYes (o : V) : List String → M Bool
  | [] => return false
  | f :: l => do if (← call f [o]).truth = true then return true else anyYes o l
def ownKinds : List String := ["inspect.ismodule", "inspect.isclass", "inspect.isroutine", "inspect.isdatadescriptor", "_getdoc"]
def renderRest (o n title r : V) (d : T) : M V := do
  let t ← percentM title d
  let f ← readP r "document"
  concatM (t ++ [10, 10]) (← call "call" [f, o, n])
def renderDoc (thing title force renderer : V) : M V := do
  let r := if renderer = .none then .meth (cs "text") else renderer
  let (o, n) ← pair (← call "resolve" [thing, force])
  let d ← told "describe" [o]
  let m ← call "inspect.getmodule" [o]
  let d ← whereM o n m d
  if (← anyYes o ownKinds) = true then renderRest o n title r d else
  if (← call "hasattr" [o, st "__origin__"]).truth = true then renderRest (← readP o "__origin__") n title r d else
  renderRest (← call "type" [o]) n title r (d ++ cs " object")
def titleV : V := st "Python Library Documentation: %s"
def renderDocA (thing : V) (title force renderer : Option V) : M V := renderDoc thing (dflt title titleV) (dflt force (.int 0)) (dflt renderer .none)
def WhereAt (o n m : V) (d : T) (w : World) (s : S) (y : R V) (K : T → S → Prop) : Prop :=
  (∀ t b, n = .str t → 46 ∈ t → BeforeDot t b → K (d ++ (cs " in " ++ b)) s) ∧ ((¬∃ t, n = .str t ∧ 46 ∈ t) →
    (m.truth = true ∧ m ≠ o → ReadP m "__name__" w s y fun x s => TextOr x concatX s y fun x => K (d ++ (cs " in module " ++ x)) s) ∧ (¬(m.truth = true ∧ m ≠ o) → K d s))
theorem where_iff {o n m d w s} {y : R V} {K : T → S → Prop} {k : T → S → R V} (h : ∀ t s, K t s ↔ y = k t s) : WhereAt o n m d w s y K ↔ y = Then (whereM o n m d w s) k := by
  unfold WhereAt whereM
  by_cases q : ∃ t, n = .str t ∧ 46 ∈ t
  · obtain ⟨t, rfl, ht⟩ := q
    have e : dotted (.str t) = some (beforeDot t) := by unfold dotted; simp only; rw [if_pos ht]
    rw [e]
    exact ⟨fun l => (h _ _).1 (l.1 t _ rfl ht (beforeDot_iff.2 rfl)), fun l => ⟨fun u b p _ hb => (by cases p; rw [beforeDot_iff.1 hb]; exact (h _ _).2 l), fun n => absurd ⟨t, rfl, ht⟩ n⟩⟩
  · have e : dotted n = none := by
      unfold dotted; split
      · rw [if_neg fun c => q ⟨_, rfl, c⟩]
      · rfl
    rw [e]; simp only [ite_run, then_ite, bind_run, then_then, pure_run, then_ok]
    have z := if_iff (c := m.truth = true ∧ m ≠ o) (readP_iff (o := m) (n := "__name__") (w := w) (s := s) (y := y) fun x s => textOr_iff (v := x) (x := concatX) (w := w) (s := s) (y := y) fun t => h (d ++ (cs " in module " ++ t)) s) (h d s)
    exact ⟨fun l => z.1 (l.2 q), fun l => ⟨fun t b p r _ => absurd ⟨t, p, r⟩ q, fun _ => z.2 l⟩⟩
def AnyYes (o : V) (w : World) (y : R V) (K : Bool → S → Prop) : List String → S → Prop
  | [], s => K false s
  | f :: l, s => On (w.ask f [o] s) y fun b s => (b.truth = true → K true s) ∧ (¬b.truth = true → AnyYes o w y K l s)
theorem anyYes_iff {o w} {y : R V} {K : Bool → S → Prop} {k : Bool → S → R V} (h : ∀ b s, K b s ↔ y = k b s) : ∀ l s, AnyYes o w y K l s ↔ y = Then (anyYes o l w s) k
  | [], _ => h _ _
  | f :: l, s => by unfold AnyYes anyYes; simp only [bind_run, ite_run, ask_run, then_then, then_ite]; exact on_iff fun _ _ => if_iff (h _ _) (anyYes_iff h l _)
/-- The title with the description, an empty line, and what the renderer says of the object -/
def RenderEnd (o n title r : V) (d : T) (w : World) (s : S) (y : R V) : Prop := PercentAt title d w s y fun t s => ReadP r "document" w s y fun f s => On (w.ask "call" [f, o, n] s) y fun v s => ConcatAt (t ++ cs "\n\n") v w s y
theorem renderEnd_iff {o n t r d w s y} : RenderEnd o n t r d w s y ↔ y = renderRest o n t r d w s := by
  unfold renderRest; simp only [bind_run, ask_run]; exact percent_iff fun _ _ => readP_iff fun _ _ => on_iff fun _ _ => concat_iff
/-- The description says where the thing is: before the last dot of its name, or its module when it is another object. A thing that is no module, class, routine or data descriptor and has no docstring is shown by its __origin__, or by its type, and is then called an object. -/
def RenderAt (thing title force renderer : V) (w : World) (s : S) (y : R V) : Prop := ∀ r, (renderer = .none → r = .meth (cs "text")) → (¬renderer = .none → r = renderer) →
  On (w.ask "resolve" [thing, force] s) y fun p s => IsPair p s y fun o n => Told "describe" [o] w s y fun d s => On (w.ask "inspect.getmodule" [o] s) y fun m s => WhereAt o n m d w s y fun d s =>
  AnyYes o w y (fun b s => (b = true → RenderEnd o n title r d w s y) ∧ (¬b = true → On (w.ask "hasattr" [o, .str (cs "__origin__")] s) y fun h s =>
    (h.truth = true → ReadP o "__origin__" w s y fun o s => RenderEnd o n title r d w s y) ∧ (¬h.truth = true → On (w.ask "type" [o] s) y fun o s => RenderEnd o n title r (d ++ cs " object") w s y)))
    ["inspect.ismodule", "inspect.isclass", "inspect.isroutine", "inspect.isdatadescriptor", "_getdoc"] s
theorem or_other {c : Prop} [Decidable c] {a b : V} {P : V → Prop} : (∀ r, (c → r = a) → (¬c → r = b) → P r) ↔ P (if c then a else b) := by by_cases h : c <;> simp [h]
theorem render_iff {t l f r w s y} : RenderAt t l f r w s y ↔ y = renderDoc t l f r w s := by
  unfold renderDoc RenderAt; rw [or_other]; simp only [bind_run, ite_run, ask_run]
  exact on_iff fun _ _ => isPair_iff fun _ _ => told_iff_ fun _ _ => on_iff fun _ _ => where_iff fun _ _ => anyYes_iff (fun _ _ => if_iff renderEnd_iff (on_iff fun _ _ => if_iff (readP_iff fun _ _ => renderEnd_iff) (on_iff fun _ _ => renderEnd_iff))) _ _

/-! ### doc (:1743-1770) -/
def isStr (v : V) : Bool := match v with | .str _ => true | _ => false
def whatOf (thing : V) : M T := if isStr thing = true then text thing else do
  let q ← call "getattr" [thing, st "__qualname__", .none]
  if isStr q = true then text q else
  let n ← call "getattr" [thing, st "__name__", .none]
  if isStr n = true then text n else return (← text (← typeNamed thing)) ++ cs " object"
def docM (thing title force output cli : V) : M V :=
  if output = .none then tryX (do
      let what ← whatOf thing
      let r ← call "render_doc" [thing, title, force]
      let _ ← call "pager" [r, .str (cs "Help on " ++ what)]
      return .none) ["ImportError"] fun e => if cli.truth = true then raise e else do let _ ← call "print" [excObj e]; return .none
  else do
    let t ← tryX (call "render_doc" [thing, title, force, .meth (cs "plaintext")]) ["ImportError"] fun e => return .str e.text
    let f ← readP output "write"
    let _ ← call "call" [f, t]
    return .none
def docA (thing : V) (title force output cli : Option V) : M V := docM thing (dflt title titleV) (dflt force (.int 0)) (dflt output .none) (dflt cli (.bool false))
theorem isStr_iff {β : Type} {v : V} {s : S} {y : R β} {A : T → Prop} {B : Prop} {a : T → S → R β} {b : R β} {w} (h1 : ∀ t, A t ↔ y = a t s) (h2 : B ↔ y = b) :
    ((∀ t, v = .str t → A t) ∧ ((∀ t, v ≠ .str t) → B)) ↔ y = if isStr v = true then Then (text v w s) a else b := by
  cases v with
  | str t => exact ⟨fun h => (h1 t).1 (h.1 t rfl), fun h => ⟨fun _ e => (by cases e; exact (h1 _).2 h), fun n => absurd rfl (n t)⟩⟩
  | _ => exact ⟨fun h => h2.1 (h.2 fun _ e => by cases e), fun h => ⟨fun _ e => (by cases e), fun _ => h2.2 h⟩⟩
/-- A text itself, the qualified name, the name, or the name of the type with the word object: the first that is a text -/
def WhatAt (thing : V) (w : World) (s : S) (y : R V) (K : T → S → Prop) : Prop := (∀ t, thing = .str t → K t s) ∧ ((∀ t, thing ≠ .str t) →
  On (w.ask "getattr" [thing, .str (cs "__qualname__"), .none] s) y fun q s => (∀ t, q = .str t → K t s) ∧ ((∀ t, q ≠ .str t) →
  On (w.ask "getattr" [thing, .str (cs "__name__"), .none] s) y fun n s => (∀ t, n = .str t → K t s) ∧ ((∀ t, n ≠ .str t) →
  On (w.ask "type" [thing] s) y fun c s => ReadP c "__name__" w s y fun n s => IsText n s y fun n => K (n ++ cs " object") s)))
theorem what_iff {v w s} {y : R V} {K : T → S → Prop} {k : T → S → R V} (h : ∀ t s, K t s ↔ y = k t s) : WhatAt v w s y K ↔ y = Then (whatOf v w s) k := by
  unfold WhatAt whatOf typeNamed; simp only [ite_run, bind_run, ask_run, then_ite, then_then, pure_run, then_ok]
  exact isStr_iff (fun _ => h _ _) (on_iff fun _ _ => isStr_iff (fun _ => h _ _) (on_iff fun _ _ => isStr_iff (fun _ => h _ _) (on_iff fun _ _ => readP_iff fun _ _ => isText_iff fun _ => h _ _)))
/-- Without an output the text goes to the pager, with what it is about; an ImportError anywhere in it, a subclass too, is printed, or goes on for is_cli. An output gets the text without bold print, or the text of the ImportError. -/
def DocAt (thing title force output cli : V) (w : World) (s : S) (y : R V) : Prop :=
  (output = .none → Tried (fun x : R V => WhatAt thing w s x fun what s => On (w.ask "render_doc" [thing, title, force] s) x fun r s => On (w.ask "pager" [r, .str (cs "Help on " ++ what)] s) x fun _ s => x = (.ok .none, s)) ["ImportError"] y
    (fun e s => (cli.truth = true → y = (.error e, s)) ∧ (¬cli.truth = true → On (w.ask "print" [excObj e] s) y fun _ s => y = (.ok .none, s))) fun v s => y = (.ok v, s)) ∧
  (¬output = .none → let Write (t : V) (s : S) : Prop := ReadP output "write" w s y fun f s => On (w.ask "call" [f, t] s) y fun _ s => y = (.ok .none, s)
    Or (w.ask "render_doc" [thing, title, force, .meth (cs "plaintext")] s) ["ImportError"] y (fun e s => Write (.str e.text) s) Write)
theorem else_pure {r : R V} {c w} {g : X → V} {k : V → S → R V} : Then (Else r c (fun e s => (pure (g e) : M V) w s) fun a s => (.ok a, s)) k = Else r c (fun e s => k (g e) s) k := by
  rcases r with ⟨_ | _, _⟩
  · unfold Else; simp only; split <;> rfl
  · rfl
theorem doc_iff {t l f o c w s y} : DocAt t l f o c w s y ↔ y = docM t l f o c w s := by
  unfold docM; simp only [ite_run, bind_run, ask_run, try_else, else_pure]
  exact if_iff (tried_iff (fun _ => what_iff fun _ _ => on_iff fun _ _ => on_iff fun _ _ => Iff.rfl) (fun _ _ => if_iff Iff.rfl (on_iff fun _ _ => Iff.rfl)) fun _ _ => Iff.rfl)
    (or_iff (fun _ _ => readP_iff fun _ _ => on_iff fun _ _ => Iff.rfl) fun _ _ => readP_iff fun _ _ => on_iff fun _ _ => Iff.rfl)

/-! ### writedoc, writedocs (:1772-1788) -/
def htmlV : V := .meth (cs "html")
def writeDoc (thing force : V) : M V := do
  let (o, n) ← pair (← call "resolve" [thing, force])
  let page ← readP htmlV "page"
  let d ← call "describe" [o]
  let f ← readP htmlV "document"
  let p ← call "call" [page, d, ← call "call" [f, o, n]]
  let name ← textOr n plusX
  let file ← call "open" [.str (name ++ cs ".html"), st "w"] [(cs "encoding", st "utf-8"), (cs "errors", st "backslashreplace")]
  let _ ← withM file fun h => do call "call" [← readP h "write", p]
  let _ ← call "print" [st "wrote", .str (name ++ cs ".html")]
  return .none
def writeDocA (thing : V) (force : Option V) : M V := writeDoc thing (dflt force (.int 0))
/-- The page is made before the name is looked at; a thing without a name is then a TypeError. -/
def WriteDocAt (thing force : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "resolve" [thing, force] s) y fun p s => IsPair p s y fun o n =>
  ReadP (.meth (cs "html")) "page" w s y fun page s => On (w.ask "describe" [o] s) y fun d s => ReadP (.meth (cs "html")) "document" w s y fun f s => On (w.ask "call" [f, o, n] s) y fun c s => On (w.ask "call" [page, d, c] s) y fun p s =>
  TextOr n plusX s y fun name => On (w.ask "open" [.str (name ++ cs ".html"), .str (cs "w")] s [(cs "encoding", .str (cs "utf-8")), (cs "errors", .str (cs "backslashreplace"))]) y fun file s =>
  Step (Within file (fun h s x => ReadP h "write" w s x fun f s => x = w.ask "call" [f, p] s) w s) y fun _ s => On (w.ask "print" [.str (cs "wrote"), .str (name ++ cs ".html")] s) y fun _ s => y = (.ok .none, s)
theorem writeDoc_iff {t f w s y} : WriteDocAt t f w s y ↔ y = writeDoc t f w s := by
  unfold writeDoc; simp only [bind_run, ask_run]
  exact on_iff fun _ _ => isPair_iff fun _ _ => readP_iff fun _ _ => on_iff fun _ _ => readP_iff fun _ _ => on_iff fun _ _ => on_iff fun _ _ => textOr_iff fun _ => on_iff fun _ _ =>
    step_iff (fun _ => within_iff fun _ _ _ => readP_iff fun _ _ => Iff.rfl) fun _ _ => on_iff fun _ _ => Iff.rfl
/-- The members one after the other, and behind them the exception that the iterator raises there, if any -/
def eachOf (f : V → M V) (last : V) : List V → M V
  | [] => if last = .none then return .none else raiseV last
  | x :: l => do let _ ← f x; eachOf f last l
def EachOf (P : V → S → R V → Prop) (last : V) (y : R V) : List V → S → Prop
  | [], s => (last = .none → y = (.ok .none, s)) ∧ (¬last = .none → Raised last s y)
  | x :: l, s => Step (P x s) y fun _ s => EachOf P last y l s
theorem eachOf_iff {P : V → S → R V → Prop} {f : V → M V} {last w y} (h : ∀ x s z, P x s z ↔ z = f x w s) : ∀ l s, EachOf P last y l s ↔ y = eachOf f last l w s
  | [], _ => by unfold EachOf eachOf; rw [ite_run]; exact if_iff Iff.rfl raised_v
  | x :: l, s => by unfold EachOf eachOf; simp only [bind_run]; exact step_iff (h x s) fun _ _ => eachOf_iff h l _
def writeDocs (dir pkgpath : V) : M V := do
  let (l, last) ← pair (← call "pkgutil.walk_packages" [V.list [dir], pkgpath])
  eachOf (fun x => do let (_, n, _) ← triple x; call "writedoc" [n]) last (← listM l)
def writeDocsA (dir : V) (pkgpath _done : Option V) : M V := writeDocs dir (dflt pkgpath (st ""))
/-- Each module that is found gets its page, by its name; done is not used. -/
def WriteDocsAt (dir pkgpath : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "pkgutil.walk_packages" [V.list [dir], pkgpath] s) y fun p s => IsPair p s y fun l last => IsList l s y fun l =>
  EachOf (fun x s z => IsTriple x s z fun _ n _ => z = w.ask "writedoc" [n] s) last y l s
theorem writeDocs_iff {d p w s y} : WriteDocsAt d p w s y ↔ y = writeDocs d p w s := by
  unfold writeDocs; simp only [bind_run, ask_run]
  exact on_iff fun _ _ => isPair_iff fun _ _ => isList_iff fun _ => eachOf_iff (fun _ _ _ => isTriple_iff (k := fun x => (call "writedoc" [x.2.1] : M V) w) fun _ _ _ => Iff.rfl) _ _
end PyLean.TextLibs.Pdb.Out.Dt.Pd
