import PyLean.TextLibs.Pyd.Links

/-! Lib/pydoc.py: HTMLDoc.docroutine (:1071-1153), with its law. The other functions of the module and the methods of self are calls; those of self give texts. -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-- `try: v = m; except c: h; else: k(v)` -/
def tryElse {α : Type} (m : M V) (c : List String) (h : M α) (k : V → M α) : M α := fun w s => Else (m w s) c (fun _ s => h w s) fun v s => k v w s
theorem tryElse_run {α : Type} (m : M V) (c) (h : M α) (k : V → M α) (w s) : tryElse m c h k w s = Else (m w s) c (fun _ s => h w s) fun v s => k v w s := rfl
theorem then_else {α β γ : Type} (r : R α) (c) (g : X → S → R β) (k : α → S → R β) (q : β → S → R γ) : Then (Else r c g k) q = Else r c (fun e s => Then (g e s) q) fun a s => Then (k a s) q := by
  rcases r with ⟨e | a, s⟩
  · unfold Else; simp only; cases c.any e.is <;> rfl
  · rfl
/-- An attribute that may be missing -/
def Has (o : V) (n : String) (w : World) (s : S) (y : R V) (No : S → Prop) (Yes : V → S → Prop) : Prop := Tried (fun x : R V => ReadP o n w s x fun v s => x = (.ok v, s)) ["AttributeError"] y (fun _ s => No s) Yes
theorem has_iff {o n w s y} {A : S → Prop} {B : V → S → Prop} {a : S → R V} {b : V → S → R V} (h1 : ∀ s, A s ↔ y = a s) (h2 : ∀ v s, B v s ↔ y = b v s) : Has o n w s y A B ↔ y = Else (readP o n w s) ["AttributeError"] (fun _ s => a s) b :=
  tried_iff (fun _ => readP_run) (fun _ _ => h1 _) h2

/-- `x.__class__` -/
def classObj (x : V) : M V := if plain x = true then return .meth (typeName x) else readA x "__class__"
def ClassObj (x : V) (w : World) (s : S) (y : R V) (K : V → S → Prop) : Prop := (plain x = true → K (.meth (typeName x)) s) ∧ (¬plain x = true → Read x "__class__" w s y K)
theorem classObj_iff {x w s y} {K : V → S → Prop} {k : V → S → R V} (h : ∀ v s, K v s ↔ y = k v s) : ClassObj x w s y K ↔ y = Then (classObj x w s) k := by
  unfold classObj ClassObj; rw [ite_run, then_ite]; exact if_iff (h _ _) (read_iff h)
def linkOf (via : String) (c mod : V) : M T := told via [c, mod]
/-- :1081-1107, and :1527-1551 of TextDoc with another function for the name of a class: the note, and the function whose home is looked up -/
def routineNote (via : String) (o mod cl homecls : V) : M (T × V) := do
  if (← call "_is_bound_method" [o]).truth = true then
    let imself ← readP o "__self__"
    if imself = cl then
      let f ← call "getattr" [o, st "__func__", .none]
      return ([], f)
    else if (← call "inspect.isclass" [imself]).truth = true then
      let l ← linkOf via imself mod
      return (cs " class method of " ++ l, .none)
    else
      let l ← linkOf via (← classObj imself) mod
      return (cs " method of " ++ (l ++ cs " instance"), .none)
  else if (← anyOf o ["inspect.ismethoddescriptor", "inspect.ismethodwrapper"]) = true then
    tryElse (readP o "__objclass__") ["AttributeError"] (return ([], .none)) fun c => do
      if cl = .none then
        let l ← linkOf via c mod
        return (cs " unbound " ++ (l ++ cs " method"), .none)
      else if c ≠ homecls then
        let l ← linkOf via c mod
        return (cs " from " ++ l, .none)
      else return ([], .none)
  else return ([], o)
/-- A bound method names the class of its object, or the class itself; a descriptor of C the class that has it, when there is no other class or when that is not the home; any other function has no note yet. -/
def NoteAt (via : String) (o mod cl homecls : V) (w : World) (s : S) (y : R V) (K : T → V → S → Prop) : Prop := On (w.ask "_is_bound_method" [o] s) y fun b s =>
  (b.truth = true → ReadP o "__self__" w s y fun i s => (i = cl → On (w.ask "getattr" [o, .str (cs "__func__"), .none] s) y fun f s => K [] f s) ∧ (¬i = cl → On (w.ask "inspect.isclass" [i] s) y fun c s =>
    (c.truth = true → Told via [i, mod] w s y fun l s => K (cs " class method of " ++ l) .none s) ∧
    (¬c.truth = true → ClassObj i w s y fun c s => Told via [c, mod] w s y fun l s => K (cs " method of " ++ (l ++ cs " instance")) .none s))) ∧
  (¬b.truth = true → Asked o w y (fun s => Has o "__objclass__" w s y (fun s => K [] .none s) fun c s =>
      (cl = .none → Told via [c, mod] w s y fun l s => K (cs " unbound " ++ (l ++ cs " method")) .none s) ∧
      (¬cl = .none → (c ≠ homecls → Told via [c, mod] w s y fun l s => K (cs " from " ++ l) .none s) ∧ (¬c ≠ homecls → K [] .none s)))
    (fun s => K [] o s) ["inspect.ismethoddescriptor", "inspect.ismethodwrapper"] s)
theorem note_iff {via o m c h w s y} {K : T → V → S → Prop} {k : T × V → S → R V} (hk : ∀ a b s, K a b s ↔ y = k (a, b) s) : NoteAt via o m c h w s y K ↔ y = Then (routineNote via o m c h w s) k := by
  unfold routineNote linkOf; simp only [bind_run, ask_run, ite_run, tryElse_run, then_then, then_ite, then_else, pure_run, then_ok]
  refine on_iff fun _ _ => if_iff (readP_iff fun _ _ => if_iff (on_iff fun _ _ => hk _ _ _) (on_iff fun _ _ => if_iff (told_iff_ fun _ _ => hk _ _ _) (classObj_iff fun _ _ => told_iff_ fun _ _ => hk _ _ _))) ?_
  refine asked_iff (k := fun b s => if b = true then Else (readP o "__objclass__" w s) ["AttributeError"] (fun _ s => k ([], .none) s) (fun v s => if c = .none then Then (told via [v, m] w s) fun l s => k (cs " unbound " ++ (l ++ cs " method"), .none) s else if v ≠ h then Then (told via [v, m] w s) fun l s => k (cs " from " ++ l, .none) s else k ([], .none) s) else k ([], o) s) (fun s => ?_) (fun s => ?_) _ _
  · rw [if_pos rfl]; exact has_iff (fun _ => hk _ _ _) fun _ _ => if_iff (told_iff_ fun _ _ => hk _ _ _) (if_iff (told_iff_ fun _ _ => hk _ _ _) (hk _ _ _))
  · rw [if_neg (by decide)]; exact hk _ _ _
/-- `f.__module__ != c.__module__ or f.__qualname__ != c.__qualname__ + '.' + realname` -/
def elsewhere (f c : V) (realname : T) : M Bool := do
  let a ← readP f "__module__"
  if (← neM a (← readP c "__module__")).truth = true then return true
  else
    let q ← readP f "__qualname__"
    let t ← text (← readP c "__qualname__")
    let b ← neM q (.str (t ++ (46 :: realname)))
    return b.truth
def Elsewhere (f c : V) (realname : T) (w : World) (s : S) (y : R V) (Yes No : S → Prop) : Prop := ReadP f "__module__" w s y fun a s => ReadP c "__module__" w s y fun b s => Differs a b w s y fun d s => (d.truth = true → Yes s) ∧ (¬d.truth = true →
  ReadP f "__qualname__" w s y fun q s => ReadP c "__qualname__" w s y fun r s => IsText r s y fun r => Differs q (.str (r ++ (cs "." ++ realname))) w s y fun d s => (d.truth = true → Yes s) ∧ (¬d.truth = true → No s))
theorem elsewhere_iff {f c r w s y} {A B : S → Prop} {k : Bool → S → R V} (h1 : ∀ s, A s ↔ y = k true s) (h2 : ∀ s, B s ↔ y = k false s) : Elsewhere f c r w s y A B ↔ y = Then (elsewhere f c r w s) k := by
  unfold elsewhere; simp only [bind_run, ite_run, then_then, then_ite, pure_run, then_ok]
  refine readP_iff fun _ _ => readP_iff fun _ _ => differs_iff fun _ _ => if_iff (h1 _) (readP_iff fun _ _ => readP_iff fun _ _ => isText_iff fun _ => differs_iff fun d _ => ?_)
  cases d.truth with
  | true => exact ⟨fun l => (h1 _).1 (l.1 rfl), fun l => ⟨fun _ => (h1 _).2 l, fun q => absurd rfl q⟩⟩
  | false => exact ⟨fun l => (h2 _).1 (l.2 (by decide)), fun l => ⟨fun q => (by cases q), fun _ => (h2 _).2 l⟩⟩
/-- :1108-1113, and :1552-1557 of TextDoc -/
def routineFrom (via : String) (mod homecls : V) (realname note : T) (f : V) : M T := do
  if (← call "inspect.isfunction" [f]).truth = true ∧ homecls ≠ .none then
    if (← elsewhere f homecls realname) = true then
      let p ← call via [f, mod]
      if p.truth = true then
        let t ← pctM strM p
        return cs " from " ++ t
      else return note
    else return note
  else return note
def FromAt (via : String) (mod homecls : V) (realname note : T) (f : V) (w : World) (s : S) (y : R V) (K : T → S → Prop) : Prop := On (w.ask "inspect.isfunction" [f] s) y fun b s =>
  (b.truth = true ∧ homecls ≠ .none → Elsewhere f homecls realname w s y (fun s => On (w.ask via [f, mod] s) y fun p s => (p.truth = true → PctAt (fun v K => Str v w s y K) p s y fun t s => K (cs " from " ++ t) s) ∧ (¬p.truth = true → K note s)) fun s => K note s) ∧
  (¬(b.truth = true ∧ homecls ≠ .none) → K note s)
theorem from_iff {via m h r n f w s y} {K : T → S → Prop} {k : T → S → R V} (hk : ∀ a s, K a s ↔ y = k a s) : FromAt via m h r n f w s y K ↔ y = Then (routineFrom via m h r n f w s) k := by
  unfold routineFrom; simp only [bind_run, ask_run, ite_run, then_then, then_ite, pure_run, then_ok]
  refine on_iff fun _ _ => if_iff (elsewhere_iff (fun s => ?_) (fun s => ?_)) (hk _ _)
  · rw [if_pos rfl]; exact on_iff fun _ s => if_iff (pctM_iff (f := strM) (F := fun v K => Str v w s y K) (fun _ _ _ h => str_iff h) fun _ _ => hk _ _) (hk _ _)
  · rw [if_neg (by decide)]; exact hk _ _
/-- :1121-1137: the title, the note, and whether the documentation is left out -/
def routineTitle (o cl : V) (realname name anchor note : T) : M (T × T × Bool) := do
  let named (l : T) : T := cs "<a name=\"" ++ (anchor ++ (cs "\"><strong>" ++ (name ++ (cs "</strong></a>" ++ l))))
  if name = realname then return (named [], note, false)
  else if cl ≠ .none then
    if (← call "inspect.getattr_static" [cl, .str realname, .nil]) = o then
      let c ← text (← readP cl "__name__")
      return (named (cs " = <a href=\"#" ++ (c ++ (45 :: realname ++ (cs "\">" ++ (realname ++ cs "</a>"))))), if starts (cs " from ") note then [] else note, true)
    else return (named (cs " = " ++ realname), note, false)
  else return (named (cs " = " ++ realname), note, false)
/-- A name of its own is the title; for another one the real name stands behind it, as a link into the page when the class has the same function under the real name. Then a note of the form " from ..." goes away and the documentation is not repeated. -/
def TitleAt (o cl : V) (realname name anchor note : T) (w : World) (s : S) (y : R V) (K : T → T → Bool → S → Prop) : Prop :=
  let named (l : T) : T := cs "<a name=\"" ++ (anchor ++ (cs "\"><strong>" ++ (name ++ (cs "</strong></a>" ++ l))))
  (name = realname → K (named []) note false s) ∧ (¬name = realname → (cl ≠ .none → On (w.ask "inspect.getattr_static" [cl, .str realname, .nil] s) y fun x s =>
      (x = o → ReadP cl "__name__" w s y fun c s => IsText c s y fun c => ∀ note', ((∃ u, note = cs " from " ++ u) → note' = []) ∧ ((¬∃ u, note = cs " from " ++ u) → note' = note) →
        K (named (cs " = <a href=\"#" ++ (c ++ (cs "-" ++ realname ++ (cs "\">" ++ (realname ++ cs "</a>")))))) note' true s) ∧
      (¬x = o → K (named (cs " = " ++ realname)) note false s)) ∧ (¬cl ≠ .none → K (named (cs " = " ++ realname)) note false s))
theorem title_iff {o c r n a t w s y} {K : T → T → Bool → S → Prop} {k : T × T × Bool → S → R V} (hk : ∀ a b c s, K a b c s ↔ y = k (a, b, c) s) : TitleAt o c r n a t w s y K ↔ y = Then (routineTitle o c r n a t w s) k := by
  have e : ∀ note', ((∃ u, t = cs " from " ++ u) → note' = []) ∧ ((¬∃ u, t = cs " from " ++ u) → note' = t) ↔ note' = if starts (cs " from ") t then [] else t := fun note' => by
    have : (∃ u, t = cs " from " ++ u) ↔ starts (cs " from ") t := ⟨fun ⟨u, h⟩ => ⟨u, h.symm⟩, fun ⟨u, h⟩ => ⟨u, h.symm⟩⟩
    rw [this]; by_cases h : starts (cs " from ") t <;> simp [h]
  unfold routineTitle TitleAt; simp only [bind_run, ask_run, ite_run, then_then, then_ite, pure_run, then_ok, the_iff e]
  exact if_iff (hk _ _ _ _) (if_iff (on_iff fun _ _ => if_iff (readP_iff fun _ _ => isText_iff fun _ => hk _ _ _ _) (hk _ _ _ _)) (hk _ _ _ _))
def orDots (t : T) : T := if t = [] then cs "(...)" else t
/-- :1138-1149 -/
def routineSpec (o : V) (realname name title : T) : M (T × T) := do
  if (← call "inspect.isroutine" [o]).truth = true then
    let a ← call "_getargspec" [o]
    if a.truth = true then
      let a ← text a
      if realname = cs "<lambda>" then
        let title := cs "<strong>" ++ (name ++ cs "</strong> <em>lambda</em> ")
        if (← readP o "__annotations__").truth = true then return (title, orDots a) else return (title, orDots (a.drop 1).dropLast)
      else return (title, orDots a)
    else return (title, cs "(...)")
  else return (title, cs "(...)")
/-- `t[1:-1]` -/
def Unwrapped (t r : T) : Prop := (∀ a u b, t = a :: (u ++ [b]) → r = u) ∧ (t.length < 2 → r = [])
theorem unwrapped_iff {t r} : Unwrapped t r ↔ r = (t.drop 1).dropLast := by
  have law : ∀ a u b, t = a :: (u ++ [b]) → (t.drop 1).dropLast = u := fun a u b h => by rw [h]; simp
  have small : t.length < 2 → (t.drop 1).dropLast = [] := fun h => by match t, h with | [], _ => rfl | [_], _ => rfl
  constructor
  · rintro ⟨h2, h3⟩
    by_cases h : t.length < 2
    · rw [h3 h, small h]
    · match t, h with
      | [], h => exact absurd (by simp) h
      | [_], h => exact absurd (by simp) h
      | a :: b :: q, _ =>
        have e : a :: b :: q = a :: ((b :: q).dropLast ++ [(b :: q).getLast (by simp)]) := by rw [List.dropLast_concat_getLast]
        exact h2 _ _ _ e
  · rintro rfl; exact ⟨fun a u b h => law a u b h, small⟩
def SpecAt (o : V) (realname name title : T) (w : World) (s : S) (y : R V) (K : T → T → S → Prop) : Prop :=
  let Out_ (title a : T) (s : S) : Prop := (a = [] → K title (cs "(...)") s) ∧ (¬a = [] → K title a s)
  On (w.ask "inspect.isroutine" [o] s) y fun b s => (b.truth = true → On (w.ask "_getargspec" [o] s) y fun a s =>
    (a.truth = true → IsText a s y fun a => (realname = cs "<lambda>" → ReadP o "__annotations__" w s y fun n s => (n.truth = true → Out_ (cs "<strong>" ++ (name ++ cs "</strong> <em>lambda</em> ")) a s) ∧
      (¬n.truth = true → ∀ u, Unwrapped a u → Out_ (cs "<strong>" ++ (name ++ cs "</strong> <em>lambda</em> ")) u s)) ∧ (¬realname = cs "<lambda>" → Out_ title a s)) ∧ (¬a.truth = true → K title (cs "(...)") s)) ∧ (¬b.truth = true → K title (cs "(...)") s)
theorem spec_iff {o r n t w s y} {K : T → T → S → Prop} {k : T × T → S → R V} (hk : ∀ a b s, K a b s ↔ y = k (a, b) s) : SpecAt o r n t w s y K ↔ y = Then (routineSpec o r n t w s) k := by
  have e : ∀ t a s, ((a = [] → K t (cs "(...)") s) ∧ (¬a = [] → K t a s)) ↔ y = k (t, orDots a) s := fun t a s => by
    unfold orDots; by_cases h : a = [] <;> simp only [h, if_true, if_false, true_implies, false_implies, not_true_eq_false, not_false_eq_true, true_and, and_true] <;> exact hk _ _ _
  unfold routineSpec SpecAt; simp only [bind_run, ask_run, ite_run, then_then, then_ite, pure_run, then_ok, the_iff fun _ => unwrapped_iff]
  exact on_iff fun _ _ => if_iff (on_iff fun _ _ => if_iff (isText_iff fun _ => if_iff (readP_iff fun _ _ => if_iff (e _ _ _) (e _ _ _)) (e _ _ _)) (hk _ _ _)) (hk _ _ _)
structure Rt (α : Type) where
  name : α
  mod : α
  funcs : α
  classes : α
  methods : α
  cl : α
  homecls : α
def noDict : V := .dict .nil
def Rt.fill (a : Rt (Option V)) : Rt V := ⟨dflt a.name .none, dflt a.mod .none, dflt a.funcs noDict, dflt a.classes noDict, dflt a.methods noDict, dflt a.cl .none, dflt a.homecls .none⟩
def orName (name : V) (realname : T) : M T := if name.truth = true then text name else return realname
def OrName (name : V) (realname : T) (s : S) (y : R V) (K : T → Prop) : Prop := (name.truth = true → IsText name s y K) ∧ (¬name.truth = true → K realname)
theorem orName_iff {n r w s y} {K : T → Prop} {k : T → S → R V} (h : ∀ t, K t ↔ y = k t s) : OrName n r s y K ↔ y = Then (orName n r w s) k := by
  unfold orName OrName; rw [ite_run, then_ite]; exact if_iff (isText_iff h) (h _)
/-- `doc and '..%s..' % doc` -/
def around (a : String) (d : T) (b : String) : T := if d = [] then [] else cs a ++ (d ++ cs b)
def Around (a : String) (d : T) (b : String) (r : T) : Prop := (d = [] → r = []) ∧ (¬d = [] → r = cs a ++ (d ++ cs b))
theorem around_iff {a d b r} : Around a d b r ↔ r = around a d b := by unfold Around around; by_cases h : d = [] <;> simp [h]
def anchorOf (cl : V) (name : T) : M T := do
  if cl = .none then return 45 :: name else
    let c ← text (← readP cl "__name__")
    return c ++ 45 :: name
def noteGrey (note : T) : M T := if note = [] then return [] else told "self.grey" [.str (cs "<span class=\"heading-text\">" ++ (note ++ cs "</span>"))]
/-- :1121-1153 -/
def routineEnd (o : V) (a : Rt V) (realname name anchor note q : T) : M V := do
  let (title, note, skip) ← routineTitle o a.cl realname name anchor note
  let (title, spec) ← routineSpec o realname name title
  let e ← told "self.escape" [.str spec]
  let g ← noteGrey note
  if skip = true then return .str (cs "<dl><dt>" ++ ((q ++ (title ++ (e ++ g))) ++ cs "</dt></dl>\n"))
  else
    let d ← call "getdoc" [o]
    let d ← told "self.markup" [d, .meth (cs "self.preformat"), a.funcs, a.classes, a.methods]
    return .str (cs "<dl><dt>" ++ ((q ++ (title ++ (e ++ g))) ++ (cs "</dt>" ++ (around "<dd><span class=\"code\">" d "</span></dd>" ++ cs "</dl>\n"))))
def docRoutine (o : V) (a : Rt V) : M V := do
  let realname ← text (← readP o "__name__")
  let name ← orName a.name realname
  let homecls := if a.homecls = .none then a.cl else a.homecls
  let anchor ← anchorOf a.cl name
  let (note, f) ← routineNote "self.classlink" o a.mod a.cl homecls
  let note ← routineFrom "self.parentlink" a.mod homecls realname note f
  let q ← anyOf o ["inspect.iscoroutinefunction", "inspect.isasyncgenfunction"]
  routineEnd o a realname name anchor note (if q = true then cs "async " else [])
def docRoutineA (o : V) (a : Rt (Option V)) : M V := docRoutine o a.fill
/-- A note stands in grey behind the declaration; without one nothing is asked. -/
def NoteGrey (note : T) (w : World) (s : S) (y : R V) (K : T → S → Prop) : Prop := (note = [] → K [] s) ∧ (¬note = [] → Told "self.grey" [.str (cs "<span class=\"heading-text\">" ++ (note ++ cs "</span>"))] w s y K)
/-- The anchor in the page: the name of the class, a -, and the name -/
def AnchorAt (cl : V) (name : T) (w : World) (s : S) (y : R V) (K : T → S → Prop) : Prop := (cl = .none → K (cs "-" ++ name) s) ∧ (¬cl = .none → ReadP cl "__name__" w s y fun c s => IsText c s y fun c => K (c ++ (cs "-" ++ name)) s)
theorem noteGrey_iff {n w s y} {K : T → S → Prop} {k : T → S → R V} (h : ∀ t s, K t s ↔ y = k t s) : NoteGrey n w s y K ↔ y = Then (noteGrey n w s) k := by
  unfold noteGrey NoteGrey; rw [ite_run, then_ite]; exact if_iff (h _ _) (told_iff_ h)
theorem anchor_iff {c n w s y} {K : T → S → Prop} {k : T → S → R V} (h : ∀ t s, K t s ↔ y = k t s) : AnchorAt c n w s y K ↔ y = Then (anchorOf c n w s) k := by
  unfold anchorOf AnchorAt; simp only [bind_run, ite_run, then_ite, then_then, pure_run, then_ok]; exact if_iff (h _ _) (readP_iff fun _ _ => isText_iff fun _ => h _ _)
/-- The declaration, and below it the documentation unless this is a second name in the class -/
def RoutineEnd (o : V) (a : Rt V) (realname name anchor note q : T) (w : World) (s : S) (y : R V) : Prop :=
  TitleAt o a.cl realname name anchor note w s y fun title note skip s => SpecAt o realname name title w s y fun title spec s => Told "self.escape" [.str spec] w s y fun e s =>
    NoteGrey note w s y fun g s => (skip = true → y = (.ok (.str (cs "<dl><dt>" ++ ((q ++ (title ++ (e ++ g))) ++ cs "</dt></dl>\n"))), s)) ∧
      (¬skip = true → On (w.ask "getdoc" [o] s) y fun d s => Told "self.markup" [d, .meth (cs "self.preformat"), a.funcs, a.classes, a.methods] w s y fun d s => ∀ u, Around "<dd><span class=\"code\">" d "</span></dd>" u →
        y = (.ok (.str (cs "<dl><dt>" ++ ((q ++ (title ++ (e ++ g))) ++ (cs "</dt>" ++ (u ++ cs "</dl>\n"))))), s))
/-- The class counts as the home when no home is given. -/
def DocRoutineAt (o : V) (a : Rt V) (w : World) (s : S) (y : R V) : Prop := ReadP o "__name__" w s y fun r s => IsText r s y fun realname => OrName a.name realname s y fun name =>
  ∀ homecls, (a.homecls = .none → homecls = a.cl) ∧ (¬a.homecls = .none → homecls = a.homecls) →
  AnchorAt a.cl name w s y fun anchor s => NoteAt "self.classlink" o a.mod a.cl homecls w s y fun note f s => FromAt "self.parentlink" a.mod homecls realname note f w s y fun note s =>
    Asked o w y (RoutineEnd o a realname name anchor note (cs "async ") w · y) (RoutineEnd o a realname name anchor note [] w · y) ["inspect.iscoroutinefunction", "inspect.isasyncgenfunction"] s
theorem routineEnd_iff {o a r n c t q w s y} : RoutineEnd o a r n c t q w s y ↔ y = routineEnd o a r n c t q w s := by
  unfold routineEnd RoutineEnd; simp only [bind_run, ask_run, ite_run, the_iff fun _ => around_iff]
  exact title_iff fun _ _ _ _ => spec_iff fun _ _ _ => told_iff_ fun _ _ => noteGrey_iff fun _ _ => if_iff Iff.rfl (on_iff fun _ _ => told_iff_ fun _ _ => Iff.rfl)
theorem docRoutine_iff {o a w s y} : DocRoutineAt o a w s y ↔ y = docRoutine o a w s := by
  unfold docRoutine DocRoutineAt; simp only [bind_run, ask_run, ite_run, the_iff fun _ => either]
  refine readP_iff fun _ _ => isText_iff fun r => orName_iff fun n => anchor_iff fun anchor _ => note_iff fun _ _ _ => from_iff fun note _ => ?_
  exact asked_iff (fun _ => by rw [if_pos rfl]; exact routineEnd_iff) (fun _ => by rw [if_neg (by decide)]; exact routineEnd_iff) _ _
end PyLean.TextLibs.Pdb.Out.Dt.Pd
