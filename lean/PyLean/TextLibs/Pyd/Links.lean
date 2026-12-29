import PyLean.TextLibs.Pyd.Html

/-! Lib/pydoc.py: the methods of HTMLDoc that write pages, sections, lists and links (:607-729, 772-789, 1067-1069, 1155-1189), with the laws. The other methods of self are calls. -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-! ### page, heading, section, bigsection, preformat, multicolumn, grey (:607-672) -/
def page (title contents : V) : M V := do
  let t ← strM title
  return .str (cs "<!DOCTYPE html>\n<html lang=\"en\">\n<head>\n<meta charset=\"utf-8\">\n<title>Python: " ++ (t ++ (cs "</title>\n</head><body>\n" ++ ((← strM contents) ++ cs "\n</body></html>"))))
def PageAt (title contents : V) (w : World) (s : S) (y : R V) : Prop := Str title w s y fun t s => Str contents w s y fun c s =>
  y = (.ok (.str (cs "<!DOCTYPE html>\n<html lang=\"en\">\n<head>\n<meta charset=\"utf-8\">\n<title>Python: " ++ (t ++ (cs "</title>\n</head><body>\n" ++ (c ++ cs "\n</body></html>"))))), s)
theorem page_iff {t c w s y} : PageAt t c w s y ↔ y = page t c w s := by unfold page; simp only [bind_run]; exact str_iff fun _ _ => str_iff fun _ _ => Iff.rfl
/-- `bool(v)`; a tuple is marked, and so its own case: an empty one is false. -/
def Full (v : V) : Prop := v.truth = true ∧ v ≠ tupleV []
instance (v : V) : Decidable (Full v) := inferInstanceAs (Decidable (_ ∧ _))
def orNbsp (v : V) : V := if Full v then v else st "&nbsp;"
def heading (title extras : V) : M V := do
  let t ← strM title
  return .str (cs "\n<table class=\"heading\">\n<tr class=\"heading-text decor\">\n<td class=\"title\">&nbsp;<br>" ++ (t ++ (cs "</td>\n<td class=\"extra\">" ++ ((← strM (orNbsp extras)) ++ cs "</td></tr></table>\n    "))))
def headingA (title : V) (extras : Option V) : M V := heading title (dflt extras (st ""))
/-- A false extras, as the default is, becomes a blank. -/
def HeadingAt (title extras : V) (w : World) (s : S) (y : R V) : Prop := Str title w s y fun t s => ∀ e, (Full extras → e = extras) ∧ (¬Full extras → e = .str (cs "&nbsp;")) → Str e w s y fun e s =>
  y = (.ok (.str (cs "\n<table class=\"heading\">\n<tr class=\"heading-text decor\">\n<td class=\"title\">&nbsp;<br>" ++ (t ++ (cs "</td>\n<td class=\"extra\">" ++ (e ++ cs "</td></tr></table>\n    "))))), s)
theorem either {c : Prop} [Decidable c] {a b e : V} : ((c → e = a) ∧ (¬c → e = b)) ↔ e = if c then a else b := by by_cases h : c <;> simp [h]
theorem heading_iff {t e w s y} : HeadingAt t e w s y ↔ y = heading t e w s := by
  unfold heading HeadingAt; simp only [bind_run, the_iff fun _ => either]; exact str_iff fun _ _ => str_iff fun _ _ => Iff.rfl
def times (t : T) : Nat → T | 0 => [] | n + 1 => t ++ times t n
def noTimes (v : V) : X := typeX (cs "can't multiply sequence by non-int of type '" ++ (typeName v ++ cs "'"))
def overX (t : String) : X := builtinX "OverflowError" ["ArithmeticError"] (cs t)
/-- The error for an int that is no Py_ssize_t: PyNumber_AsSsize_t (Objects/abstract.c:1161) has one text, and PyLong_AsSsize_t, which the interpreter calls once the line has run (Python/specialize.c:2150), another. Which of the two is reached is an input. -/
def tooBig (s : S) : X := if ((s.attrs (cs "specialized *")).getD .none).truth = true then overX "Python int too large to convert to C ssize_t" else overX "cannot fit 'int' into an index-sized integer"
/-- `'&nbsp;' * width` (unicode_repeat, Objects/unicodeobject.c:12561-12576) -/
def blanks (width : V) : M T := match numOf width with
  | some n => if n < -2 ^ 63 ∨ 2 ^ 63 ≤ n then fun _ s => (.error (tooBig s), s) else if 2 ^ 63 ≤ 6 * n then raise (overX "repeated string is too long") else return times (cs "&nbsp;") n.toNat
  | none => if plain width = true then raise (noTimes width) else raise badShape
/-- For an int of a Py_ssize_t the text that many times, none for one below 1; an OverflowError for an int outside of it, and for a text with more characters than a Py_ssize_t counts. -/
def Blanks (width : V) (s : S) (y : R V) (K : T → Prop) : Prop := (∀ n, numOf width = some n →
    (n < -2 ^ 63 ∨ 2 ^ 63 ≤ n → y = (.error (tooBig s), s)) ∧ (¬(n < -2 ^ 63 ∨ 2 ^ 63 ≤ n) → (2 ^ 63 ≤ 6 * n → y = (.error (overX "repeated string is too long"), s)) ∧ (¬2 ^ 63 ≤ 6 * n → K (times (cs "&nbsp;") n.toNat)))) ∧
  (numOf width = none → (plain width = true → y = (.error (typeX (cs "can't multiply sequence by non-int of type '" ++ (typeName width ++ cs "'"))), s)) ∧ (¬plain width = true → y = (.error badShape, s)))
theorem blanks_iff {v w s} {y : R V} {K : T → Prop} {k : T → S → R V} (h : ∀ t, K t ↔ y = k t s) : Blanks v s y K ↔ y = Then (blanks v w s) k := by
  unfold Blanks blanks
  cases numOf v with
  | some n => simp only [Option.some.injEq, forall_eq', reduceCtorEq, false_implies, and_true, ite_run, then_ite]; exact if_iff Iff.rfl (if_iff Iff.rfl (h _))
  | none => simp only [reduceCtorEq, false_implies, implies_true, true_and, true_implies, ite_run, then_ite]; exact if_iff Iff.rfl Iff.rfl
structure Sect (α : Type) where
  width : α
  prelude : α
  marginalia : α
  gap : α
def Sect.fill (a : Sect (Option V)) : Sect V := ⟨dflt a.width (.int 6), dflt a.prelude (st ""), dflt a.marginalia .none, dflt a.gap (st "&nbsp;")⟩
def sectionM (title cls contents : V) (a : Sect V) : M V := do
  let marginalia ← (if a.marginalia = .none then do return .str (cs "<span class=\"code\">" ++ ((← blanks a.width) ++ cs "</span>")) else return a.marginalia)
  let c ← strM cls
  let t ← strM title
  let head := cs "<p>\n<table class=\"section\">\n<tr class=\"decor " ++ (c ++ (cs "-decor heading-text\">\n<td class=\"section-title\" colspan=3>&nbsp;<br>" ++ (t ++ cs "</td></tr>\n    ")))
  let row ← (if Full a.prelude then do
      let c1 ← strM cls
      let m ← strM marginalia
      let c2 ← strM cls
      let p ← strM a.prelude
      return .str (cs "\n<tr><td class=\"decor " ++ (c1 ++ (cs "-decor\" rowspan=2>" ++ (m ++ (cs "</td>\n<td class=\"decor " ++ (c2 ++ (cs "-decor\" colspan=2>" ++ (p ++ (cs "</td></tr>\n<tr><td>" ++ ((← strM a.gap) ++ cs "</td>"))))))))))
    else do
      let c1 ← strM cls
      let m ← strM marginalia
      return .str (cs "\n<tr><td class=\"decor " ++ (c1 ++ (cs "-decor\">" ++ (m ++ (cs "</td><td>" ++ ((← strM a.gap) ++ cs "</td>")))))))
  let row ← text row
  return .str (head ++ (row ++ (cs "\n<td class=\"singlecolumn\">" ++ ((← pctM strM contents) ++ cs "</td></tr></table>"))))
def sectionA (title cls contents : V) (a : Sect (Option V)) : M V := sectionM title cls contents a.fill
/-- Without marginalia there are width blanks in a span. The row with the prelude stands above the one with the gap when there is a prelude; the contents close the table. -/
def SectionAt (title cls contents : V) (a : Sect V) (w : World) (s : S) (y : R V) : Prop :=
  Step (fun x => (a.marginalia = .none → Blanks a.width s x fun b => x = (.ok (.str (cs "<span class=\"code\">" ++ (b ++ cs "</span>"))), s)) ∧ (¬a.marginalia = .none → x = (.ok a.marginalia, s))) y fun marginalia s =>
  Str cls w s y fun c s => Str title w s y fun t s => Step (fun x =>
    (Full a.prelude → Str cls w s x fun c1 s => Str marginalia w s x fun m s => Str cls w s x fun c2 s => Str a.prelude w s x fun p s => Str a.gap w s x fun g s =>
      x = (.ok (.str (cs "\n<tr><td class=\"decor " ++ (c1 ++ (cs "-decor\" rowspan=2>" ++ (m ++ (cs "</td>\n<td class=\"decor " ++ (c2 ++ (cs "-decor\" colspan=2>" ++ (p ++ (cs "</td></tr>\n<tr><td>" ++ (g ++ cs "</td>"))))))))))), s)) ∧
    (¬Full a.prelude → Str cls w s x fun c1 s => Str marginalia w s x fun m s => Str a.gap w s x fun g s =>
      x = (.ok (.str (cs "\n<tr><td class=\"decor " ++ (c1 ++ (cs "-decor\">" ++ (m ++ (cs "</td><td>" ++ (g ++ cs "</td>"))))))), s))) y fun row s => IsText row s y fun row => PctAt (fun v K => Str v w s y K) contents s y fun q s =>
  y = (.ok (.str (cs "<p>\n<table class=\"section\">\n<tr class=\"decor " ++ (c ++ (cs "-decor heading-text\">\n<td class=\"section-title\" colspan=3>&nbsp;<br>" ++ (t ++ cs "</td></tr>\n    "))) ++ (row ++ (cs "\n<td class=\"singlecolumn\">" ++ (q ++ cs "</td></tr></table>"))))), s)
theorem section_iff {t c q a w s y} : SectionAt t c q a w s y ↔ y = sectionM t c q a w s := by
  unfold sectionM; simp only [bind_run, ite_run]
  exact step_iff (fun _ => if_iff (blanks_iff (w := w) (k := fun b s => (.ok (.str (cs "<span class=\"code\">" ++ (b ++ cs "</span>"))), s)) fun _ => Iff.rfl) Iff.rfl) fun _ _ => str_iff fun _ _ => str_iff fun _ _ =>
    step_iff (fun _ => if_iff (str_iff fun _ _ => str_iff fun _ _ => str_iff fun _ _ => str_iff fun _ _ => str_iff fun _ _ => Iff.rfl) (str_iff fun _ _ => str_iff fun _ _ => str_iff fun _ _ => Iff.rfl)) fun _ _ =>
    isText_iff fun _ => pctM_iff (f := strM) (F := fun v K => Str v w _ y K) (fun _ _ _ h => str_iff h) fun _ _ => Iff.rfl
def bigSection (title : V) (args : List V) : M V := do let t ← pct "<strong class=\"bigsection\">" title "</strong>"; call "self.section" (t :: args)
def BigSectionAt (title : V) (args : List V) (w : World) (s : S) (y : R V) : Prop := Step (Pct "<strong class=\"bigsection\">" title "</strong>" w s) y fun t s => y = w.ask "self.section" (t :: args) s
theorem bigSection_iff {t l w s y} : BigSectionAt t l w s y ↔ y = bigSection t l w s := by unfold bigSection; rw [bind_run]; exact step_iff (fun _ => pct_iff) fun _ _ => Iff.rfl
def preformat (t : V) : M V := do
  let t ← asText t "expandtabs"
  replaceM (← call "self.escape" [.str (expandTabs 0 t)]) [st "\n\n", st "\n \n", st "\n\n", st "\n \n", st " ", st "&nbsp;", st "\n", st "<br>\n"]
/-- The tabs become blanks up to the next multiple of 8, the text is escaped, and blanks and line ends become &nbsp; and <br>, with a &nbsp; in each empty line. -/
def PreformatAt (t : V) (w : World) (s : S) (y : R V) : Prop := AsText t "expandtabs" s y fun t => ∀ u, Tabs 0 t u → On (w.ask "self.escape" [.str u] s) y fun e s =>
  ReplaceAt y s e [.str (cs "\n\n"), .str (cs "\n \n"), .str (cs "\n\n"), .str (cs "\n \n"), .str (cs " "), .str (cs "&nbsp;"), .str (cs "\n"), .str (cs "<br>\n")]
theorem preformat_iff {t w s y} : PreformatAt t w s y ↔ y = preformat t w s := by
  unfold preformat PreformatAt; simp only [bind_run, ask_run, the_iff fun _ => tabs_iff]; exact asText_iff fun _ => on_iff fun _ _ => replace_iff _ _
def cells (f : V) : List V → T → M T
  | [], r => return r
  | x :: l, r => do cells f l (r ++ ((← told "call" [f, x]) ++ cs "<br>\n"))
def columns (f : V) (l : List V) (rows : Nat) : List Nat → T → M T
  | [], r => return r
  | k :: ks, r => do columns f l rows ks ((← cells f ((l.drop (rows * k)).take rows) (r ++ cs "<td class=\"multicolumn\">")) ++ cs "</td>")
def multicolumn (l f : V) : M V := do
  let l ← listM l
  let r ← columns f l ((l.length + 3) / 4) [0, 1, 2, 3] []
  return .str (cs "<table><tr>" ++ (r ++ cs "</tr></table>"))
def Cells (f : V) (w : World) (y : R V) (K : T → S → Prop) : List V → T → S → Prop
  | [], r, s => K r s
  | x :: l, r, s => Told "call" [f, x] w s y fun t s => Cells f w y K l (r ++ (t ++ cs "<br>\n")) s
/-- Four columns, whatever the length is; each but the last ones has a quarter of the members, rounded up, and each member is written by the call of format, in order. -/
def MulticolumnAt (l f : V) (w : World) (s : S) (y : R V) : Prop := IsList l s y fun l => ∀ rows, l.length ≤ 4 * rows → 4 * rows < l.length + 4 →
  let Column (k : Nat) (r : T) (s : S) (K : T → S → Prop) : Prop := Cells f w y (fun r s => K (r ++ cs "</td>") s) ((l.drop (rows * k)).take rows) (r ++ cs "<td class=\"multicolumn\">") s
  Column 0 [] s fun r s => Column 1 r s fun r s => Column 2 r s fun r s => Column 3 r s fun r s => y = (.ok (.str (cs "<table><tr>" ++ (r ++ cs "</tr></table>"))), s)
theorem cells_iff {f w y} {K : T → S → Prop} {k : T → S → R V} (h : ∀ r s, K r s ↔ y = k r s) : ∀ l r s, Cells f w y K l r s ↔ y = Then (cells f l r w s) k
  | [], r, s => h r s
  | x :: l, r, s => by unfold Cells cells; simp only [bind_run, then_then]; exact told_iff_ fun _ _ => cells_iff h l _ _
theorem multicolumn_iff {l f w s y} : MulticolumnAt l f w s y ↔ y = multicolumn l f w s := by
  unfold multicolumn MulticolumnAt columns columns columns columns columns; simp only [bind_run, then_then]
  refine isList_iff fun l => ?_
  have e : ∀ (P : Nat → Prop), (∀ rows, l.length ≤ 4 * rows → 4 * rows < l.length + 4 → P rows) ↔ P ((l.length + 3) / 4) := by
    intro P
    constructor
    · intro h; exact h _ (by omega) (by omega)
    · intro h rows h1 h2
      have q : rows = (l.length + 3) / 4 := by omega
      rw [q]; exact h
  rw [e]
  exact cells_iff (fun _ _ => cells_iff (fun _ _ => cells_iff (fun _ _ => cells_iff (fun _ _ => Iff.rfl) _ _ _) _ _ _) _ _ _) _ _ _
def grey (t : V) : M V := pct "<span class=\"grey\">" t "</span>"
def GreyAt (t : V) (w : World) (s : S) (y : R V) : Prop := Pct "<span class=\"grey\">" t "</span>" w s y

/-! ### The links (:674-729) -/
def linkTo (url : T) (t : T) : V := .str (cs "<a href=\"" ++ (url ++ (cs "\">" ++ (t ++ cs "</a>"))))
def nameLink (name : T) : List V → M V
  | [] => return .str name
  | d :: l => match namesOf d with
    | some ns => match ns.lookup name with
      | some u => do return linkTo (← strM u) name
      | none => nameLink name l
    | none => do if (← call "in" [.str name, d]).truth = true then return linkTo (← strM (← call "getitem" [d, .str name])) name else nameLink name l
/-- The first table that has the name gives the address; without one the name stays as it is. -/
def NameLinkAt (name : T) (w : World) (y : R V) : List V → S → Prop
  | [], s => y = (.ok (.str name), s)
  | d :: l, s => (∀ ns, namesOf d = some ns → (∀ u, ns.lookup name = some u → Str u w s y fun u s => y = (.ok (.str (cs "<a href=\"" ++ (u ++ (cs "\">" ++ (name ++ cs "</a>"))))), s)) ∧ (ns.lookup name = none → NameLinkAt name w y l s)) ∧
    (namesOf d = none → On (w.ask "in" [.str name, d] s) y fun b s => (b.truth = true → On (w.ask "getitem" [d, .str name] s) y fun u s => Str u w s y fun u s => y = (.ok (.str (cs "<a href=\"" ++ (u ++ (cs "\">" ++ (name ++ cs "</a>"))))), s)) ∧ (¬b.truth = true → NameLinkAt name w y l s))
theorem nameLink_iff {n w y} : ∀ l s, NameLinkAt n w y l s ↔ y = nameLink n l w s
  | [], _ => Iff.rfl
  | d :: l, s => by
    unfold NameLinkAt nameLink
    cases namesOf d with
    | some ns =>
      simp only [Option.some.injEq, forall_eq', reduceCtorEq, false_implies, and_true]
      cases ns.lookup n with
      | some u => simp only [Option.some.injEq, forall_eq', reduceCtorEq, false_implies, and_true, bind_run]; exact str_iff fun _ _ => Iff.rfl
      | none => simp only [reduceCtorEq, false_implies, implies_true, true_and, true_implies]; exact nameLink_iff l s
    | none =>
      simp only [reduceCtorEq, false_implies, implies_true, true_and, true_implies, bind_run, ite_run, ask_run]
      exact on_iff fun _ _ => if_iff (on_iff fun _ _ => str_iff fun _ _ => Iff.rfl) (nameLink_iff l _)
/-- `hasattr(module, name) and getattr(module, name) is object` -/
def isThere (o m name : V) : M V := do if (← call "hasattr" [m, name]).truth = true then return .bool (decide ((← call "getattr" [m, name]) = o)) else return .bool false
def IsThere (o m name : V) (w : World) (s : S) (y : R V) (Yes No : S → Prop) : Prop := On (w.ask "hasattr" [m, name] s) y fun b s => (b.truth = true → On (w.ask "getattr" [m, name] s) y fun x s => (x = o → Yes s) ∧ (¬x = o → No s)) ∧ (¬b.truth = true → No s)
theorem isThere_iff {o m n w s y} {A B : S → Prop} {a b : S → R V} (h1 : ∀ s, A s ↔ y = a s) (h2 : ∀ s, B s ↔ y = b s) : IsThere o m n w s y A B ↔ y = Then (isThere o m n w s) fun v s => if v.truth = true then a s else b s := by
  unfold isThere; simp only [bind_run, ite_run, ask_run, then_then, then_ite]
  refine on_iff fun _ _ => if_iff (on_iff fun x _ => (if_iff (h1 _) (h2 _)).trans ?_) (h2 _)
  by_cases q : x = o <;> simp [q, pure_run, then_ok, V.truth]
def classLink (o modname : V) : M V := do
  let name ← readP o "__name__"
  let m ← call "sys.modules.get" [← readP o "__module__"]
  if (← isThere o m name).truth = true then
    let a ← strM (← readP m "__name__")
    let b ← strM name
    return .str (cs "<a href=\"" ++ (a ++ (cs ".html#" ++ (b ++ (cs "\">" ++ ((← strM (← call "classname" [o, modname])) ++ cs "</a>"))))))
  else call "classname" [o, modname]
/-- A class that stands in its module under its name gets a link to this place; any other one is written by classname. -/
def ClassLinkAt (o modname : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "__name__" w s y fun name s => ReadP o "__module__" w s y fun mn s => On (w.ask "sys.modules.get" [mn] s) y fun m s => IsThere o m name w s y
  (fun s => ReadP m "__name__" w s y fun a s => Str a w s y fun a s => Str name w s y fun b s => On (w.ask "classname" [o, modname] s) y fun c s => Str c w s y fun c s =>
    y = (.ok (.str (cs "<a href=\"" ++ (a ++ (cs ".html#" ++ (b ++ (cs "\">" ++ (c ++ cs "</a>"))))))), s)) fun s => y = w.ask "classname" [o, modname] s
theorem classLink_iff {o m w s y} : ClassLinkAt o m w s y ↔ y = classLink o m w s := by
  unfold classLink; simp only [bind_run, ite_run, ask_run]
  exact readP_iff fun _ _ => readP_iff fun _ _ => on_iff fun _ _ => isThere_iff (fun _ => readP_iff fun _ _ => str_iff fun _ _ => str_iff fun _ _ => on_iff fun _ _ => str_iff fun _ _ => Iff.rfl) fun _ => Iff.rfl
def parentUrl (o m name modname : V) : M V := do
  if (← isThere o m name).truth = true then
    let q ← textOr (← readP o "__qualname__") noIn
    if 46 ∈ q then
      let name := beforeDot (← asText (← readP o "__qualname__") "rpartition")
      if (← neM (← readP o "__module__") modname).truth = true then return .str ((← strM (← readP m "__name__")) ++ (cs ".html#" ++ name)) else return .str (cs "#" ++ name)
    else if (← neM (← readP o "__module__") modname).truth = true then return .str ((← pctM strM (← readP m "__name__")) ++ cs ".html") else return .none
  else return .none
def parentLink (o modname : V) : M V := do
  let name ← readP o "__name__"
  let m ← call "sys.modules.get" [← readP o "__module__"]
  let link ← parentUrl o m name modname
  if link.truth = true then return linkTo (← strM link) (← strM (← call "parentname" [o, modname])) else call "parentname" [o, modname]
/-- The address of the class or module around o: with the name before the last dot of `__qualname__` behind a #, and with the page of the module when this is another one; none when o does not stand in its module, or for a function of this module. -/
def ParentUrl (o m name modname : V) (w : World) (s : S) (y : R V) : Prop := IsThere o m name w s y (fun s => ReadP o "__qualname__" w s y fun q s => TextOr q noIn s y fun q =>
    (46 ∈ q → ReadP o "__qualname__" w s y fun q s => AsText q "rpartition" s y fun q => ∀ name, BeforeDot q name → ReadP o "__module__" w s y fun k s => Differs k modname w s y fun b s =>
      (b.truth = true → ReadP m "__name__" w s y fun a s => Str a w s y fun a s => y = (.ok (.str (a ++ (cs ".html#" ++ name))), s)) ∧ (¬b.truth = true → y = (.ok (.str (cs "#" ++ name)), s))) ∧
    (¬46 ∈ q → ReadP o "__module__" w s y fun k s => Differs k modname w s y fun b s => (b.truth = true → ReadP m "__name__" w s y fun a s => PctAt (fun v K => Str v w s y K) a s y fun a s => y = (.ok (.str (a ++ cs ".html")), s)) ∧ (¬b.truth = true → y = (.ok .none, s))))
  fun s => y = (.ok .none, s)
def ParentLinkAt (o modname : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "__name__" w s y fun name s => ReadP o "__module__" w s y fun mn s => On (w.ask "sys.modules.get" [mn] s) y fun m s => Step (ParentUrl o m name modname w s) y fun link s =>
  (link.truth = true → Str link w s y fun u s => On (w.ask "parentname" [o, modname] s) y fun c s => Str c w s y fun c s => y = (.ok (.str (cs "<a href=\"" ++ (u ++ (cs "\">" ++ (c ++ cs "</a>"))))), s)) ∧ (¬link.truth = true → y = w.ask "parentname" [o, modname] s)
theorem parentUrl_iff {o m n k w s y} : ParentUrl o m n k w s y ↔ y = parentUrl o m n k w s := by
  unfold parentUrl ParentUrl; simp only [bind_run, ite_run, the_iff fun _ => beforeDot_iff]
  exact isThere_iff (fun _ => readP_iff fun _ _ => textOr_iff fun _ => if_iff
      (readP_iff fun _ _ => asText_iff fun _ => readP_iff fun _ _ => differs_iff fun _ _ => if_iff (readP_iff fun _ _ => str_iff fun _ _ => Iff.rfl) Iff.rfl)
      (readP_iff fun _ _ => differs_iff fun _ _ => if_iff (readP_iff fun _ s => pctM_iff (f := strM) (F := fun v K => Str v w s _ K) (fun _ _ _ h => str_iff h) fun _ _ => Iff.rfl) Iff.rfl)) fun _ => Iff.rfl
theorem parentLink_iff {o m w s y} : ParentLinkAt o m w s y ↔ y = parentLink o m w s := by
  unfold parentLink ParentLinkAt; simp only [bind_run, ite_run, ask_run]
  exact readP_iff fun _ _ => readP_iff fun _ _ => on_iff fun _ _ => step_iff (fun _ => parentUrl_iff) fun _ _ => if_iff (str_iff fun _ _ => on_iff fun _ _ => str_iff fun _ _ => Iff.rfl) Iff.rfl
def moduleLink (o : V) : M V := do
  let a ← strM (← readP o "__name__")
  return linkTo (a ++ cs ".html") (← strM (← readP o "__name__"))
def ModuleLinkAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "__name__" w s y fun a s => Str a w s y fun a s => ReadP o "__name__" w s y fun b s => Str b w s y fun b s => y = (.ok (.str (cs "<a href=\"" ++ ((a ++ cs ".html") ++ (cs "\">" ++ (b ++ cs "</a>"))))), s)
theorem moduleLink_iff {o w s y} : ModuleLinkAt o w s y ↔ y = moduleLink o w s := by unfold moduleLink; simp only [bind_run]; exact readP_iff fun _ _ => str_iff fun _ _ => readP_iff fun _ _ => str_iff fun _ _ => Iff.rfl
def modPkgLink (info : V) : M V := do
  let (name, path, ispackage, shadowed) ← quad info
  if shadowed.truth = true then call "self.grey" [name]
  else
    let url ← (if path.truth = true then do let p ← strM path; return .str (p ++ (cs "." ++ ((← strM name) ++ cs ".html"))) else pct "" name ".html")
    let t ← (if ispackage.truth = true then pct "<strong>" name "</strong>&nbsp;(package)" else return name)
    let u ← strM url
    return linkTo u (← strM t)
/-- A module that another one hides is grey, without a link; the page is named by the path, when there is one, and the name; a package is strong and says so. -/
def ModPkgLinkAt (info : V) (w : World) (s : S) (y : R V) : Prop := IsQuad info s y fun name path ispackage shadowed => (shadowed.truth = true → y = w.ask "self.grey" [name] s) ∧ (¬shadowed.truth = true →
  Step (fun x => (path.truth = true → Str path w s x fun p s => Str name w s x fun n s => x = (.ok (.str (p ++ (cs "." ++ (n ++ cs ".html")))), s)) ∧ (¬path.truth = true → Pct "" name ".html" w s x)) y fun url s =>
  Step (fun x => (ispackage.truth = true → Pct "<strong>" name "</strong>&nbsp;(package)" w s x) ∧ (¬ispackage.truth = true → x = (.ok name, s))) y fun t s =>
  Str url w s y fun u s => Str t w s y fun t s => y = (.ok (.str (cs "<a href=\"" ++ (u ++ (cs "\">" ++ (t ++ cs "</a>"))))), s))
theorem modPkgLink_iff {i w s y} : ModPkgLinkAt i w s y ↔ y = modPkgLink i w s := by
  unfold modPkgLink; simp only [bind_run, ite_run]
  exact quad_iff fun _ _ _ _ => if_iff Iff.rfl (step_iff (fun _ => if_iff (str_iff fun _ _ => str_iff fun _ _ => Iff.rfl) pct_iff) fun _ _ => step_iff (fun _ => if_iff pct_iff Iff.rfl) fun _ _ => str_iff fun _ _ => str_iff fun _ _ => Iff.rfl)
def fileLink (url path : V) : M V := do let u ← strM url; return linkTo (cs "file:" ++ u) (← strM path)
def FileLinkAt (url path : V) (w : World) (s : S) (y : R V) : Prop := Str url w s y fun u s => Str path w s y fun p s => y = (.ok (.str (cs "<a href=\"" ++ ((cs "file:" ++ u) ++ (cs "\">" ++ (p ++ cs "</a>"))))), s)
theorem fileLink_iff {u p w s y} : FileLinkAt u p w s y ↔ y = fileLink u p w s := by unfold fileLink; simp only [bind_run]; exact str_iff fun _ _ => str_iff fun _ _ => Iff.rfl

/-! ### formattree, formatvalue, docdata, docother, index (:772-789, 1067-1069, 1155-1189) -/
def unboundX : X := builtinX "UnboundLocalError" ["NameError"] (cs "cannot access local variable 'c' where it is not associated with a value")
def tellAll (n : String) (last : List V) : List V → List T → M (List T)
  | [], a => return a
  | b :: l, a => do tellAll n last l (a ++ [← told n (b :: last)])
def joinT (p : T) : List T → T := joinS p
def treeGo (modname parent : V) : List V → T → Option V → M V
  | [], r, _ => return .str (cs "<dl>\n" ++ (r ++ cs "</dl>\n"))
  | e :: l, r, c => match tupleOf e with
    | some [c, bases] => do
      let k ← told "self.classlink" [c, modname]
      match tupleOf bases with
      | none => raise badShape
      | some bs =>
        let ps ← (if bs ≠ [] ∧ bs ≠ [parent] then do return cs "(" ++ (joinT (cs ", ") (← tellAll "self.classlink" [modname] bs []) ++ cs ")") else return [])
        treeGo modname parent l (r ++ (cs "<dt class=\"heading-text\">" ++ (k ++ (ps ++ cs "\n</dt>")))) (some c)
    | some _ => raise badShape
    | none => if e.members = none then treeGo modname parent l r c else match c with
      | none => raise unboundX
      | some k => do
        let t ← told "self.formattree" [e, modname, k]
        treeGo modname parent l (r ++ (cs "<dd>\n" ++ (t ++ cs "</dd>\n"))) c
def formatTree (tree modname parent : V) : M V := do treeGo modname parent (← listM tree) [] none
def formatTreeA (tree modname : V) (parent : Option V) : M V := formatTree tree modname (dflt parent .none)
def TellAll (n : String) (last : List V) (w : World) (y : R V) (K : List T → S → Prop) : List V → List T → S → Prop
  | [], a, s => K a s
  | b :: l, a, s => Told n (b :: last) w s y fun t s => TellAll n last w y K l (a ++ [t]) s
theorem tellAll_iff {n last w y K} {k : List T → S → R V} (h : ∀ a s, K a s ↔ y = k a s) : ∀ l a s, TellAll n last w y K l a s ↔ y = Then (tellAll n last l a w s) k
  | [], a, s => h a s
  | b :: l, a, s => by unfold TellAll tellAll; simp only [bind_run, then_then]; exact told_iff_ fun _ _ => tellAll_iff h l _ _
/-! What a generator does with a StopIteration of a call in it, and what `map` does -/
theorem then_tried {α β γ : Type} (r : R α) (c) (g : X → S → R β) (k : α → S → R β) (l : β → S → R γ) : Then (Else r c g k) l = Else r c (fun e s => Then (g e s) l) fun a s => Then (k a s) l := by
  rcases r with ⟨e | a, s⟩
  · unfold Else; simp only; split <;> rfl
  · rfl
/-- The texts that a generator expression gives; a StopIteration in it is a RuntimeError. -/
def genTexts (m : M (List T)) : M (List T) := fun w s =>
  Else (Then (m w s) fun l s => (.ok (V.list (l.map V.str)), s)) ["StopIteration"] (fun _ s => (.error (builtinX "RuntimeError" [] (cs "generator raised StopIteration")), s)) fun v s => textsM v w s
def GenTexts (P : (R V) → (List T → S → Prop) → Prop) (y : R V) (K : List T → S → Prop) : Prop :=
  Tried (fun x => P x fun l s => x = (.ok (V.list (l.map V.str)), s)) ["StopIteration"] y (fun _ s => y = (.error (builtinX "RuntimeError" [] (cs "generator raised StopIteration")), s)) fun v s => IsTexts v s y fun l => K l s
theorem genTexts_iff {P} {m : M (List T)} {w s y} {K : List T → S → Prop} {k : List T → S → R V} (hP : ∀ x (K : List T → S → Prop) (k : List T → S → R V), (∀ l s, K l s ↔ x = k l s) → (P x K ↔ x = Then (m w s) k))
    (h : ∀ l s, K l s ↔ y = k l s) : GenTexts P y K ↔ y = Then (genTexts m w s) k := by
  unfold genTexts GenTexts; rw [then_tried]
  exact tried_iff (fun x => hP x _ _ fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) fun _ _ => isTexts_iff fun _ => h _ _
/-- `map(f, l)`: a StopIteration of f is the end of it, and the texts before it are all that come. -/
def tellTill (n : String) (last : List V) : List V → List T → M (List T)
  | [], a => return a
  | b :: l, a => fun w s => Else (call n (b :: last) [] w s) ["StopIteration"] (fun _ s => (.ok a, s)) fun v s => Then (text v w s) fun t s => tellTill n last l (a ++ [t]) w s
def TellTill (n : String) (last : List V) (w : World) (y : R V) (K : List T → S → Prop) : List V → List T → S → Prop
  | [], a, s => K a s
  | b :: l, a, s => Or (w.ask n (b :: last) s) ["StopIteration"] y (fun _ s => K a s) fun v s => IsText v s y fun t => TellTill n last w y K l (a ++ [t]) s
theorem tellTill_iff {n last w y K} {k : List T → S → R V} (h : ∀ a s, K a s ↔ y = k a s) : ∀ l a s, TellTill n last w y K l a s ↔ y = Then (tellTill n last l a w s) k
  | [], a, s => h a s
  | b :: l, a, s => by
    unfold TellTill tellTill; simp only [ask_run, then_tried, then_then]
    exact or_iff (fun _ _ => h _ _) fun _ _ => isText_iff fun _ => tellTill_iff h l _ _
/-- An entry that is a pair is a class with its bases, which are written when there are any others than the parent; a list has the classes below the last one, and is an error when there is none. -/
def TreeAt (modname parent : V) (w : World) (y : R V) : List V → T → Option V → S → Prop
  | [], r, _, s => y = (.ok (.str (cs "<dl>\n" ++ (r ++ cs "</dl>\n"))), s)
  | e :: l, r, c, s =>
    (∀ c bases, tupleOf e = some [c, bases] → Told "self.classlink" [c, modname] w s y fun k s => (tupleOf bases = none → y = (.error badShape, s)) ∧ ∀ bs, tupleOf bases = some bs →
      let On_ (ps : T) (s : S) : Prop := TreeAt modname parent w y l (r ++ (cs "<dt class=\"heading-text\">" ++ (k ++ (ps ++ cs "\n</dt>")))) (some c) s
      (bs ≠ [] ∧ bs ≠ [parent] → TellAll "self.classlink" [modname] w y (fun ps s => On_ (cs "(" ++ (joinS (cs ", ") ps ++ cs ")")) s) bs [] s) ∧ (¬(bs ≠ [] ∧ bs ≠ [parent]) → On_ [] s)) ∧
    (∀ x, tupleOf e = some x → x.length ≠ 2 → y = (.error badShape, s)) ∧
    (tupleOf e = none → (e.members = none → TreeAt modname parent w y l r c s) ∧ (¬e.members = none →
      (c = none → y = (.error (builtinX "UnboundLocalError" ["NameError"] (cs "cannot access local variable 'c' where it is not associated with a value")), s)) ∧
      ∀ k, c = some k → Told "self.formattree" [e, modname, k] w s y fun t s => TreeAt modname parent w y l (r ++ (cs "<dd>\n" ++ (t ++ cs "</dd>\n"))) c s))
def FormatTreeAt (tree modname parent : V) (w : World) (s : S) (y : R V) : Prop := IsList tree s y fun l => TreeAt modname parent w y l [] none s
theorem tree_iff {m p w y} : ∀ l r c s, TreeAt m p w y l r c s ↔ y = treeGo m p l r c w s
  | [], _, _, _ => Iff.rfl
  | e :: l, r, c, s => by
    unfold TreeAt treeGo
    cases tupleOf e with
    | none =>
      simp only [reduceCtorEq, false_implies, implies_true, true_and, true_implies, ite_run]
      refine if_iff (tree_iff l r c s) ?_
      cases c with
      | none => simp only [reduceCtorEq, false_implies, implies_true, and_true, true_implies]; exact Iff.rfl
      | some k => simp only [Option.some.injEq, forall_eq', reduceCtorEq, false_implies, true_and, bind_run]; exact told_iff_ fun _ _ => tree_iff l _ _ _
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
          exact if_iff (tellAll_iff (fun _ _ => tree_iff l _ _ _) _ _ _) (tree_iff l _ _ _)
theorem formatTree_iff {t m p w s y} : FormatTreeAt t m p w s y ↔ y = formatTree t m p w s := by unfold formatTree; rw [bind_run]; exact isList_iff fun _ => tree_iff _ _ _ _
def formatValue (o : V) : M V := do let t ← told "self.repr" [o]; call "self.grey" [.str (61 :: t)]
def FormatValueAt (o : V) (w : World) (s : S) (y : R V) : Prop := Told "self.repr" [o] w s y fun t s => y = w.ask "self.grey" [.str (cs "=" ++ t)] s
theorem formatValue_iff {o w s y} : FormatValueAt o w s y ↔ y = formatValue o w s := by unfold formatValue; rw [bind_run]; exact told_iff_ fun _ _ => Iff.rfl
def docData (o name : V) : M V := do
  let a ← (if Full name then pct "<dl><dt><strong>" name "</strong></dt>\n" else return st "")
  let doc ← call "self.markup" [← call "getdoc" [o], .meth (cs "self.preformat")]
  let b ← (if doc.truth = true then pct "<dd><span class=\"code\">" doc "</span></dd>\n" else return st "")
  return .str ((← text a) ++ ((← text b) ++ cs "</dl>\n"))
/-- mod, cl and all further arguments are not looked at. -/
def docDataA (o : V) (name _mod _cl : Option V) (_ignored : List V) : M V := docData o (dflt name .none)
def DocDataAt (o name : V) (w : World) (s : S) (y : R V) : Prop :=
  Step (fun x => (Full name → Pct "<dl><dt><strong>" name "</strong></dt>\n" w s x) ∧ (¬Full name → x = (.ok (.str []), s))) y fun a s => On (w.ask "getdoc" [o] s) y fun d s => On (w.ask "self.markup" [d, .meth (cs "self.preformat")] s) y fun doc s =>
  Step (fun x => (doc.truth = true → Pct "<dd><span class=\"code\">" doc "</span></dd>\n" w s x) ∧ (¬doc.truth = true → x = (.ok (.str []), s))) y fun b s => IsText a s y fun a => IsText b s y fun b => y = (.ok (.str (a ++ (b ++ cs "</dl>\n"))), s)
theorem docData_iff {o n w s y} : DocDataAt o n w s y ↔ y = docData o n w s := by
  unfold docData; simp only [bind_run, ite_run, ask_run]
  exact step_iff (fun _ => if_iff pct_iff Iff.rfl) fun _ _ => on_iff fun _ _ => on_iff fun _ _ => step_iff (fun _ => if_iff pct_iff Iff.rfl) fun _ _ => isText_iff fun _ => isText_iff fun _ => Iff.rfl
def docOther (o name : V) : M V := do
  let lhs ← (if Full name then pct "<strong>" name "</strong> = " else return st "")
  let t ← told "self.repr" [o]
  return .str ((← text lhs) ++ t)
def docOtherA (o : V) (name _mod : Option V) (_ignored : List V) : M V := docOther o (dflt name .none)
def DocOtherAt (o name : V) (w : World) (s : S) (y : R V) : Prop := Step (fun x => (Full name → Pct "<strong>" name "</strong> = " w s x) ∧ (¬Full name → x = (.ok (.str []), s))) y fun l s =>
  Told "self.repr" [o] w s y fun t s => IsText l s y fun l => y = (.ok (.str (l ++ t)), s)
theorem docOther_iff {o n w s y} : DocOtherAt o n w s y ↔ y = docOther o n w s := by
  unfold docOther; simp only [bind_run, ite_run]; exact step_iff (fun _ => if_iff pct_iff Iff.rfl) fun _ _ => told_iff_ fun _ _ => isText_iff fun _ => Iff.rfl
end PyLean.TextLibs.Pdb.Out.Dt.Pd
