import PyLean.TextLibs.Tb.World
import PyLean.CoreLibs.Cli.Steps
import PyLean.UnicodeObj.CodecsPyModel

/-! `_append_doc` and `_extend_docstrings` (Lib/email/_policybase.py:103-119) on actual docstrings -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace PyLean.TextLibs.Em.Dx

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Tb (T)

abbrev Exc := String × T
/-- What a class of an mro says of a name: no such attribute (none), or its docstring, None or a text -/
abbrev Look := Option (Option T)
/-- The attributes of the class in the order of its dict, each with its docstring and what the classes in the mros of the bases, one after another, have for its name, with their own names -/
structure Attr where
  name : T
  doc : Option T
  looks : List (T × Look)
/-- `cls`: its docstring, that of `cls.__bases__[0]`, and its attributes -/
structure Cls where
  doc : Option T
  base0 : Option T
  attrs : List Attr
def plus (d : Option T) : Bool := match d with | some (43 :: _) => true | _ => false
/-- `%.100s` of a class name: the whole characters that fit in 100 bytes of UTF-8. A class name has no surrogate, so each number is a character. -/
def cutName (c : T) : T := (UnicodeObj.CodecsPy.cutUtf8 100 (c.map Char.ofNat)).map Char.toNat
/-- `type.__getattribute__`, Objects/typeobject.c:6724-6728; the name of the attribute is whole -/
def noAttr (c n : T) : Exc := ("AttributeError", cs "type object '" ++ cutName c ++ cs "' has no attribute '" ++ n ++ cs "'")
def noneDoc : Exc := ("AttributeError", cs "'NoneType' object has no attribute 'rsplit'")
def oneLine : Exc := ("IndexError", cs "list index out of range")
/-- `doc.rsplit('\n', 1)[0]` -/
def headOf (d : T) : T := if 10 ∈ d then ((d.reverse.dropWhile (· ≠ 10)).drop 1).reverse else d
/-- `_append_doc(doc, added_doc)` for a doc that is a text -/
def appendDoc (doc added : T) : Except Exc T :=
  if 10 ∈ added then .ok (headOf doc ++ [10] ++ (added.dropWhile (· ≠ 10)).drop 1) else .error oneLine
/-- The inner loop: the new docstring of an attribute that has added -/
def search (name added : T) : List (T × Look) → Except Exc T
  | [] => .ok added
  | (c, none) :: _ => .error (noAttr c name)
  | (_, some d) :: r => match d with
    | some (x :: t) => appendDoc (x :: t) added
    | _ => search name added r
def attrLoop : List Attr → List (Option T) × Option Exc
  | [] => ([], none)
  | a :: r => match a.doc with
    | some (43 :: t) => match search a.name (43 :: t) a.looks with
      | .ok d => ((some d) :: (attrLoop r).1, (attrLoop r).2)
      | .error e => (a.doc :: r.map Attr.doc, some e)
    | _ => (a.doc :: (attrLoop r).1, (attrLoop r).2)
/-- The docstrings of the class and of its attributes afterwards, and what was raised -/
abbrev Fn := Cls → Option T × List (Option T) × Option Exc
def extend : Fn := fun c =>
  match c.doc with
  | some (43 :: t) => match c.base0 with
    | none => (c.doc, c.attrs.map Attr.doc, some noneDoc)
    | some b => match appendDoc b (43 :: t) with
      | .error e => (c.doc, c.attrs.map Attr.doc, some e)
      | .ok d => (some d, attrLoop c.attrs)
  | _ => (c.doc, attrLoop c.attrs)

/-! ### What it does -/
/-- doc without its last line, a line end, and added without its first line; without a line end doc is taken whole, and added has nothing to give -/
inductive Joined (doc added : T) : Except Exc T → Prop
  | both {a b l r} (h1 : doc = a ++ 10 :: b) (h2 : 10 ∉ b) (h3 : added = l ++ 10 :: r) (h4 : 10 ∉ l) : Joined doc added (.ok (a ++ [10] ++ r))
  | whole {l r} (h1 : 10 ∉ doc) (h3 : added = l ++ 10 :: r) (h4 : 10 ∉ l) : Joined doc added (.ok (doc ++ [10] ++ r))
  | one (h : 10 ∉ added) : Joined doc added (.error oneLine)
def Silent (x : T × Look) : Prop := x.2 = some none ∨ x.2 = some (some [])
/-- What becomes of one attribute: the first class, in the order of the bases and of their mros, that does not have the name or has it with a docstring that is not empty -/
inductive New (a : Attr) : Except Exc (Option T) → Prop
  | same (h : plus a.doc = false) : New a (.ok a.doc)
  | nobody (h : plus a.doc = true) (h2 : ∀ x ∈ a.looks, Silent x) : New a (.ok a.doc)
  | missing {pre c post} (h : plus a.doc = true) (h2 : a.looks = pre ++ (c, none) :: post) (h3 : ∀ x ∈ pre, Silent x) : New a (.error (noAttr c a.name))
  | found {pre c post d added r} (h : a.doc = some added) (h1 : plus a.doc = true) (h2 : a.looks = pre ++ (c, some (some d)) :: post) (h3 : ∀ x ∈ pre, Silent x) (h4 : d ≠ []) (h5 : Joined d added r) : New a (r.map some)
/-- The attributes one after another; one that raises, and those behind it, keep their docstrings -/
inductive Many : List Attr → List (Option T) → Option Exc → Prop
  | nil : Many [] [] none
  | step {a r d l e} (h : New a (.ok d)) (h2 : Many r l e) : Many (a :: r) (d :: l) e
  | stop {a r e} (h : New a (.error e)) : Many (a :: r) (a.doc :: r.map Attr.doc) (some e)
/-- `_extend_docstrings(cls)`: only docstrings that begin with + change. That of the class takes the docstring of its first base without the last line, and then its own lines after the first; that of an attribute takes the same from the first class in the mros of all bases that has the name with a docstring that is not empty. A class on the way without the name is an AttributeError, even if a later one has it; if none has a docstring, the + stays. A docstring with + but without a second line is an IndexError, a first base without docstring an AttributeError. The class comes first, then the attributes in order; an error keeps what was done before. Every class has such an outcome, and only one. -/
def ExtendLaw (f : Fn) : Prop := ∀ c,
  (plus c.doc = false → (f c).1 = c.doc ∧ Many c.attrs (f c).2.1 (f c).2.2) ∧
  (plus c.doc = true → c.base0 = none → f c = (c.doc, c.attrs.map Attr.doc, some noneDoc)) ∧
  (∀ b added, c.doc = some added → plus c.doc = true → c.base0 = some b →
    (∀ d, Joined b added (.ok d) → (f c).1 = some d ∧ Many c.attrs (f c).2.1 (f c).2.2) ∧
    (∀ e, Joined b added (.error e) → f c = (c.doc, c.attrs.map Attr.doc, some e)))
theorem cut1 {l r : T} (h : 10 ∉ l) : ((l ++ 10 :: r).dropWhile (· ≠ 10)).drop 1 = r := by
  rw [List.dropWhile_append_of_pos (fun x hx => by have : x ≠ 10 := fun e => h (e ▸ hx); simpa using this)]; simp
theorem head_cut {a b : T} (h : 10 ∉ b) : headOf (a ++ 10 :: b) = a := by
  unfold headOf; rw [if_pos (by simp)]
  have : (a ++ 10 :: b).reverse = b.reverse ++ 10 :: a.reverse := by simp
  rw [this, cut1 (by simpa using h)]; simp
theorem joined_eq {doc added : T} {r : Except Exc T} (h : Joined doc added r) : appendDoc doc added = r := by
  unfold appendDoc
  cases h with
  | both h1 h2 h3 h4 => subst h1; subst h3; rw [if_pos (by simp), head_cut h2, cut1 h4]
  | whole h1 h3 h4 => subst h3; rw [if_pos (by simp), cut1 h4]; unfold headOf; rw [if_neg h1]
  | one h => rw [if_neg h]
theorem split1 : ∀ (s : T), 10 ∈ s → ∃ l r, s = l ++ 10 :: r ∧ 10 ∉ l
  | x :: s, h => by
    by_cases e : x = 10
    · exact ⟨[], s, by simp [e], by simp⟩
    · obtain ⟨l, r, a, b⟩ := split1 s (by simpa [Ne.symm e] using h)
      exact ⟨x :: l, r, by simp [a], by simp [b, Ne.symm e]⟩
theorem joined_ex (doc added : T) : Joined doc added (appendDoc doc added) := by
  by_cases h : 10 ∈ added
  · obtain ⟨l, r, a, b⟩ := split1 added h
    by_cases h2 : 10 ∈ doc
    · obtain ⟨l', r', a', b'⟩ := split1 doc.reverse (by simpa using h2)
      have : doc = r'.reverse ++ 10 :: l'.reverse := by rw [← List.reverse_reverse doc, a']; simp
      have j := Joined.both this (by simpa using b') a b
      rwa [joined_eq j]
    · have j := Joined.whole h2 a b; rwa [joined_eq j]
  · have j := Joined.one (doc := doc) h; rwa [joined_eq j]
theorem search_new (a : Attr) (added : T) (ha : a.doc = some added) (hp : plus a.doc = true) : ∀ (l pre : List (T × Look)), a.looks = pre ++ l → (∀ x ∈ pre, Silent x) → New a ((search a.name added l).map some)
  | [], pre, h, hs => by
    show New a (.ok (some added)); rw [← ha]; exact .nobody hp fun x hx => hs x (by rw [h] at hx; simpa using hx)
  | (c, none) :: r, pre, h, hs => .missing hp h hs
  | (c, some none) :: r, pre, h, hs => search_new a added ha hp r (pre ++ [(c, some none)]) (by simp [h]) (fun x hx => by
      rcases List.mem_append.1 hx with hx | hx
      · exact hs x hx
      · cases List.mem_singleton.1 hx; exact .inl rfl)
  | (c, some (some [])) :: r, pre, h, hs => search_new a added ha hp r (pre ++ [(c, some (some []))]) (by simp [h]) (fun x hx => by
      rcases List.mem_append.1 hx with hx | hx
      · exact hs x hx
      · cases List.mem_singleton.1 hx; exact .inr rfl)
  | (c, some (some (x :: t))) :: r, pre, h, hs => .found ha hp h hs (by simp) (joined_ex _ _)
theorem plus_iff {d : Option T} (h : plus d = true) : ∃ t, d = some (43 :: t) := by
  unfold plus at h; split at h
  · exact ⟨_, rfl⟩
  · cases h
theorem loop_many : ∀ l : List Attr, Many l (attrLoop l).1 (attrLoop l).2
  | [] => .nil
  | a :: r => by
    have ih := loop_many r
    cases h : plus a.doc with
    | true =>
      obtain ⟨t, e⟩ := plus_iff h
      have n := search_new a _ e h a.looks [] rfl (by simp)
      unfold attrLoop; simp only [e]
      cases hs : search a.name (43 :: t) a.looks with
      | ok d => rw [hs] at n; exact .step n ih
      | error x => rw [hs] at n; dsimp only; rw [← e]; exact .stop n
    | false =>
      have : attrLoop (a :: r) = (a.doc :: (attrLoop r).1, (attrLoop r).2) := by
        rw [attrLoop]; split
        · next e => rw [e] at h; cases h
        · rfl
      rw [this]; exact .step (.same h) ih
theorem extendLaw_proven : ExtendLaw extend := by
  intro c
  refine ⟨fun h => ?_, fun h hb => ?_, fun b added ha h hb => ?_⟩
  · have : extend c = (c.doc, attrLoop c.attrs) := by
      unfold extend; split
      · next e => rw [e] at h; cases h
      · rfl
    rw [this]; exact ⟨rfl, loop_many _⟩
  · obtain ⟨t, e⟩ := plus_iff h; unfold extend; simp only [e, hb]
  · obtain ⟨t, e⟩ := plus_iff h; rw [ha] at e; cases e
    refine ⟨fun d j => ?_, fun x j => ?_⟩
    · unfold extend; simp only [ha, hb, joined_eq j]; exact ⟨trivial, loop_many _⟩
    · unfold extend; simp only [ha, hb, joined_eq j]
/-- The outcome is fixed -/
theorem new_only {a : Attr} {x y : Except Exc (Option T)} (h : New a x) (h' : New a y) : x = y := by
  have key : ∀ {x}, New a x → x = if plus a.doc = true then (search a.name (a.doc.getD []) a.looks).map some else .ok a.doc := by
    intro x h
    have sk : ∀ (pre post : List (T × Look)) (s : T), (∀ x ∈ pre, Silent x) → search a.name s (pre ++ post) = search a.name s post := by
      intro pre post s h
      induction pre with
      | nil => rfl
      | cons p pre ih =>
        have q := h p (.head _); obtain ⟨c, l⟩ := p
        rcases q with q | q <;> (dsimp only at q; subst q; exact ih fun x hx => h x (.tail _ hx))
    cases h with
    | same h => rw [if_neg (by rw [h]; decide)]
    | nobody h h2 =>
      obtain ⟨t, e⟩ := plus_iff h
      rw [if_pos h, ← List.append_nil a.looks, sk _ _ _ h2, e]; rfl
    | missing h h2 h3 => rw [if_pos h, h2, sk _ _ _ h3]; rfl
    | found h h1 h2 h3 h4 h5 =>
      rw [if_pos h1, h2, sk _ _ _ h3, h]
      next d _ _ => cases d with
        | nil => exact absurd rfl h4
        | cons x t => rw [← joined_eq h5]; rfl
  rw [key h, key h']
theorem many_only {l : List Attr} {d d' : List (Option T)} {e e' : Option Exc} (h : Many l d e) : Many l d' e' → d = d' ∧ e = e' := by
  induction h generalizing d' e' with
  | nil => intro h; cases h; exact ⟨rfl, rfl⟩
  | step h h2 ih =>
    intro h'; cases h' with
    | step k k2 => obtain ⟨rfl, rfl⟩ := ih k2; cases new_only h k; exact ⟨rfl, rfl⟩
    | stop k => cases new_only h k
  | stop h =>
    intro h'; cases h' with
    | step k k2 => cases new_only h k
    | stop k => cases new_only h k; exact ⟨rfl, rfl⟩
theorem extend_only {f : Fn} (h : ExtendLaw f) (c : Cls) : f c = extend c := by
  obtain ⟨a, b, d⟩ := h c; obtain ⟨a', b', d'⟩ := extendLaw_proven c
  cases hp : plus c.doc with
  | false =>
    obtain ⟨x, y⟩ := a hp; obtain ⟨x', y'⟩ := a' hp
    obtain ⟨p, q⟩ := many_only y y'
    exact Prod.ext (by rw [x, x']) (Prod.ext p q)
  | true =>
    cases hb : c.base0 with
    | none => rw [b hp hb, b' hp hb]
    | some z =>
      obtain ⟨t, e⟩ := plus_iff hp
      have j := joined_ex z (43 :: t)
      cases r : appendDoc z (43 :: t) with
      | ok w =>
        rw [r] at j
        obtain ⟨x, y⟩ := (d z _ e hp hb).1 w j; obtain ⟨x', y'⟩ := (d' z _ e hp hb).1 w j
        obtain ⟨p, q⟩ := many_only y y'
        exact Prod.ext (by rw [x, x']) (Prod.ext p q)
      | error w => rw [r] at j; rw [(d z _ e hp hb).2 w j, (d' z _ e hp hb).2 w j]

/-! ### Wrong functions -/
def one (doc : T) (looks : List (T × Look)) : Cls := ⟨none, none, [⟨cs "f", some doc, looks⟩]⟩
def pl : T := cs "+\nz"
/-- A class without the name is passed over -/
theorem dx_wrong1 : ¬ ExtendLaw fun c => extend { c with attrs := c.attrs.map fun a => { a with looks := a.looks.filter fun x => x.2.isSome } } := fun h =>
  absurd (extend_only h (one pl [(cs "B", none), (cs "C", some (some (cs "d")))])) (by decide)
/-- The first class decides, even if its docstring is None -/
theorem dx_wrong2 : ¬ ExtendLaw fun c => extend { c with attrs := c.attrs.map fun a => { a with looks := a.looks.take 1 } } := fun h =>
  absurd (extend_only h (one pl [(cs "B", some none), (cs "C", some (some (cs "d")))])) (by decide)
/-- doc is taken only up to its first line end -/
theorem dx_wrong3 : ¬ ExtendLaw fun c => extend { c with attrs := c.attrs.map fun a => { a with looks := a.looks.map fun x => (x.1, x.2.map fun d => d.map fun s => s.takeWhile (· ≠ 10)) } } := fun h =>
  absurd (extend_only h (one pl [(cs "B", some (some (cs "a\nb\nc")))])) (by decide)
/-- The + stays off if nobody has a docstring -/
theorem dx_wrong4 : ¬ ExtendLaw fun c => ((extend c).1, (extend c).2.1.map (fun d => d.map fun s => if s.head? = some 43 then s.drop 1 else s), (extend c).2.2) := fun h =>
  absurd (extend_only h (one pl [])) (by decide)
/-- A docstring with only the line of the + is kept, without an error -/
theorem dx_wrong5 : ¬ ExtendLaw fun c => ((extend c).1, (extend c).2.1, if (extend c).2.2 = some oneLine then none else (extend c).2.2) := fun h =>
  absurd (extend_only h (one (cs "+") [(cs "B", some (some (cs "d")))])) (by decide)
/-- The message with the class name as `nm` gives it is refused -/
def NameWrong (nm : T → T) : Prop :=
    ¬ ExtendLaw fun k => match k.attrs with
      | [⟨n, some (43 :: _), (c, none) :: _⟩] => ((extend k).1, (extend k).2.1, some ("AttributeError", cs "type object '" ++ (nm c ++ (cs "' has no attribute '" ++ n ++ cs "'"))))
      | _ => extend k
theorem dx_name {nm : T → T} {c : T} (h : cutName c ≠ nm c) : NameWrong nm := by
  intro H
  have := extend_only H (one pl [(c, none)])
  have : some (cs "type object '" ++ (nm c ++ (cs "' has no attribute '" ++ cs "f" ++ cs "'"))) =
      some (cs "type object '" ++ cutName c ++ cs "' has no attribute '" ++ cs "f" ++ cs "'") := congrArg (fun x => x.2.2.map (·.2)) this
  have := Option.some.inj this
  simp only [List.append_assoc] at this
  exact h (List.append_cancel_right (List.append_cancel_left this)).symm
/-- The name whole -/
theorem dx_wrong6 : NameWrong id := dx_name (c := List.replicate 101 97) (by decide)
/-- 100 characters of it, not 100 bytes -/
theorem dx_wrong7 : NameWrong (List.take 100) := dx_name (c := List.replicate 100 233) (by decide)
def ExtendLawHere : Prop := ExtendLaw extend
theorem extendLawHere : ExtendLawHere := extendLaw_proven
end PyLean.TextLibs.Em.Dx
