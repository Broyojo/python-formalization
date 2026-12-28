import PyLean.TextLibs.Rt.Time

/-! `StrFormatStyle.validate` (Lib/logging/__init__.py:489-505) on actual format texts, with the languages of its two regular expressions -/

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace PyLean.TextLibs.Rt.Bv

open PyLean PyLean.TextLibs.Sh PyLean.TextLibs.Op
open PyLean.CoreLibs.Cli (raise tryX cs bind_run pure_run raise_run)

/-! ### Sets of texts, and matchers for them -/

abbrev Lang := T → Prop
def One (p : Nat → Bool) : Lang := fun x => ∃ c, x = [c] ∧ p c = true
def Many (p : Nat → Bool) : Lang := fun x => x ≠ [] ∧ ∀ c ∈ x, p c = true
def Sq (A B : Lang) : Lang := fun x => ∃ a b, x = a ++ b ∧ A a ∧ B b
def Alt (A B : Lang) : Lang := fun x => A x ∨ B x
def Opt (A : Lang) : Lang := fun x => x = [] ∨ A x
def Rep (A : Lang) : Lang := fun x => ∃ l : List T, x = l.flatten ∧ ∀ y ∈ l, A y
infixr:60 " ⬝ " => Sq
def digit (c : Nat) : Bool := UnicodeObj.isDecimalDigit c
/-- A letter or a digit of Unicode, or `_` -/
def word (c : Nat) : Bool := UnicodeObj.isAlnum c || c == 95
def among (t : T) (c : Nat) : Bool := t.contains c
/-- `$`: nothing or a line feed is left -/
def Tail (r : T) : Prop := r = [] ∨ r = [10]
/-- A number or a word, and then any number of `.word` and `[text]` -/
def FieldName : Lang := Alt (Many digit) (Many word) ⬝ Rep (Alt (One (among [46]) ⬝ Many word) (One (among [91]) ⬝ Many (fun c => c != 93) ⬝ One (among [93]))) ⬝ Tail
/-- A number or a word in braces -/
def Num : Lang := Alt (Many digit) (One (among [123]) ⬝ Many word ⬝ One (among [125]))
/-- The letters of the types, large or small, and U+017F, which counts as a small s here -/
def typeChars : T := cs "bcdefgnosx%BCDEFGNOSX" ++ [383]
/-- `[[fill]align][sign][#][0][width][grouping][.precision][type]` -/
def FormatSpec : Lang := Opt (Opt (One (fun c => c != 10)) ⬝ One (among (cs "<>=^"))) ⬝ Opt (One (among (cs "+ -"))) ⬝ Opt (One (among [35])) ⬝ Opt (One (among [48])) ⬝ Opt Num ⬝ Opt (One (among (cs ",_"))) ⬝
  Opt (One (among [46]) ⬝ Num) ⬝ Opt (One (among typeChars)) ⬝ Tail

/-- A matcher gives all that can be left behind a match at the start. -/
abbrev Mch := T → List T
def one (p : Nat → Bool) : Mch | c :: r => if p c = true then [r] else [] | [] => []
def many (p : Nat → Bool) : Mch | c :: r => if p c = true then r :: many p r else [] | [] => []
def sq (a b : Mch) : Mch := fun t => (a t).flatMap b
def alt (a b : Mch) : Mch := fun t => a t ++ b t
def opt (a : Mch) : Mch := fun t => t :: a t
def rep (a : Mch) : Nat → Mch | 0, t => [t] | n + 1, t => t :: (a t).flatMap (rep a n)
def tl : Mch := fun t => if t = [] ∨ t = [10] then [[]] else []
def fieldM : Mch := fun t => sq (alt (many digit) (many word)) (sq (rep (alt (sq (one (among [46])) (many word)) (sq (one (among [91])) (sq (many fun c => c != 93) (one (among [93]))))) t.length) tl) t
def numM : Mch := alt (many digit) (sq (one (among [123])) (sq (many word) (one (among [125]))))
def specM : Mch := sq (opt (sq (opt (one fun c => c != 10)) (one (among (cs "<>=^"))))) (sq (opt (one (among (cs "+ -")))) (sq (opt (one (among [35]))) (sq (opt (one (among [48]))) (sq (opt numM) (sq (opt (one (among (cs ",_")))) (sq (opt (sq (one (among [46])) numM)) (sq (opt (one (among typeChars))) tl)))))))
def hits (m : Mch) (t : T) : Bool := (m t).contains []

def Acc (m : Mch) (A : Lang) : Prop := ∀ t r, r ∈ m t ↔ ∃ x, t = x ++ r ∧ A x
theorem one_ok (p) : Acc (one p) (One p) := by
  intro t r; cases t with
  | nil => simp [one, One]
  | cons c t =>
    show r ∈ (if p c = true then [t] else []) ↔ _
    split
    · next h => constructor
                · intro e; simp at e; exact ⟨[c], by simp [e], c, rfl, h⟩
                · rintro ⟨x, e, d, rfl, _⟩; simp at e; simp [e.2]
    · next h => constructor
                · intro e; cases e
                · rintro ⟨x, e, d, rfl, h2⟩; simp at e; rw [← e.1] at h2; exact absurd h2 h
theorem many_ok (p) : Acc (many p) (Many p) := by
  intro t; induction t with
  | nil => intro r; simp [many, Many]
  | cons c t ih =>
    intro r; unfold many; split
    · next h =>
      rw [List.mem_cons, ih]; constructor
      · rintro (rfl | ⟨x, rfl, hx⟩)
        · exact ⟨[c], rfl, by simp, by simpa using h⟩
        · exact ⟨c :: x, rfl, by simp, by intro d hd; rcases List.mem_cons.1 hd with rfl | hd; exact h; exact hx.2 d hd⟩
      · rintro ⟨x, e, hx⟩
        cases x with
        | nil => exact absurd rfl hx.1
        | cons d x =>
          simp only [List.cons_append, List.cons.injEq] at e; obtain ⟨rfl, rfl⟩ := e
          cases x with
          | nil => exact .inl rfl
          | cons d x => exact .inr ⟨_, rfl, by simp, fun y hy => hx.2 y (by simp [hy])⟩
    · next h => constructor
                · intro e; cases e
                · rintro ⟨x, e, hx⟩
                  cases x with
                  | nil => exact absurd rfl hx.1
                  | cons d x => simp only [List.cons_append, List.cons.injEq] at e; exact absurd (hx.2 c (by simp [e.1])) h
theorem sq_ok {a b A B} (ha : Acc a A) (hb : Acc b B) : Acc (sq a b) (A ⬝ B) := by
  intro t r; unfold sq; rw [List.mem_flatMap]; constructor
  · rintro ⟨u, h1, h2⟩; obtain ⟨x, rfl, hx⟩ := (ha _ _).1 h1; obtain ⟨y, rfl, hy⟩ := (hb _ _).1 h2; exact ⟨x ++ y, by simp, x, y, rfl, hx, hy⟩
  · rintro ⟨_, rfl, x, y, rfl, hx, hy⟩; exact ⟨y ++ r, (ha _ _).2 ⟨x, by simp, hx⟩, (hb _ _).2 ⟨y, rfl, hy⟩⟩
theorem alt_ok {a b A B} (ha : Acc a A) (hb : Acc b B) : Acc (alt a b) (Alt A B) := by
  intro t r; unfold alt Alt; rw [List.mem_append, ha, hb]; constructor
  · rintro (⟨x, h, h2⟩ | ⟨x, h, h2⟩); exact ⟨x, h, .inl h2⟩; exact ⟨x, h, .inr h2⟩
  · rintro ⟨x, h, h2 | h2⟩; exact .inl ⟨x, h, h2⟩; exact .inr ⟨x, h, h2⟩
theorem opt_ok {a A} (ha : Acc a A) : Acc (opt a) (Opt A) := by
  intro t r; unfold opt Opt; rw [List.mem_cons, ha]; constructor
  · rintro (rfl | ⟨x, h, h2⟩); exact ⟨[], rfl, .inl rfl⟩; exact ⟨x, h, .inr h2⟩
  · rintro ⟨x, h, rfl | h2⟩; exact .inl h.symm; exact .inr ⟨x, h, h2⟩
theorem rep_ok {a A} (ha : Acc a A) (ne : ∀ x, A x → x ≠ []) : ∀ (n : Nat) (t r : T), t.length ≤ n → (r ∈ rep a n t ↔ ∃ x, t = x ++ r ∧ Rep A x)
  | 0, t, r, h => by
    have : t = [] := List.length_eq_zero_iff.1 (by omega)
    subst this; simp only [rep, List.mem_singleton]; constructor
    · rintro rfl; exact ⟨[], rfl, [], rfl, by simp⟩
    · rintro ⟨x, h, _⟩; exact (List.append_eq_nil_iff.1 h.symm).2
  | n + 1, t, r, h => by
    simp only [rep, List.mem_cons, List.mem_flatMap]; constructor
    · rintro (rfl | ⟨u, h1, h2⟩)
      · exact ⟨[], rfl, [], rfl, by simp⟩
      · obtain ⟨x, rfl, hx⟩ := (ha _ _).1 h1
        have := List.length_pos_iff.2 (ne x hx)
        obtain ⟨y, rfl, l, rfl, hl⟩ := (rep_ok ha ne n u r (by simp at h; omega)).1 h2
        exact ⟨x ++ l.flatten, by simp, x :: l, by simp, by intro y hy; rcases List.mem_cons.1 hy with rfl | hy; exact hx; exact hl y hy⟩
    · rintro ⟨_, rfl, l, rfl, hl⟩
      cases l with
      | nil => exact .inl rfl
      | cons x l =>
        have hx := hl x (by simp); have := List.length_pos_iff.2 (ne x hx)
        exact .inr ⟨l.flatten ++ r, (ha _ _).2 ⟨x, by simp, hx⟩, (rep_ok ha ne n _ r (by simp at h ⊢; omega)).2 ⟨l.flatten, rfl, l, rfl, fun y hy => hl y (by simp [hy])⟩⟩
theorem hits_ok {m : Mch} {A : Lang} (h : Acc m (A ⬝ Tail)) (t : T) : hits m t = true ↔ (A ⬝ Tail) t := by
  unfold hits; rw [List.contains_iff_mem, h]; simp
theorem tl_run (t : T) : ([] ∈ tl t) ↔ Tail t := by unfold tl Tail; split <;> simp_all
/-- A matcher before the end of the text -/
theorem end_ok {a A} (ha : Acc a A) (t : T) : ([] ∈ sq a tl t) ↔ (A ⬝ Tail) t := by
  unfold sq; rw [List.mem_flatMap]; constructor
  · rintro ⟨u, h1, h2⟩; obtain ⟨x, rfl, hx⟩ := (ha _ _).1 h1; exact ⟨x, u, rfl, hx, (tl_run u).1 h2⟩
  · rintro ⟨x, u, rfl, hx, hu⟩; exact ⟨u, (ha _ _).2 ⟨x, rfl, hx⟩, (tl_run u).2 hu⟩
theorem step_ok {a A b} {B : Lang} (ha : Acc a A) (hb : ∀ t, [] ∈ b t ↔ B t) (t : T) : ([] ∈ sq a b t) ↔ (A ⬝ B) t := by
  unfold sq; rw [List.mem_flatMap]; constructor
  · rintro ⟨u, h1, h2⟩; obtain ⟨x, rfl, hx⟩ := (ha _ _).1 h1; exact ⟨x, u, rfl, hx, (hb u).1 h2⟩
  · rintro ⟨x, u, rfl, hx, hu⟩; exact ⟨u, (ha _ _).2 ⟨x, rfl, hx⟩, (hb u).2 hu⟩
theorem num_ok : Acc numM Num := alt_ok (many_ok _) (sq_ok (one_ok _) (sq_ok (many_ok _) (one_ok _)))
theorem spec_iff (t : T) : hits specM t = true ↔ FormatSpec t := by
  unfold hits; rw [List.contains_iff_mem]
  exact step_ok (opt_ok (sq_ok (opt_ok (one_ok _)) (one_ok _))) (step_ok (opt_ok (one_ok _)) (step_ok (opt_ok (one_ok _)) (step_ok (opt_ok (one_ok _)) (step_ok (opt_ok num_ok) (step_ok (opt_ok (one_ok _)) (step_ok (opt_ok (sq_ok (one_ok _) num_ok)) (step_ok (opt_ok (one_ok _)) tl_run))))))) t
theorem field_iff (t : T) : hits fieldM t = true ↔ FieldName t := by
  unfold hits fieldM; rw [List.contains_iff_mem]
  have hs : Acc (alt (sq (one (among [46])) (many word)) (sq (one (among [91])) (sq (many fun c => c != 93) (one (among [93]))))) (Alt (One (among [46]) ⬝ Many word) (One (among [91]) ⬝ Many (fun c => c != 93) ⬝ One (among [93]))) :=
    alt_ok (sq_ok (one_ok _) (many_ok _)) (sq_ok (one_ok _) (sq_ok (many_ok _) (one_ok _)))
  have ne : ∀ x, Alt (One (among [46]) ⬝ Many word) (One (among [91]) ⬝ Many (fun c => c != 93) ⬝ One (among [93])) x → x ≠ [] := by
    rintro x (⟨a, b, rfl, ⟨c, rfl, _⟩, _⟩ | ⟨a, b, rfl, ⟨c, rfl, _⟩, _⟩) <;> simp
  have ha := alt_ok (many_ok digit) (many_ok word)
  constructor
  · intro h; obtain ⟨u, h1, h2⟩ := List.mem_flatMap.1 h
    obtain ⟨x, rfl, hx⟩ := (ha _ _).1 h1
    obtain ⟨v, h3, h4⟩ := List.mem_flatMap.1 h2
    obtain ⟨y, rfl, hy⟩ := (rep_ok hs ne _ u v (by simp)).1 h3
    exact ⟨x, _, rfl, hx, y, v, rfl, hy, (tl_run v).1 h4⟩
  · rintro ⟨x, _, rfl, hx, y, v, rfl, hy, hv⟩
    exact List.mem_flatMap.2 ⟨y ++ v, (ha _ _).2 ⟨x, rfl, hx⟩, List.mem_flatMap.2 ⟨v, (rep_ok hs ne _ (y ++ v) v (by simp)).2 ⟨y, rfl, hy⟩, (tl_run v).2 hv⟩⟩

/-! ### The body -/

/-- One item of the parser of `str.format`: a text and, for a replacement field, its name, format and conversion -/
structure Part where
  lit : T
  name : Option T
  spec : Option T
  conv : Option T
def oV : Option T → V | some t => .str t | none => .none
def Part.v (p : Part) : V := .tup [.str p.lit, oV p.name, oV p.spec, oV p.conv]
/-- What the parser gives for a text: its items, and behind them the text of a ValueError, if it ends with one -/
abbrev Parsed := T → List Part × Option T
def errV : Option T → List V | some m => [bad "ValueError" m] | none => []
def bvT (ps : Parsed) (n : String) (a : List V) : Option (Mv V) := match n, a with
  | "_.parse(_)", [.name "_str_formatter", .str t] => some (openIt ((ps t).1.map Part.v ++ errV (ps t).2))
  | "iter(_)", [.it i] => some (pure (.it i))
  | "_ % _", [.str f, .exc c a] => some (pctM f [.exc c a])
  | "_.match(_)", [.name "field_spec", .str t] => some (pure (.bool (hits fieldM t)))
  | "_.match(_)", [.name "fmt_spec", .str t] => some (pure (.bool (hits specM t)))
  | _, _ => none
def isSub (a : T) : T → Bool | [] => a.isEmpty | c :: t => a.isPrefixOf (c :: t) || isSub a t
def bvE (n : String) (a : List V) : Option Bool := match n, a with
  | "_ in _", [.str a, .str b] => some (isSub a b)
  | n, a => cmps n a
def nextE (v : V) : Mv (Option V) := fun s => match nextV v s with
  | (.ok (some (.exc c a)), s) => (.error (.exc c a), s)
  | r => r
def wBv (ps : Parsed) (l : Tbl) : World St V := { vW (also l (also (bvT ps) base)) bvE with next := nextE }
abbrev BvFn := Parsed → Nat → V → Mv Unit
def bvReal : BvFn := fun ps n => Lg.braceValidate (wBv ps fun _ _ => none) n
/-- What is wrong with an item, the first of name, conversion and format -/
inductive Wrong (p : Part) : T → Prop
  | name {t} : p.name = some t → t ≠ [] → ¬FieldName t → Wrong p (cs "invalid field name/expression: " ++ UnicodeObj.unicodeRepr t)
  | conv {c} : (∀ t, p.name = some t → t = [] ∨ FieldName t) → p.conv = some c → c ∉ [[], cs "r", cs "s", cs "a"] → Wrong p (cs "invalid conversion: " ++ UnicodeObj.unicodeRepr c)
  | spec {f} : (∀ t, p.name = some t → t = [] ∨ FieldName t) → (∀ c, p.conv = some c → c ∈ [[], cs "r", cs "s", cs "a"]) → p.spec = some f → f ≠ [] → ¬FormatSpec f → Wrong p (cs "bad specifier: " ++ UnicodeObj.unicodeRepr f)
def Fine (p : Part) : Prop := (∀ t, p.name = some t → t = [] ∨ FieldName t) ∧ (∀ c, p.conv = some c → c ∈ [[], cs "r", cs "s", cs "a"]) ∧ ∀ f, p.spec = some f → f = [] ∨ FormatSpec f
def Named (p : Part) : Prop := ∃ t, p.name = some t ∧ t ≠ []
/-- `validate()`: the first item that is `Wrong` gives a ValueError with 'invalid format: ' and what is wrong; if there is none, but the parser ends with a ValueError, one with its text; if no field has a name, 'invalid format: no fields'; else nothing happens. -/
def ValidLaw (f : BvFn) : Prop := ∀ (ps : Parsed) (n k : Nat) (s : St) (t : T), s.heap k "_fmt" = some (.str t) → s.heap k "field_spec" = some (.name "field_spec") → s.heap k "fmt_spec" = some (.name "fmt_spec") →
  (∀ p ∈ (ps t).1, ∀ c, p.conv = some c → c.length ≤ 1) → (ps t).1.length + 1 < n →
  let r := f ps n (.obj k) s
  r.2.heap = s.heap ∧ (∀ a p b m, (ps t).1 = a ++ p :: b → (∀ q ∈ a, Fine q) → Wrong p m → r.1 = .error (bad "ValueError" (cs "invalid format: " ++ m))) ∧
  ((∀ q ∈ (ps t).1, Fine q) → (∀ m, (ps t).2 = some m → r.1 = .error (bad "ValueError" (cs "invalid format: " ++ m))) ∧
    ((ps t).2 = none → ((∃ q ∈ (ps t).1, Named q) → r.1 = .ok ()) ∧ (¬(∃ q ∈ (ps t).1, Named q) → r.1 = .error (bad "ValueError" (cs "invalid format: no fields")))))
def ValidReal : Prop := ValidLaw bvReal ∧ (∀ t, hits fieldM t = true ↔ FieldName t) ∧ ∀ t, hits specM t = true ↔ FormatSpec t

theorem fine_or (p : Part) : Fine p ∨ ∃ m, Wrong p m := by
  by_cases h1 : ∀ t, p.name = some t → t = [] ∨ FieldName t
  · by_cases h2 : ∀ c, p.conv = some c → c ∈ [[], cs "r", cs "s", cs "a"]
    · by_cases h3 : ∀ f, p.spec = some f → f = [] ∨ FormatSpec f
      · exact .inl ⟨h1, h2, h3⟩
      · simp only [Classical.not_forall, not_or] at h3; obtain ⟨f, a, b, c⟩ := h3; exact .inr ⟨_, .spec h1 h2 a b c⟩
    · simp only [Classical.not_forall] at h2; obtain ⟨c, a, b⟩ := h2; exact .inr ⟨_, .conv h1 a b⟩
  · simp only [Classical.not_forall, not_or] at h1; obtain ⟨t, a, b, c⟩ := h1; exact .inr ⟨_, .name a b c⟩
theorem bk {α β : Type} {m : Mv α} {f : α → Mv β} {s s' : St} {a : α} (h : m s = (.ok a, s')) : (m >>= f) s = f a s' := by rw [bind_run, h]
theorem be {α β : Type} {m : Mv α} {f : α → Mv β} {s s' : St} {e : V} (h : m s = (.error e, s')) : (m >>= f) s = (.error e, s') := by rw [bind_run, h]
section
variable (ps : Parsed)
local notation "W" => wBv ps fun _ _ => none
theorem says {α : Type} (x : String) (hx : 37 ∉ cs x) (t : String) (ht : cs t = cs x ++ cs "%r") (y : T) (s : St) : (Lg.failF W "ValueError" t (.str y) : Mv α) s = (.error (bad "ValueError" (cs x ++ UnicodeObj.unicodeRepr y)), s) := by
  have : pct (cs x ++ cs "%r") [.str y] = some (cs x ++ UnicodeObj.unicodeRepr y) := by rw [pct_lit _ _ _ hx]; simp [pct, cs, reprV]
  unfold Lg.failF
  refine (bk (a := V.str (cs x ++ UnicodeObj.unicodeRepr y)) (s' := s) ?_).trans rfl
  show (match pct (cs t) [.str y] with | some t => pure (.str t) | none => unmodelled : Mv V) s = _
  rw [ht, this]; rfl
theorem wraps {α : Type} (m : T) (s : St) : (Lg.failF W "ValueError" "invalid format: %s" (bad "ValueError" m) : Mv α) s = (.error (bad "ValueError" (cs "invalid format: " ++ m)), s) := by
  unfold Lg.failF
  refine (bk (a := V.str (cs "invalid format: " ++ m)) (s' := s) ?_).trans rfl
  have : pct (cs "invalid format: " ++ cs "%s") [bad "ValueError" m] = some (cs "invalid format: " ++ m) := by rw [pct_lit _ _ _ (by decide)]; simp [pct, cs, strV, bad]
  show (match pct (cs "invalid format: %s") [bad "ValueError" m] with | some t => pure (.str t) | none => unmodelled : Mv V) s = _
  rw [show cs "invalid format: %s" = cs "invalid format: " ++ cs "%s" by decide, this]; rfl
theorem conv_in (c : T) (h : c.length ≤ 1) : isSub c (cs "rsa") = true ↔ c ∈ [[], cs "r", cs "s", cs "a"] := by
  match c, h with
  | [], _ => exact ⟨fun _ => by simp, fun _ => by decide⟩
  | [x], _ =>
    simp only [isSub, cs, show ("rsa".toList.map Char.toNat) = [114, 115, 97] by decide, show ("r".toList.map Char.toNat) = [114] by decide, show ("s".toList.map Char.toNat) = [115] by decide, show ("a".toList.map Char.toNat) = [97] by decide]
    simp [List.isPrefixOf]
def convBad : Option T → Bool | some c => !c.isEmpty && !isSub c (cs "rsa") | none => false
def specBad : Option T → Bool | some c => !c.isEmpty && !hits specM c | none => false
def nameB : Option T → Bool | some (_ :: _) => true | _ => false
def nameM (name : Option T) (r r' : Rv Bool) (s : St) : Rv Bool := match name with
  | some (x :: t) => if hits fieldM (x :: t) = true then r else (.error (bad "ValueError" (cs "invalid field name/expression: " ++ UnicodeObj.unicodeRepr (x :: t))), s)
  | _ => r'
theorem ite_at {α : Type} {c : Prop} [Decidable c] {m1 m2 : Mv α} {s : St} {r1 r2 : Rv α} (h1 : m1 s = r1) (h2 : m2 s = r2) : (if c then m1 else m2) s = if c then r1 else r2 := by split <;> assumption
theorem last_run (k : Nat) (s : St) (conv spec : Option T) (a2 : (W).attr "fmt_spec" (.obj k) s = (.ok (.name "fmt_spec"), s)) (b : Bool) : (do
      if (← Lg.andM ((W).truth (oV conv)) (do return !(← (W).test "_ in _" [oV conv, (W).s "rsa"]))) = true then Lg.failF W "ValueError" "invalid conversion: %r" (oV conv) else
      if (← Lg.andM ((W).truth (oV spec)) (do return !(← asks W "_.match(_)" [← (W).attr "fmt_spec" (.obj k), oV spec]))) = true then Lg.failF W "ValueError" "bad specifier: %r" (oV spec) else return b : Mv Bool) s =
      if (convBad conv) = true then (.error (bad "ValueError" (cs "invalid conversion: " ++ UnicodeObj.unicodeRepr (conv.getD []))), s) else
      if (specBad spec) = true then (.error (bad "ValueError" (cs "bad specifier: " ++ UnicodeObj.unicodeRepr (spec.getD []))), s) else (.ok b, s) := by
  have cv : Lg.andM ((W).truth (oV conv)) (do return !(← (W).test "_ in _" [oV conv, (W).s "rsa"])) s = (.ok (convBad conv), s) := by
    cases conv with
    | none => rfl
    | some c => cases c <;> rfl
  have sp : Lg.andM ((W).truth (oV spec)) (do return !(← asks W "_.match(_)" [← (W).attr "fmt_spec" (.obj k), oV spec])) s = (.ok (specBad spec), s) := by
    cases spec with
    | none => rfl
    | some c =>
      cases c with
      | nil => rfl
      | cons x c => exact (bk (a := true) (s' := s) rfl).trans ((bk a2).trans rfl)
  have second : ∀ s0 : Unit, (do if (← Lg.andM ((W).truth (oV spec)) (do return !(← asks W "_.match(_)" [← (W).attr "fmt_spec" (.obj k), oV spec]))) = true then Lg.failF W "ValueError" "bad specifier: %r" (oV spec) else return b : Mv Bool) s =
      if (specBad spec) = true then (.error (bad "ValueError" (cs "bad specifier: " ++ UnicodeObj.unicodeRepr (spec.getD []))), s) else (.ok b, s) := by
    intro _
    refine (bk sp).trans ?_
    rcases spec with _ | f
    · rfl
    · exact ite_at (says ps "bad specifier: " (by decide) _ (by decide) _ s) rfl
  refine (bk cv).trans ?_
  rcases conv with _ | c
  · exact second ()
  · exact ite_at (says ps "invalid conversion: " (by decide) _ (by decide) _ s) (second ())
/-- One item -/
theorem part_run (k : Nat) (b : Bool) (p : Part) (s : St) (h1 : s.heap k "field_spec" = some (.name "field_spec")) (h2 : s.heap k "fmt_spec" = some (.name "fmt_spec")) (hc : ∀ c, p.conv = some c → c.length ≤ 1) :
    (Fine p → ∃ b', Lg.bracePart W (.obj k) b p.v s = (.ok b', s) ∧ (b' = true ↔ b = true ∨ Named p)) ∧ ∀ m, Wrong p m → Lg.bracePart W (.obj k) b p.v s = (.error (bad "ValueError" m), s) := by
  obtain ⟨lit, name, spec, conv⟩ := p
  replace hc : ∀ c, conv = some c → c.length ≤ 1 := hc
  -- the three tests
  have a1 : (W).attr "field_spec" (.obj k) s = (.ok (.name "field_spec"), s) := by show attrV "field_spec" (.obj k) s = _; rw [attrV_obj, h1]
  have a2 : (W).attr "fmt_spec" (.obj k) s = (.ok (.name "fmt_spec"), s) := by show attrV "fmt_spec" (.obj k) s = _; rw [attrV_obj, h2]
  have nm : ∀ (rest : Bool → Mv Bool), (do
      let b ← if (← (W).truth (oV name)) = true then do
          if (← asks W "_.match(_)" [← (W).attr "field_spec" (.obj k), oV name]) = false then Lg.failF W "ValueError" "invalid field name/expression: %r" (oV name) else pure true
        else pure b
      rest b : Mv Bool) s = nameM name (rest true s) (rest b s) s := by
    intro rest
    cases name with
    | none => rfl
    | some t =>
      cases t with
      | nil => rfl
      | cons x t =>
        refine (bk (a := true) (s' := s) rfl).trans ?_
        dsimp only; rw [if_pos rfl]
        cases h : hits fieldM (x :: t) with
        | true =>
          refine (bk a1).trans ((bk (a := true) (s' := s) (by show (Except.ok (hits fieldM (x :: t)), s) = _; rw [h])).trans ?_)
          rw [if_neg (by simp)]; unfold nameM; dsimp only; rw [if_pos h]; rfl
        | false =>
          refine (bk a1).trans ((bk (a := false) (s' := s) (by show (Except.ok (hits fieldM (x :: t)), s) = _; rw [h])).trans ?_)
          rw [if_pos rfl]; unfold nameM; dsimp only; rw [if_neg (by rw [h]; simp)]
          exact be (says ps "invalid field name/expression: " (by decide) "invalid field name/expression: %r" (by decide) _ s)
  have all : Lg.bracePart W (.obj k) b (Part.v ⟨lit, name, spec, conv⟩) s = _ := (bk (a := [V.str lit, oV name, oV spec, oV conv]) (s' := s) rfl).trans (nm fun b => do
      if (← Lg.andM ((W).truth (oV conv)) (do return !(← (W).test "_ in _" [oV conv, (W).s "rsa"]))) = true then Lg.failF W "ValueError" "invalid conversion: %r" (oV conv) else
      if (← Lg.andM ((W).truth (oV spec)) (do return !(← asks W "_.match(_)" [← (W).attr "fmt_spec" (.obj k), oV spec]))) = true then Lg.failF W "ValueError" "bad specifier: %r" (oV spec) else return b)
  rw [all]; simp only [last_run ps k s conv spec a2]
  have cOk : (∀ c, conv = some c → c ∈ [[], cs "r", cs "s", cs "a"]) → (convBad conv) = false := by
    intro h; cases conv with
    | none => rfl
    | some c => have := (conv_in c (hc c rfl)).2 (h c rfl); simp [convBad, this]
  have sOk : (∀ f, spec = some f → f = [] ∨ FormatSpec f) → (specBad spec) = false := by
    intro h; cases spec with
    | none => rfl
    | some c => rcases h c rfl with rfl | h; rfl; simp [specBad, (spec_iff c).2 h]
  have nOk : (∀ t, name = some t → t = [] ∨ FieldName t) → ∀ (F : Bool → Rv Bool), nameM name (F true) (F b) s = F (b || (nameB name)) := by
    intro h F
    rcases name with _ | _ | ⟨x, t⟩
    · simp [nameM, nameB]
    · simp [nameM, nameB]
    · have := (field_iff (x :: t)).2 ((h _ rfl).resolve_left (by simp)); simp [nameM, nameB, this]
  constructor
  · rintro ⟨f1, f2, f3⟩
    refine ⟨b || (nameB name), ?_, ?_⟩
    · refine (nOk f1 (fun b => if convBad conv = true then (.error (bad "ValueError" (cs "invalid conversion: " ++ UnicodeObj.unicodeRepr (Option.getD conv []))), s) else if specBad spec = true then (.error (bad "ValueError" (cs "bad specifier: " ++ UnicodeObj.unicodeRepr (Option.getD spec []))), s) else (.ok b, s))).trans ?_
      rw [if_neg (by rw [cOk f2]; simp), if_neg (by rw [sOk f3]; simp)]
    · rw [Bool.or_eq_true]; refine or_congr Iff.rfl ?_
      unfold Named; rcases name with _ | _ | ⟨x, t⟩ <;> simp [nameB]
  · intro m hm
    cases hm with
    | @name t e ne no =>
      dsimp only at e; subst e
      cases t with
      | nil => exact absurd rfl ne
      | cons x t => unfold nameM; dsimp only; rw [if_neg (fun h => no ((field_iff _).1 h))]
    | @conv c f1 e no =>
      dsimp only at e f1; subst e
      refine (nOk f1 (fun b => if convBad (some c) = true then (.error (bad "ValueError" (cs "invalid conversion: " ++ UnicodeObj.unicodeRepr (Option.getD (some c) []))), s) else if specBad spec = true then (.error (bad "ValueError" (cs "bad specifier: " ++ UnicodeObj.unicodeRepr (Option.getD spec []))), s) else (.ok b, s))).trans ?_
      rw [if_pos]; rfl
      have h1 : isSub c (cs "rsa") = false := Bool.eq_false_iff.2 fun h => no ((conv_in c (hc c rfl)).1 h)
      have h2 : c ≠ [] := by rintro rfl; exact no (by simp)
      cases c with
      | nil => exact absurd rfl h2
      | cons x c => simp [convBad, h1]
    | @spec f f1 f2 e ne no =>
      dsimp only at e f1 f2; subst e
      refine (nOk f1 (fun b => if convBad conv = true then (.error (bad "ValueError" (cs "invalid conversion: " ++ UnicodeObj.unicodeRepr (Option.getD conv []))), s) else if specBad (some f) = true then (.error (bad "ValueError" (cs "bad specifier: " ++ UnicodeObj.unicodeRepr (Option.getD (some f) []))), s) else (.ok b, s))).trans ?_
      rw [if_neg (by rw [cOk f2]; simp), if_pos]; rfl
      have h1 : hits specM f = false := Bool.eq_false_iff.2 fun h => no ((spec_iff f).1 h)
      cases f with
      | nil => exact absurd rfl ne
      | cons x c => simp [specBad, h1]
theorem lp_nil {body : Bool → V → Mv Bool} {i n : Nat} {b : Bool} {s : St} (h : s.its i = []) : forX W body (.it i) (n + 1) b s = (.ok b, s) := by
  have e1 : (W).next (.it i) s = (.ok none, s) := by show nextE (.it i) s = _; unfold nextE nextV; dsimp only; rw [h]
  show whileX W _ (n + 1) b s = _
  rw [whileX, bind_run, bind_run, e1]; rfl
theorem lp_err {body : Bool → V → Mv Bool} {i n : Nat} {b : Bool} {s : St} {m : T} (h : s.its i = [bad "ValueError" m]) : ∃ s', forX W body (.it i) (n + 1) b s = (.error (bad "ValueError" m), s') ∧ s'.heap = s.heap := by
  have e1 : (W).next (.it i) s = (.error (bad "ValueError" m), pop s i []) := by show nextE (.it i) s = _; unfold nextE nextV; dsimp only; rw [h]; rfl
  refine ⟨pop s i [], ?_, rfl⟩
  show whileX W _ (n + 1) b s = _
  rw [whileX, bind_run, bind_run, e1]
theorem lp_cons {body : Bool → V → Mv Bool} {i n : Nat} {b : Bool} {s : St} {p : Part} {l : List V} (h : s.its i = p.v :: l) :
    forX W body (.it i) (n + 1) b s = match body b p.v (pop s i l) with | (.ok b, s) => forX W body (.it i) n b s | (.error e, s) => (.error e, s) := by
  have e1 : (W).next (.it i) s = (.ok (some p.v), pop s i l) := by show nextE (.it i) s = _; unfold nextE nextV; dsimp only; rw [h]; rfl
  show whileX W _ (n + 1) b s = _
  rw [whileX, bind_run, bind_run, e1]
  dsimp only
  rw [bind_run]
  rcases body b p.v (pop s i l) with ⟨e | c, s2⟩ <;> rfl
theorem loop_run (k i : Nat) (e : Option T) : ∀ (l : List Part) (n : Nat) (b : Bool) (s : St), s.heap k "field_spec" = some (.name "field_spec") → s.heap k "fmt_spec" = some (.name "fmt_spec") → (∀ p ∈ l, ∀ c, p.conv = some c → c.length ≤ 1) → s.its i = l.map Part.v ++ errV e → l.length < n →
    ∃ r s', forX W (Lg.bracePart W (.obj k)) (.it i) n b s = (r, s') ∧ s'.heap = s.heap ∧ (∀ x, r = .error x → ∃ m, x = bad "ValueError" m) ∧ (∀ a p c m, l = a ++ p :: c → (∀ q ∈ a, Fine q) → Wrong p m → r = .error (bad "ValueError" m)) ∧
      ((∀ q ∈ l, Fine q) → (∀ m, e = some m → r = .error (bad "ValueError" m)) ∧ (e = none → ∃ b', r = .ok b' ∧ (b' = true ↔ b = true ∨ ∃ q ∈ l, Named q)))
  | [], n + 1, b, s, _, _, _, hi, _ => by
    cases e with
    | none => exact ⟨_, s, lp_nil ps hi, rfl, by simp, by simp, fun _ => ⟨by simp, fun _ => ⟨b, rfl, by simp⟩⟩⟩
    | some m =>
      obtain ⟨s', h, h2⟩ := lp_err ps (body := Lg.bracePart W (.obj k)) (n := n) (b := b) hi
      exact ⟨_, s', h, h2, fun x h => by cases h; exact ⟨m, rfl⟩, by simp, fun _ => ⟨fun m' h => by cases h; rfl, by simp⟩⟩
  | p :: l, n + 1, b, s, h1, h2, hc, hi, hn => by
    obtain ⟨g1, g2⟩ := part_run ps k b p (pop s i (l.map Part.v ++ errV e)) h1 h2 (hc p (by simp))
    have hi : s.its i = p.v :: (l.map Part.v ++ errV e) := hi
    rw [lp_cons ps hi]
    rcases fine_or p with hf | ⟨m, hm⟩
    · obtain ⟨b1, e1, hb⟩ := g1 hf
      rw [e1]; dsimp only
      obtain ⟨r, s', e2, h3, h0, h4, h5⟩ := loop_run k i e l n b1 (pop s i (l.map Part.v ++ errV e)) h1 h2 (fun q hq => hc q (by simp [hq])) (by simp [pop]) (by simpa using hn)
      refine ⟨r, s', e2, h3, h0, fun a q c m he ha hw => ?_, fun ha => ?_⟩
      · cases a with
        | nil => cases he; rw [g2 m hw] at e1; cases e1
        | cons x a => cases he; exact h4 a q c m rfl (fun y hy => ha y (by simp [hy])) hw
      · obtain ⟨h6, h7⟩ := h5 fun y hy => ha y (by simp [hy])
        refine ⟨h6, fun he => ?_⟩
        obtain ⟨b', h8, h9⟩ := h7 he
        refine ⟨b', h8, h9.trans ?_⟩
        rw [hb]; simp [or_assoc]
    · rw [g2 m hm]; dsimp only
      refine ⟨_, _, rfl, rfl, fun x h => by cases h; exact ⟨m, rfl⟩, fun a q c m' he ha hw => ?_, fun ha => ?_⟩
      · cases a with
        | nil => cases he; have := (g2 m hm).symm.trans (g2 m' hw); injection this
        | cons x a => cases he; obtain ⟨b1, e1, _⟩ := g1 (ha _ (by simp)); rw [g2 m hm] at e1; cases e1
      · obtain ⟨b1, e1, _⟩ := g1 (ha p (by simp)); rw [g2 m hm] at e1; cases e1
  | l, 0, _, _, _, _, _, _, hn => absurd hn (by omega)
end
theorem validReal_proven : ValidReal := by
  refine ⟨fun ps n k s t h0 h1 h2 hc hn => ?_, field_iff, spec_iff⟩
  obtain ⟨r, s', e, h3, h6, h4, h5⟩ := loop_run ps k s.top (ps t).2 (ps t).1 n false (begun s ((ps t).1.map Part.v ++ errV (ps t).2)) h1 h2 hc (by simp [begun]) (by omega)
  have ln : (ps t).1.length < n := by omega
  have inner : (do over (wBv ps fun _ _ => none) n (← (wBv ps fun _ _ => none).call "_.parse(_)" [(wBv ps fun _ _ => none).glob "_str_formatter", ← (wBv ps fun _ _ => none).attr "_fmt" (.obj k)]) false (Lg.bracePart (wBv ps fun _ _ => none) (.obj k)) : Mv Bool) s = (r, s') := by
    refine (bk (a := V.str t) (s' := s) (by show attrV "_fmt" (.obj k) s = _; rw [attrV_obj, h0])).trans ?_
    refine (bk (m := openIt ((ps t).1.map Part.v ++ errV (ps t).2)) (a := V.it s.top) (s' := begun s ((ps t).1.map Part.v ++ errV (ps t).2)) rfl).trans ?_
    unfold over
    exact (bk (m := pure (V.it s.top)) (a := V.it s.top) (s' := begun s ((ps t).1.map Part.v ++ errV (ps t).2)) rfl).trans e
  have hE : ∀ m, r = .error (bad "ValueError" m) → bvReal ps n (.obj k) s = (.error (bad "ValueError" (cs "invalid format: " ++ m)), s') := by
    rintro m rfl
    unfold bvReal Lg.braceValidate
    refine be ?_
    unfold tryX; rw [inner]
    exact wraps ps m s'
  have hO : ∀ b, r = .ok b → bvReal ps n (.obj k) s = if b = false then (.error (bad "ValueError" (cs "invalid format: no fields")), s') else (.ok (), s') := by
    rintro b rfl
    unfold bvReal Lg.braceValidate
    refine (bk (a := b) (s' := s') (by unfold tryX; rw [inner])).trans ?_
    cases b <;> rfl
  show (bvReal ps n (.obj k) s).2.heap = s.heap ∧ _
  refine ⟨?_, fun a p b m h1 h2 h7 => by show (bvReal ps n (.obj k) s).1 = _; rw [hE m (h4 a p b m h1 h2 h7)], fun hf => ⟨fun m hm => by show (bvReal ps n (.obj k) s).1 = _; rw [hE m ((h5 hf).1 m hm)], fun hn => ?_⟩⟩
  · cases r with
    | error x => obtain ⟨m, rfl⟩ := h6 x rfl; rw [hE m rfl]; exact h3
    | ok b => rw [hO b rfl]; cases b <;> exact h3
  · obtain ⟨b, hb, hb2⟩ := (h5 hf).2 hn
    show (_ → (bvReal ps n (.obj k) s).1 = _) ∧ (_ → (bvReal ps n (.obj k) s).1 = _)
    rw [hO b hb]
    constructor
    · intro h; rw [hb2.2 (.inr h)]; rfl
    · intro h
      have : b = false := Bool.eq_false_iff.2 fun h1 => h ((hb2.1 h1).resolve_left (by simp))
      rw [this]; rfl

/-! ### Wrong versions -/

local macro "no" h:term : term => `(absurd $h (by decide +kernel))
def res (r : Rv Unit) : Option (List Nat) := match r.1 with | .ok _ => none | .error e => some (enc e)
def psOf (l : List Part) (e : Option T) : Parsed := fun _ => (l, e)
def pt (name : String) (spec conv : Option T := none) : Part := ⟨[], some (cs name), some (spec.getD []), conv⟩
def sB : St := stOf [(0, "_fmt", .str []), (0, "field_spec", .name "field_spec"), (0, "fmt_spec", .name "fmt_spec")]
theorem first_wrong (l : List Part) : (∀ q ∈ l, Fine q) ∨ ∃ a p b m, l = a ++ p :: b ∧ (∀ q ∈ a, Fine q) ∧ Wrong p m := by
    induction l with
    | nil => exact .inl (by simp)
    | cons p l ih =>
      rcases fine_or p with hp | ⟨m, hm⟩
      · rcases ih with ih | ⟨a, q, b, m, rfl, h1, h2⟩
        · exact .inl (by simpa using ⟨hp, ih⟩)
        · exact .inr ⟨p :: a, q, b, m, rfl, by simpa using ⟨hp, h1⟩, h2⟩
      · exact .inr ⟨[], p, l, m, rfl, by simp, hm⟩
/-- A law leaves one outcome. -/
theorem valid_at {f : BvFn} (h : ValidLaw f) (l : List Part) (e : Option T) (hc : ∀ p ∈ l, ∀ c, p.conv = some c → c.length ≤ 1) (hl : l.length + 1 < 9) : res (f (psOf l e) 9 (.obj 0) sB) = res (bvReal (psOf l e) 9 (.obj 0) sB) := by
  obtain ⟨-, a1, a2⟩ := h (psOf l e) 9 0 sB [] rfl rfl rfl hc hl
  obtain ⟨-, b1, b2⟩ := validReal_proven.1 (psOf l e) 9 0 sB [] rfl rfl rfl hc hl
  have key := first_wrong l
  unfold res
  rcases key with hf | ⟨a, p, b, m, h1, h2, h3⟩
  · cases e with
    | some m => rw [(a2 hf).1 m rfl, (b2 hf).1 m rfl]
    | none =>
      by_cases hn : ∃ q ∈ l, Named q
      · rw [((a2 hf).2 rfl).1 hn, ((b2 hf).2 rfl).1 hn]
      · rw [((a2 hf).2 rfl).2 hn, ((b2 hf).2 rfl).2 hn]
  · rw [a1 a p b m h1 h2 h3, b1 a p b m h1 h2 h3]
def bvBad (l : Tbl) : BvFn := fun ps n => Lg.braceValidate (wBv ps l) n
/-- A name with a dot is not allowed; a format may be anything; a format is a name; the error of the parser goes out as it is; a text without a field with a name is right -/
theorem valid_wrong :
    ¬ValidLaw (bvBad fun n a => match n, a with | "_.match(_)", [.name "field_spec", .str t] => some (pure (.bool (hits (sq (many word) tl) t))) | _, _ => none) ∧
    ¬ValidLaw (bvBad fun n a => match n, a with | "_.match(_)", [.name "fmt_spec", _] => some (pure (.bool true)) | _, _ => none) ∧
    ¬ValidLaw (bvBad fun n a => match n, a with | "_.match(_)", [.name "fmt_spec", .str t] => some (pure (.bool (hits fieldM t))) | _, _ => none) ∧
    ¬ValidLaw (bvBad fun n a => match n, a with | "_ % _", [.str f, .exc _ [.str t]] => if f = cs "invalid format: %s" then some (pure (.str t)) else none | _, _ => none) ∧
    ¬ValidLaw (fun ps n v s => match bvReal ps n v s with | (.error (.exc c [.str t]), s) => if t = cs "invalid format: no fields" then (.ok (), s) else (.error (.exc c [.str t]), s) | r => r) :=
  ⟨fun h => no (valid_at h [pt "a.b"] none (by decide) (by decide)), fun h => no (valid_at h [pt "a" (some (cs "zz"))] none (by decide) (by decide)), fun h => no (valid_at h [pt "a" (some (cs ">8"))] none (by decide) (by decide)),
   fun h => no (valid_at h [] (some (cs "x")) (by decide) (by decide)), fun h => no (valid_at h [] none (by decide) (by decide))⟩
end PyLean.TextLibs.Rt.Bv
