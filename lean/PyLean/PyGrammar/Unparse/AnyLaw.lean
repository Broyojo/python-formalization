import PyLean.PyGrammar.Unparse.AnyObj
import PyLean.PyGrammar.Unparse.AstPy

/-!
What the bodies of AnyObj.lean give for the constants and texts of a tree, and `_pad_whitespace` of Lib/ast.py.
-/

namespace PyLean.PyGrammar.Unparse.Any

open PyLean PyLean.JsonMod PyLean.JsonMod.Any
open PyLean.JsonMod.DecObj (JM Exn Out Then raise lift bind_run pure_run raise_run ite_run)

/-! ### `str.replace` -/

/-- `t.replace(a, b)` for an `a` that is not empty; the first argument counts the characters of a match still to pass. -/
def replFrom (a b : PStr) : Nat → PStr → PStr
  | _, [] => []
  | k + 1, _ :: t => replFrom a b k t
  | 0, c :: t => if a.isPrefixOf (c :: t) then b ++ replFrom a b (a.length - 1) t else c :: replFrom a b 0 t

def strReplace (a b t : PStr) : PStr := replFrom a b 0 t

/-- A part without the first character of `a` stays. -/
theorem replace_clean (x : Nat) (a b : PStr) : ∀ (p q : PStr), x ∉ p →
    strReplace (x :: a) b (p ++ q) = p ++ strReplace (x :: a) b q
  | [], _, _ => rfl
  | c :: p, q, h => by
    have hc : (x == c) = false := by simpa using fun e => h (by simp [e])
    have ih := replace_clean x a b p q fun m => h (List.mem_cons_of_mem _ m)
    simp only [strReplace] at ih
    simp [strReplace, replFrom, List.isPrefixOf, hc, ih]

theorem replace_one (x : Nat) (b : PStr) : ∀ t : PStr, strReplace [x] b t = t.flatMap fun c => if c = x then b else [c]
  | [] => rfl
  | c :: t => by
    have ih := replace_one x b t
    simp only [strReplace] at ih
    by_cases h : c = x
    · simp [strReplace, replFrom, List.isPrefixOf, h, ih]
    · have h' : ¬x = c := fun e => h e.symm
      simp [strReplace, replFrom, List.isPrefixOf, h, h', ih]

/-! ### Constants -/

/-- `repr(value)` of a constant. -/
def rawRepr : PyConst → Except PyExc PStr
  | .float b => .ok (floatRepr b)
  | .complex r i => .ok (complexRepr r i)
  | c => constRepr c

/-- A float of a tree as source: an infinity is `1e309`, `-1e309`, a NaN `(1e309-1e309)`, and anything else its `repr`. -/
def floatText (b : Nat) (dot0 : Bool) : PStr :=
  match decodeBits b with
  | none => if b &&& 0xFFFFFFFFFFFFF != 0 then cs "(1e309-1e309)" else if b >>> 63 == 1 then cs "-1e309" else cs "1e309"
  | some _ => floatStr b dot0

/-- The text of a constant that is no tuple and no frozenset. In a complex the real part is left out if it is `0.0`, and the
imaginary part has a sign. -/
def constText : PyConst → Except PyExc PStr
  | .float b => .ok (floatText b true)
  | .complex r i => .ok (if r = 0 then floatText i false ++ cs "j" else
      cs "(" ++ floatText r false ++ (if (floatStr i false).head? = some 45 then [] else cs "+") ++ floatText i false ++ cs "j)")
  | c => rawRepr c

def isFloatC : PyConst → Bool | .float _ => true | _ => false
def isComplexC : PyConst → Bool | .complex _ _ => true | _ => false

section
variable {σ O : Type}

/-- `str.replace` is that of `str`. -/
def TextOps (W : AstWorld σ O) : Prop :=
  ∀ (t : PStr) (a b : String) (s : σ), a.toList ≠ [] →
    W.op (.meth "replace") [W.str t, W.str (cs a), W.str (cs b)] s = (.ok (W.str (strReplace (cs a) (cs b) t)), s)

/-- `value` is the constant `c`: `isinstance` and `repr` say what they do for it. -/
structure IsConst (W : AstWorld σ O) (value : O) (c : PyConst) : Prop where
  float : ∀ s, W.isinst value "float" s = (.ok (isFloatC c), s)
  complex : ∀ s, W.isinst value "complex" s = (.ok (isComplexC c), s)
  repr : ∀ s, W.repr value s = ((match rawRepr c with | .ok t => .ok (W.str t) | .error e => .error (.py e)), s)

/-- `_write_constant` of a constant calls `self.write` once, with its text; the `ValueError` of an int over the digit limit goes
out and nothing is written. -/
def ConstantText : Prop :=
  ∀ (σ O : Type) (W : AstWorld σ O) (self value write : O) (c : PyConst) (s : σ), TextOps W → IsConst W value c →
    (∀ s, W.getattr self "write" s = (.ok write, s)) →
    constantP W self value s = match constText c with
      | .error e => (.error (.py e), s)
      | .ok t => (W.call write [W.str t] >>= fun _ => pure W.none : JM σ O O) s

end

/-- Digits, a sign, a point and an `e`: no `i` and no `n`. -/
def Plain (t : PStr) : Prop := 105 ∉ t ∧ 110 ∉ t

theorem plain_append {a b : PStr} (ha : Plain a) (hb : Plain b) : Plain (a ++ b) := by
  simp only [Plain, List.mem_append, not_or] at *; exact ⟨⟨ha.1, hb.1⟩, ha.2, hb.2⟩
theorem plain_cons {c : Nat} {b : PStr} (h : c ≠ 105 ∧ c ≠ 110) (hb : Plain b) : Plain (c :: b) := by
  simp only [Plain, List.mem_cons, not_or] at *; exact ⟨⟨h.1.symm, hb.1⟩, h.2.symm, hb.2⟩
theorem plain_sub {a b : PStr} (h : ∀ x ∈ a, x ∈ b) (hb : Plain b) : Plain a := ⟨fun m => hb.1 (h _ m), fun m => hb.2 (h _ m)⟩
theorem plain_nil : Plain [] := by simp [Plain]

theorem plain_digits (n : Nat) : Plain ((Nat.toDigits 10 n).map Char.toNat) := by
  have key : ∀ x ∈ (Nat.toDigits 10 n).map Char.toNat, x ≤ 57 := by
    intro x hx
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
    have := Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc
    simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq] at this
    exact this.2
  exact ⟨fun m => absurd (key _ m) (by decide), fun m => absurd (key _ m) (by decide)⟩

theorem plain_go (num den : Nat) (e10 : Int) (bits : Nat) : ∀ fuel n, Plain (shortestDigits.go bits num den e10 fuel n).1 := by
  intro fuel
  induction fuel with
  | zero => intro n; unfold shortestDigits.go; exact plain_digits _
  | succ f ih =>
    intro n
    unfold shortestDigits.go
    simp only
    split
    · rename_i d _
      refine plain_sub ?_ (plain_digits d)
      intro x hx
      exact List.mem_reverse.1 ((List.dropWhile_suffix _).subset (List.mem_reverse.1 hx))
    · exact ih _

theorem plain_shortest (bits m : Nat) (e : Int) : Plain (shortestDigits bits m e).1 := plain_go _ _ _ _ _ _

theorem plain_replicate (n : Nat) : Plain (List.replicate n 48) := by
  constructor <;> intro m <;> have := List.eq_of_mem_replicate m <;> omega

theorem plain_format {ds : PStr} (h : Plain ds) (p : Int) (d : Bool) : Plain (formatShort ds p d) := by
  have take (n : Nat) : Plain (ds.take n) := plain_sub (fun _ m => List.mem_of_mem_take m) h
  have drop (n : Nat) : Plain (ds.drop n) := plain_sub (fun _ m => List.mem_of_mem_drop m) h
  unfold formatShort
  simp only
  split
  · refine plain_append ?_ (plain_cons (by decide) (plain_cons (by split <;> decide) ?_))
    · split
      · exact take 1
      · exact plain_append (take 1) (plain_cons (by decide) (drop 1))
    · split
      · exact plain_cons (by decide) (plain_digits _)
      · exact plain_digits _
  · split
    · exact plain_cons (by decide) (plain_cons (by decide) (plain_append (plain_replicate _) h))
    · split
      · refine plain_append (plain_append h (plain_replicate _)) ?_
        split
        · exact plain_cons (by decide) (plain_cons (by decide) plain_nil)
        · exact plain_nil
      · exact plain_append (take _) (plain_cons (by decide) (drop _))

theorem plain_float {b : Nat} (d : Bool) {x} (h : decodeBits b = some x) : Plain (floatStr b d) := by
  obtain ⟨neg, m, e⟩ := x
  have body : Plain (if m == 0 then (if d then cp "0.0" else cp "0") else
      let (ds, decpt) := shortestDigits (b &&& 0x7FFFFFFFFFFFFFFF) m e
      formatShort ds decpt d) := by
    split
    · split <;> (constructor <;> decide)
    · exact plain_format (plain_shortest _ _ _) _ _
  unfold floatStr
  simp only [h]
  split
  · exact plain_cons (by decide) body
  · exact body

/-- The two replacements, and what follows a part. -/
def subst (t : PStr) : PStr := strReplace (cs "nan") (cs "(1e309-1e309)") (strReplace (cs "inf") (cs "1e309") t)

theorem subst_plain {p : PStr} (h : Plain p) (q : PStr) : subst (p ++ q) = p ++ subst q := by
  have hi : cs "inf" = 105 :: [110, 102] := by decide
  have hn : cs "nan" = 110 :: [97, 110] := by decide
  unfold subst
  rw [hi, hn, replace_clean 105 _ _ p q h.1, replace_clean 110 _ _ p _ h.2]

theorem subst_float (b : Nat) (d : Bool) (q : PStr) : subst (floatStr b d ++ q) = floatText b d ++ subst q := by
  unfold floatText
  cases h : decodeBits b with
  | some x => exact subst_plain (plain_float d h) q
  | none =>
    simp only [floatStr, h]
    have h1 : cs "inf" = [105, 110, 102] := by decide
    have h2 : cs "nan" = [110, 97, 110] := by decide
    have h3 : cp "nan" = [110, 97, 110] := by decide
    have h4 : cp "inf" = [105, 110, 102] := by decide
    have h5 : cp "-inf" = [45, 105, 110, 102] := by decide
    have h6 : cs "1e309" = [49, 101, 51, 48, 57] := by decide
    have h7 : cs "-1e309" = [45, 49, 101, 51, 48, 57] := by decide
    split
    · simp [subst, strReplace, h1, h2, h3, replFrom, List.isPrefixOf]
    · split <;> simp [subst, strReplace, h1, h2, h4, h5, h6, h7, replFrom, List.isPrefixOf]

theorem subst_end : ∀ {p : PStr}, Plain p → subst p = p := fun {p} h => by
  have := subst_plain h []
  simpa [show subst [] = [] from rfl] using this

theorem subst_floatRepr (b : Nat) : subst (floatRepr b) = floatText b true := by
  have := subst_float b true []
  simpa [floatRepr, show subst [] = [] from rfl] using this

theorem subst_complex (r i : Nat) : (Except.ok (subst (complexRepr r i)) : Except PyExc PStr) = constText (.complex r i) := by
  simp only [constText]
  congr 1
  have hj : subst [106] = [106] := by decide
  have hj2 : subst [106, 41] = [106, 41] := by decide
  have c1 : cs "j" = [106] := by decide
  have c2 : cs "j)" = [106, 41] := by decide
  have c3 : cs "(" = [40] := by decide
  have c4 : cs "+" = [43] := by decide
  unfold complexRepr
  by_cases h : r = 0
  · simp only [h, beq_self_eq_true, ite_true]
    rw [subst_float, hj, c1]
  · have h' : (r == 0) = false := by simpa using h
    simp only [h, h', Bool.false_eq_true, ite_false, c2, c3, c4]
    have p40 : Plain [40] := by constructor <;> decide
    have p43 : Plain [43] := by constructor <;> decide
    have step (x : PStr) : subst (40 :: floatStr r false ++ x ++ [106, 41]) = [40] ++ floatText r false ++ subst (x ++ [106, 41]) := by
      rw [show 40 :: floatStr r false ++ x ++ [106, 41] = [40] ++ (floatStr r false ++ (x ++ [106, 41])) by simp,
        subst_plain p40, subst_float]; simp
    rw [step]
    split
    · rename_i t ht
      rw [subst_float, hj2]; simp [ht]
    · rename_i hn
      rw [show 43 :: floatStr i false ++ [106, 41] = [43] ++ (floatStr i false ++ [106, 41]) by simp, subst_plain p43, subst_float, hj2]
      have : ¬(floatStr i false).head? = some 45 := by
        intro e
        cases hf : floatStr i false with
        | nil => simp [hf] at e
        | cons a t => simp [hf] at e; exact hn t (by rw [hf, e])
      simp [this]

theorem constantText_proven : ConstantText := by
  intro σ O W self value write c s ht hc hw
  have n1 : "inf".toList ≠ [] := by decide
  have n2 : "nan".toList ≠ [] := by decide
  have special (t : PStr) (h : (isFloatC c || isComplexC c) = true) (hr : rawRepr c = .ok t) :
      constantP W self value s = (W.call write [W.str (subst t)] >>= fun _ => pure W.none : JM σ O O) s := by
    cases hf : isFloatC c <;> simp only [hf, Bool.false_or, Bool.true_or] at h <;>
    simp only [constantP, bind_run, pure_run, ite_run, hc.float, hc.complex, hc.repr, hw, hr, hf, h, ite_true, Bool.false_eq_true, ite_false,
      ht _ _ _ _ n1, ht _ _ _ _ n2] <;> rfl
  have other (h : isFloatC c = false) (h' : isComplexC c = false) :
      constantP W self value s = match rawRepr c with
        | .error e => (.error (.py e), s)
        | .ok t => (W.call write [W.str t] >>= fun _ => pure W.none : JM σ O O) s := by
    simp only [constantP, bind_run, pure_run, ite_run, hc.float, hc.complex, hc.repr, hw, h, h', Bool.false_eq_true, ite_false]
    cases rawRepr c <;> rfl
  cases c with
  | float b => rw [special _ rfl rfl, subst_floatRepr]; rfl
  | complex r i => rw [special _ rfl rfl, ← subst_complex]
  | _ => simp only [constText]; exact other rfl rfl

/-! ### The text of a `Constant` in an f-string -/

/-- What `_write_ftstring_inner` writes for one character: a brace is doubled; in a format spec a backslash and each quote get a
backslash before them, and a newline is a backslash and an `n`. -/
def innerEsc (spec : Bool) (c : Nat) : PStr :=
  if c = 123 then [123, 123] else if c = 125 then [125, 125]
  else if spec then
    if c = 92 then [92, 92] else if c = 39 then [92, 39] else if c = 34 then [92, 34] else if c = 10 then [92, 110] else [c]
  else [c]

/-- `node` is the constant text `v`. -/
structure IsText {σ O : Type} (W : AstWorld σ O) (node : O) (v : PStr) : Prop where
  joined : ∀ s, W.isinst node "JoinedStr" s = (.ok false, s)
  constant : ∀ s, W.isinst node "Constant" s = (.ok true, s)
  value : ∀ s, W.getattr node "value" s = (.ok (W.str v), s)
  str : ∀ s, W.isinst (W.str v) "str" s = (.ok true, s)

/-- For a text, one `self.write` of its characters, each through `innerEsc`. -/
def InnerText : Prop :=
  ∀ (σ O : Type) (W : AstWorld σ O) (n : Nat) (self node spec : O) (v : PStr) (b : Bool) (s : σ), TextOps W → IsText W node v →
    (∀ s, W.truth spec s = (.ok b, s)) →
    innerP W n self node spec s = (W.op (.meth "write") [self, W.str (v.flatMap (innerEsc b))] >>= fun _ => pure W.none : JM σ O O) s

theorem innerText_proven : InnerText := by
  intro σ O W n self node spec v b s ht hv hb
  have r (t : PStr) (a b : String) (h : a.toList ≠ []) (s : σ) :
      replaceP W (W.str t) a b s = (.ok (W.str (strReplace (cs a) (cs b) t)), s) := ht t a b s h
  have q : strReplace (cs "\n") (cs "\\n") (strReplace (cs "\"") (cs "\\\"") (strReplace (cs "'") (cs "\\'")
      (strReplace (cs "\\") (cs "\\\\") (strReplace (cs "}") (cs "}}") (strReplace (cs "{") (cs "{{") v))))) =
      v.flatMap (innerEsc true) := by
    rw [show cs "{" = [123] by decide, show cs "}" = [125] by decide, show cs "\\" = [92] by decide, show cs "'" = [39] by decide,
      show cs "\"" = [34] by decide, show cs "\n" = [10] by decide]
    simp only [replace_one, List.flatMap_assoc]
    congr 1; funext c
    by_cases h1 : c = 123
    · subst h1; decide
    by_cases h2 : c = 125
    · subst h2; decide
    by_cases h3 : c = 92
    · subst h3; decide
    by_cases h4 : c = 39
    · subst h4; decide
    by_cases h5 : c = 34
    · subst h5; decide
    by_cases h6 : c = 10
    · subst h6; decide
    simp [innerEsc, h1, h2, h3, h4, h5, h6]
  have p : strReplace (cs "}") (cs "}}") (strReplace (cs "{") (cs "{{") v) = v.flatMap (innerEsc false) := by
    rw [show cs "{" = [123] by decide, show cs "}" = [125] by decide, replace_one, replace_one, List.flatMap_assoc]
    congr 1; funext c
    by_cases h1 : c = 123
    · subst h1; decide
    · by_cases h2 : c = 125 <;> simp [innerEsc, h1, h2, show cs "}}" = [125, 125] by decide]
  rw [p] at q
  cases b <;>
  simp only [innerP, bind_run, pure_run, ite_run, hv.joined, hv.constant, hv.value, hv.str, hb, r _ "{" _ (by decide),
    r _ "}" _ (by decide), r _ "\\" _ (by decide), r _ "'" _ (by decide), r _ "\"" _ (by decide), r _ "\n" _ (by decide),
    Bool.false_eq_true, ite_true, ite_false, q, p]

/-! ### `append_joinedstr` and the C unparser of trees -/

/-- The C unparser of trees (CUnparse.lean) for a `JoinedStr`: the text of the values, as it is in a format spec, and else after
an `f` as the `repr` of the whole; the exception of a value goes out. -/
def JoinedText : Prop :=
  ∀ (f : Nat) (values : Ast) (spec : Bool), appendJoined (f + 1) values spec = match buildBody f (seqU values) spec with
    | .error e => .error e
    | .ok body => .ok (if spec then body else cp "f" ++ strRepr body)

theorem joinedText_proven : JoinedText := by
  intro f values spec
  simp only [appendJoined]
  cases buildBody f (seqU values) spec with
  | error e => rfl
  | ok body => cases spec <;> rfl

/-! ### `_pad_whitespace` -/

/-- At every place the character of the source if it is `\f` or `\t`, and else a space; nothing is added at the end. -/
def PadExact : Prop :=
  ∀ (s : List Nat) (i : Nat), (padWhitespace s)[i]? = s[i]?.map fun c => if c = 12 ∨ c = 9 then c else 32

theorem padExact_proven : PadExact := by
  intro s i
  simp only [padWhitespace, List.getElem?_map]
  congr 1; funext c
  simp

end PyLean.PyGrammar.Unparse.Any
