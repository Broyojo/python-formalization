import PyLean.PyGrammar.Check.CfWarn
import PyLean.PyGrammar.Check.FormatTwin

/-!
Exact statements for the helpers of `Python/ast_preprocess.c` whose result the walkers only pass on:
`make_const`, `remove_docstring`, `parse_format` and `fold_const_match_patterns`. The statements
about the first three are predicates on a function, so a wrong one can be shown not to satisfy them
(`FoldWrong.lean`).
-/

namespace PyLean.PyGrammar.Check

open PyLean
open PyLean.Binary64 (F64)

/-! ### `make_const` -/

/-- What `make_const` (`Python/ast_preprocess.c:133-153`) makes of the node and of the outcome of the
computation:

* a value: the node is a `Constant` of exactly that value, `kind` absent, where the node was;
* `KeyboardInterrupt`: it is raised (0 with the exception left set);
* any other exception: it is cleared, and the node is as before.

Wrong functions that fail: every exception let through, `KeyboardInterrupt` cleared too, a
`Constant(None)` for a failed computation, the location of the operand, `kind` set to `'u'`. -/
def MakesConst (mk : Ast → Py PyConst → Py Ast) : Prop :=
  (∀ (c : Ctor) (fs : List Ast) (l : Option Loc) (v : PyConst),
    mk (.node c fs l) (.ok v) = .ok (.node .Constant [.const v, .null] l)) ∧
  (∀ (n : Ast) (e : PyExc), e.className = "KeyboardInterrupt" → mk n (.error e) = .error e) ∧
  (∀ (n : Ast) (e : PyExc), e.className ≠ "KeyboardInterrupt" → mk n (.error e) = .ok n)

/-- The name `__debug__`. -/
def debugId : List Nat := "__debug__".toList.map Char.toNat

/-- `make_const` at its three uses: `MakesConst`; and what `astfold_expr` hands it for
`Name('__debug__', Load)` (`:625-629`): outside syntax-check mode the node becomes `Constant(True)` at
optimize level 0 and `Constant(False)` at every other level, `kind` absent, at the location of the
name. The two uses in `fold_const_match_patterns` are `MatchLiteralFold`. -/
def MakeConstSpec : Prop :=
  MakesConst makeConst ∧
  ∀ (st : PState) (cf : List Ast) (cl l : Option Loc), st.syntaxCheckOnly = false →
    (st.optimize = 0 → postFold st .Name [.ident debugId, .node .Load cf cl] l =
      .node .Constant [.const .true_, .null] l) ∧
    (st.optimize ≠ 0 → postFold st .Name [.ident debugId, .node .Load cf cl] l =
      .node .Constant [.const .false_, .null] l)

theorem makeConstSpec_proven : MakeConstSpec := by
  refine ⟨⟨fun _ _ _ _ => rfl, fun n e h => by simp [makeConst, h], fun n e h => by simp [makeConst, h]⟩, ?_⟩
  intro st cf cl l hs
  constructor <;> intro h <;> simp [postFold, hs, debugId, makeConst, made, h]

/-! ### `remove_docstring` -/

/-- `remove_docstring` (`Python/ast_preprocess.c:441-464`), which `astfold_body` calls at index 0 of a
body that starts with a docstring. A body of one statement becomes exactly one `Pass`, from the start
of that statement to 4 columns further on the same line, wherever the statement ended; from a longer
body the first statement goes and the others stay, in order.

Wrong functions that fail: the identity, `[Pass]` whatever follows, the last statement removed, an
empty body, the `Pass` ending where the docstring ended. -/
def RemovesDocstring (rm : List Ast → List Ast) : Prop :=
  (∀ (c : Ctor) (fs : List Ast) (l : Loc),
    rm [.node c fs (some l)] =
      [.node .Pass [] (some ⟨l.lineno, l.colOffset, l.lineno, l.colOffset + 4⟩)]) ∧
  (∀ (d s : Ast) (rest : List Ast), rm (d :: s :: rest) = s :: rest)

def RemoveDocstringSpec : Prop := RemovesDocstring removeDocstring

theorem removeDocstringSpec_proven : RemoveDocstringSpec := by
  refine ⟨fun _ _ _ => rfl, fun d s rest => ?_⟩
  unfold removeDocstring
  split
  · rename_i h; cases h
  · rw [stmtSeqRemoveItem_spec]
    rfl

/-! ### `parse_format` -/

/-- The digits of a width or a precision, as `snprintf("%d")` writes them. -/
def digitsOf (n : Int) : List Nat := (toString n).toList.map Char.toNat

/-- The format spec of `parse_format` (`:284-292`): `>` for a width without the `-` flag, the
width, `.` and the precision, each when given (`-1` is absent). -/
def specChars (ljust : Bool) (width prec : Int) : List Nat :=
  (if ljust = false ∧ 0 < width then [62] else []) ++
  (if 0 ≤ width then digitsOf width else []) ++
  (if 0 ≤ prec then 46 :: digitsOf prec else [])

/-- `parse_format` (`Python/ast_preprocess.c:275-316`) of the text after a `%` and the item it takes,
given how `simple_format_arg_parse` reads that text (`parse_agree` and `FormatFoldTwin` say how):

* not read, or read with a conversion other than `s`, `r` and `a`: nothing (`NULL`, no exception);
* else `FormattedValue(item, conversion, format_spec)` at the location of the item, and the rest of
  the text; the conversion is the character's code. `format_spec` is absent when neither a width nor
  a precision is given; otherwise it is a `Constant` of the text `specChars`, `kind` absent, with
  every position `-1`.

Wrong functions that fail: the location of the `BinOp` or `-1` for the `FormattedValue`, an empty
`Constant` for an absent spec, the spec at the item's location, `>` kept with `-`, a dropped
precision, the conversion of another character. -/
def ParsesFormat (pf : List Nat → Ast → Option (Ast × List Nat)) : Prop :=
  ∀ (s : List Nat) (c : Ctor) (fs : List Ast) (l : Loc),
    (simpleFormatArgParse s = none → pf s (.node c fs (some l)) = none) ∧
    (∀ spec lj w p rest, simpleFormatArgParse s = some (spec, lj, w, p, rest) →
      (spec ≠ 115 → spec ≠ 114 → spec ≠ 97 → pf s (.node c fs (some l)) = none) ∧
      ((spec = 115 ∨ spec = 114 ∨ spec = 97) →
        (w = -1 → p = -1 → pf s (.node c fs (some l)) =
          some (.node .FormattedValue [.node c fs (some l), .int spec, .null] (some l), rest)) ∧
        (0 ≤ w ∨ 0 ≤ p → pf s (.node c fs (some l)) =
          some (.node .FormattedValue [.node c fs (some l), .int spec,
            .node .Constant [.const (.str (specChars lj w p)), .null] (some ⟨-1, -1, -1, -1⟩)]
            (some l), rest))))

def ParseFormatSpec : Prop := ParsesFormat parseFormat

theorem specText_chars (lj : Bool) (w p : Int) :
    (specText lj w p).toList.map Char.toNat = specChars lj w p := by
  unfold specText specChars digitsOf
  by_cases h1 : 0 ≤ w <;> by_cases h2 : 0 ≤ p <;> by_cases h3 : 0 < w <;> cases lj <;>
    simp [h1, h2, h3] <;> omega

theorem digitsOf_ne (n : Int) : digitsOf n ≠ [] := by
  unfold digitsOf
  cases n with
  | ofNat n =>
    simp [toString, Int.repr]
  | negSucc n => simp [toString, Int.repr]

theorem specText_isEmpty (lj : Bool) (w p : Int) :
    (specText lj w p).isEmpty = true ↔ specChars lj w p = [] := by
  rw [← specText_chars]
  simp

theorem parseFormatSpec_proven : ParseFormatSpec := by
  intro s c fs l
  refine ⟨fun h => ?_, fun spec lj w p rest h => ⟨fun h1 h2 h3 => ?_, fun hs => ⟨fun h1 h2 => ?_, fun h1 => ?_⟩⟩⟩
  · simp [parseFormat, h]
  · simp [parseFormat, h, h1, h2, h3]
  · have hb : (spec == 115 || spec == 114 || spec == 97) = true := by simpa [or_assoc] using hs
    subst h1 h2
    simp [parseFormat, h]
    omega
  · have hb : (spec == 115 || spec == 114 || spec == 97) = true := by simpa [or_assoc] using hs
    have hne : specChars lj w p ≠ [] := by
      unfold specChars
      rcases h1 with h1 | h1
      · simp [h1, digitsOf_ne]
      · simp [h1]
    have he : (specText lj w p).isEmpty = false := by
      rw [Bool.eq_false_iff]
      intro h
      exact hne ((specText_isEmpty lj w p).mp h)
    have hc := specText_chars lj w p
    unfold parseFormat
    rw [h]
    simp only [Option.bind_eq_bind, Option.bind_some, hb, ↓reduceIte]
    unfold specText at he hc
    dsimp only at he hc
    simp only [he, Bool.false_eq_true, ↓reduceIte, constAtM1, hc]

/-! ### `fold_const_match_patterns` -/

/-- The fields of `_PyASTPreprocessState` that never change during a run. -/
structure Cfg where
  opt : Int
  fut : Bool
  syn : Bool
  en : Bool

def cfgOf (st : PState) : Cfg := ⟨st.optimize, st.futureAnnotations, st.syntaxCheckOnly, st.enableWarnings⟩

/-- A `Constant` node. -/
def isConstant : Ast → Bool
  | .node .Constant (.const _ :: _) _ => true
  | _ => false

/-- `-c`, `+c`, `a + c` or `a - c` with `c` a `Constant`: what `fold_const_match_patterns` looks into. -/
def literalShape : Ast → Bool
  | .node .UnaryOp [.node op _ _, c] _ => (op == .USub || op == .UAdd) && isConstant c
  | .node .BinOp [_, .node op _ _, c] _ => (op == .Add || op == .Sub) && isConstant c
  | _ => false

/-- "`out` is the value pattern `e` after folding", for `fold_const_match_patterns`
(`Python/ast_preprocess.c:861-899`):

* `off`: in syntax-check mode nothing changes;
* `other`: an expression that is not `-c`, `+c`, `a + c`, `a - c` with a constant `c` is left as it is,
  its children too;
* `unary`, `unaryKept`: `-c` and `+c` become the constant `PyNumber_Negative` or `PyNumber_Positive`
  gives, at the location of the expression; when that raises, nothing changes;
* `binary`, `binaryKept`, `binaryOther`: in `a + c` and `a - c`, `a` is folded first. If it is then a
  constant, the whole is the constant `PyNumber_Add` or `PyNumber_Subtract` gives, at the location of
  the expression; when that raises, or `a` is no constant, the operation stays, around the folded
  `a`. -/
inductive Lit (g : Cfg) : Ast → Ast → Prop
  | off {e : Ast} : g.syn = true → Lit g e e
  | other {e : Ast} : g.syn = false → literalShape e = false → Lit g e e
  | unary {op : Ctor} {ofs k : List Ast} {ol cl l : Option Loc} {v c : PyConst} :
      g.syn = false → op = .USub ∨ op = .UAdd → numUnary (op == .USub) v = .ok c →
      Lit g (.node .UnaryOp [.node op ofs ol, .node .Constant (.const v :: k) cl] l)
        (.node .Constant [.const c, .null] l)
  | unaryKept {op : Ctor} {ofs k : List Ast} {ol cl l : Option Loc} {v : PyConst} {x : PyExc} :
      g.syn = false → op = .USub ∨ op = .UAdd → numUnary (op == .USub) v = .error x →
      Lit g (.node .UnaryOp [.node op ofs ol, .node .Constant (.const v :: k) cl] l)
        (.node .UnaryOp [.node op ofs ol, .node .Constant (.const v :: k) cl] l)
  | binary {op : Ctor} {ofs k k' : List Ast} {ol cl cl' l : Option Loc} {a : Ast} {u v c : PyConst} :
      g.syn = false → op = .Add ∨ op = .Sub → Lit g a (.node .Constant (.const u :: k') cl') →
      numBinary (op == .Add) u v = .ok c →
      Lit g (.node .BinOp [a, .node op ofs ol, .node .Constant (.const v :: k) cl] l)
        (.node .Constant [.const c, .null] l)
  | binaryKept {op : Ctor} {ofs k k' : List Ast} {ol cl cl' l : Option Loc} {a : Ast} {u v : PyConst}
      {x : PyExc} :
      g.syn = false → op = .Add ∨ op = .Sub → Lit g a (.node .Constant (.const u :: k') cl') →
      numBinary (op == .Add) u v = .error x →
      Lit g (.node .BinOp [a, .node op ofs ol, .node .Constant (.const v :: k) cl] l)
        (.node .BinOp [.node .Constant (.const u :: k') cl', .node op ofs ol,
          .node .Constant (.const v :: k) cl] l)
  | binaryOther {op : Ctor} {ofs k : List Ast} {ol cl l : Option Loc} {a a' : Ast} {v : PyConst} :
      g.syn = false → op = .Add ∨ op = .Sub → Lit g a a' → isConstant a' = false →
      Lit g (.node .BinOp [a, .node op ofs ol, .node .Constant (.const v :: k) cl] l)
        (.node .BinOp [a', .node op ofs ol, .node .Constant (.const v :: k) cl] l)

/-- The double nearest to an integer, or the `float` itself: a real literal of a pattern. -/
inductive RealLit : PyConst → F64 → Prop
  | int {n : Int} : (F64.ofInt n).isInf = false → RealLit (.int n) (F64.ofInt n)
  | float {b : Nat} : RealLit (.float b) (F64.ofBits b)

/-- The arithmetic on the constants `_PyAST_Validate` lets into a value pattern: `-n` is exact for an
`int`; `-x` flips the sign bit of a `float`, and of both parts of a `complex`; `+c` is `c`; `a + z` for a
real `a` and a `complex` `z = re + im j` of any real part has the real part `a + re` (`a` as a double, the
exact sum rounded, ties to even) and the imaginary part `im`; `a - z` has `a - re` and `-im`, so
`0 - 0j` has the imaginary part `-0.0`; an `int` past the largest double raises `OverflowError` in
both. -/
def LiteralArithmetic : Prop :=
  (∀ n : Int, numUnary true (.int n) = .ok (.int (-n))) ∧
  (∀ b : Nat, numUnary true (.float b) = .ok (.float (b ^^^ signBit))) ∧
  (∀ a b : Nat, numUnary true (.complex a b) = .ok (.complex (a ^^^ signBit) (b ^^^ signBit))) ∧
  (∀ n : Int, numUnary false (.int n) = .ok (.int n)) ∧
  (∀ b : Nat, numUnary false (.float b) = .ok (.float b)) ∧
  (∀ a b : Nat, numUnary false (.complex a b) = .ok (.complex a b)) ∧
  (∀ (a : PyConst) (x : F64) (re im : Nat), RealLit a x →
    numBinary true a (.complex re im) = .ok (.complex (x.add (.ofBits re)).bits im) ∧
    numBinary false a (.complex re im) = .ok (.complex (x.sub (.ofBits re)).bits (im ^^^ signBit))) ∧
  (∀ (n : Int) (add : Bool) (re im : Nat), (F64.ofInt n).isInf = true →
    numBinary add (.int n) (.complex re im) =
      .error (.overflowError "int too large to convert to float"))

/-- `fold_const_match_patterns`, for every expression and state, with fuel above the depth of the
tree: the function returns 1, its result satisfies `Lit`, and nothing else does; and `LiteralArithmetic`
says what the constants are. Stated of `F`, the node the function leaves.

Wrong functions that fail: the identity; one that does not fold the signed left operand of `-1 + 2j`;
one that keeps `1 + (3+4j)`; one that folds `~1` or `2 * 1j`; one that puts back the unfolded left
operand of `-10**400 + 1j`, or fails there; one that folds in syntax-check mode; one that walks an
`Attribute`. -/
def FoldsLiterals (F : PState → Ast → Py Ast) : Prop :=
  ∀ (st : PState) (e : Ast), ∃ out, F st e = .ok out ∧ Lit (cfgOf st) e out ∧
    ∀ o, Lit (cfgOf st) e o → o = out

def MatchLiteralFold : Prop :=
  LiteralArithmetic ∧ ∀ n : Nat, FoldsLiterals fun st e => foldConst st (astSize e + n) e

theorem literalArithmetic_proven : LiteralArithmetic := by
  refine ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl, ?_, ?_⟩
  · intro a x re im h
    cases h with
    | int h => simp [numBinary, realToDouble, intOf, h]
    | float => simp [numBinary, realToDouble, intOf]
  · intro n add re im h
    simp [numBinary, realToDouble, intOf, h]

theorem signOp_iff (op : Ctor) (neg : Bool) :
    signOp op = some neg ↔ (op = .USub ∨ op = .UAdd) ∧ neg = (op == .USub) := by
  cases op <;> cases neg <;> decide

theorem sumOp_iff (op : Ctor) (add : Bool) :
    sumOp op = some add ↔ (op = .Add ∨ op = .Sub) ∧ add = (op == .Add) := by
  cases op <;> cases add <;> decide

theorem makeConst_err (n : Ast) (x : PyExc) (h : x.className ≠ "KeyboardInterrupt") :
    makeConst n (.error x) = .ok n := by simp [makeConst, h]

/-- Whatever satisfies `Lit` is what the function computes. -/
theorem lit_fold {g : Cfg} {e o : Ast} (h : Lit g e o) : ∀ (st : PState) (f : Nat),
    st.syntaxCheckOnly = g.syn → astSize e ≤ f → foldConst st f e = .ok o := by
  have pos : ∀ e : Ast, 1 ≤ astSize e := fun e => by cases e <;> simp only [astSize] <;> omega
  induction h with
  | @off e hs =>
    intro st f h hf
    cases f with
    | zero => rfl
    | succ f => simp [foldConst, h, hs]
  | @other e hs hl =>
    intro st f h hf
    cases f with
    | zero => rfl
    | succ f =>
      simp only [foldConst, h, hs, Bool.false_eq_true, ↓reduceIte]
      split
      · rename_i op _ _ v _ _ _
        have : signOp op = none := by
          revert hl; cases op <;> simp [literalShape, isConstant, signOp]
        simp [this]
      · rename_i _ op _ _ _ _ _ _
        have : sumOp op = none := by
          revert hl; cases op <;> simp [literalShape, isConstant, sumOp]
        simp [this]
      · rfl
  | unary hs ho hv =>
    intro st f h hf
    cases f with
    | zero => have := pos (.node .UnaryOp [] none); simp only [astSize] at hf; omega
    | succ f =>
      simp only [foldConst, h, hs, Bool.false_eq_true, ↓reduceIte, (signOp_iff _ _).mpr ⟨ho, rfl⟩, hv, makeConst]
  | unaryKept hs ho hv =>
    intro st f h hf
    cases f with
    | zero => simp only [astSize] at hf; omega
    | succ f =>
      simp only [foldConst, h, hs, Bool.false_eq_true, ↓reduceIte, (signOp_iff _ _).mpr ⟨ho, rfl⟩, hv]
      exact makeConst_err _ _ (numUnary_error _ _ _ hv)
  | binary hs ho _ hv ih =>
    intro st f h hf
    cases f with
    | zero => simp only [astSize] at hf; omega
    | succ f =>
      have := ih st f h (by simp only [astSize, astSize.sizeList] at hf; omega)
      simp only [foldConst, h, hs, Bool.false_eq_true, ↓reduceIte, (sumOp_iff _ _).mpr ⟨ho, rfl⟩, this, hv, makeConst]
  | binaryKept hs ho _ hv ih =>
    intro st f h hf
    cases f with
    | zero => simp only [astSize] at hf; omega
    | succ f =>
      have := ih st f h (by simp only [astSize, astSize.sizeList] at hf; omega)
      simp only [foldConst, h, hs, Bool.false_eq_true, ↓reduceIte, (sumOp_iff _ _).mpr ⟨ho, rfl⟩, this, hv]
      exact makeConst_err _ _ (numBinary_error _ _ _ _ hv)
  | binaryOther hs ho _ hc ih =>
    intro st f h hf
    cases f with
    | zero => simp only [astSize] at hf; omega
    | succ f =>
      have := ih st f h (by simp only [astSize, astSize.sizeList] at hf; omega)
      simp only [foldConst, h, hs, Bool.false_eq_true, ↓reduceIte, (sumOp_iff _ _).mpr ⟨ho, rfl⟩, this]
      split
      · simp [isConstant] at hc
      · rfl

/-- Every expression has a result that satisfies `Lit`. -/
theorem lit_total (g : Cfg) : ∀ (n : Nat) (e : Ast), astSize e ≤ n → ∃ o, Lit g e o
  | 0, e, h => by cases e <;> simp only [astSize] at h <;> omega
  | n + 1, e, h => by
    by_cases hs : g.syn = true
    · exact ⟨e, .off hs⟩
    have hs : g.syn = false := by simpa using hs
    by_cases hl : literalShape e = true
    · unfold literalShape at hl
      split at hl
      · rename_i op ofs ol c l
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hl
        obtain ⟨ho, hc⟩ := hl
        unfold isConstant at hc
        split at hc
        · rename_i v k cl
          cases hv : numUnary (op == .USub) v with
          | ok c => exact ⟨_, .unary hs ho hv⟩
          | error x => exact ⟨_, .unaryKept hs ho hv⟩
        · cases hc
      · rename_i a op ofs ol c l
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hl
        obtain ⟨ho, hc⟩ := hl
        obtain ⟨a', ha⟩ := lit_total g n a (by simp only [astSize, astSize.sizeList] at h; omega)
        unfold isConstant at hc
        split at hc
        · rename_i v k cl
          by_cases hk : isConstant a' = true
          · unfold isConstant at hk
            split at hk
            · rename_i u k' cl'
              cases hv : numBinary (op == .Add) u v with
              | ok c => exact ⟨_, .binary hs ho ha hv⟩
              | error x => exact ⟨_, .binaryKept hs ho ha hv⟩
            · cases hk
          · exact ⟨_, .binaryOther hs ho ha (by simpa using hk)⟩
        · cases hc
      · cases hl
    · exact ⟨e, .other hs (by simpa using hl)⟩

theorem matchLiteralFold_proven : MatchLiteralFold := by
  refine ⟨literalArithmetic_proven, fun n st e => ?_⟩
  obtain ⟨o, ho⟩ := lit_total (cfgOf st) _ e (Nat.le_refl _)
  have h1 := lit_fold ho st (astSize e + n) rfl (by omega)
  refine ⟨o, h1, ho, fun o' ho' => ?_⟩
  have h2 := lit_fold ho' st (astSize e + n) rfl (by omega)
  rw [h1] at h2
  exact (Except.ok.inj h2).symm

end PyLean.PyGrammar.Check
