import PyLean.Registry
import PyLean.PyGrammar.Unparse.CVis.Tree
import PyLean.PyGrammar.Unparse.CVis.Append

/-! Registry entries for Python/ast_unparse.c. -/

namespace PyLean.PyGrammar.Unparse.CVis

open PyLean PyLean.Registry
open PyLean.JsonMod.DecObj (JM Exn Out Then)

/-- A search for the brace that fails, with -2 and an error indicator that is set, makes `append_interpolation_str` fail. -/
def FindErrorReported : Prop := ∀ (σ R E S : Type) (W : World σ R E S) (w : R) (o : S) (s : σ), (W.findBrace o s).1 = -2 →
  ∃ e s', interpStr W w o s = (.error e, s')
def isOk {α β : Type} : Except α β → Bool
  | .ok _ => true
  | .error _ => false
theorem findErrorReported_refuted : ¬FindErrorReported := fun h => by
  obtain ⟨e, s', h⟩ := h St Nat Vis.V Vis.V (tree 0) 0 .none { bufs := [[]] } rfl
  have hd : isOk (interpStr (tree 0) 0 Vis.V.none { bufs := [[]] }).1 = true := by decide +kernel
  rw [h] at hd
  cases hd

def ReprRow : Prop :=
  ∀ (σ R E S : Type) (W : World σ R E S) (w : R) (o : S) (s : σ) (r : Out σ S Unit), SRepr W w o s r ↔ r = appendRepr W w o s
theorem reprRow_proven : ReprRow :=
  fun _ _ _ _ W w o s r => repr_iff W w o s r
def BoolopRow : Prop :=
  ∀ (σ R E S : Type) (W : World σ R E S) (w : R) (op : Int) (vs : List E) (l : Int), aBoolop W w op vs l = run W w (boolopActs op vs l)
theorem boolopRow_proven : BoolopRow :=
  fun _ _ _ _ W w op vs l => boolop_run W w op vs l
def BinopRow : Prop :=
  ∀ (σ R E S : Type) (W : World σ R E S) (w : R) (a : E) (op : Int) (b : E) (l : Int), aBinop W w a op b l = run W w (binopActs a op b l)
theorem binopRow_proven : BinopRow :=
  fun _ _ _ _ W w a op b l => binop_run W w a op b l
def UnaryopRow : Prop :=
  ∀ (σ R E S : Type) (W : World σ R E S) (w : R) (op : Int) (a : E) (l : Int), aUnaryop W w op a l = run W w (unaryopActs op a l)
theorem unaryopRow_proven : UnaryopRow :=
  fun _ _ _ _ W w op a l => unaryop_run W w op a l
def ArgsRow : Prop :=
  (∀ (σ R E S : Type) (W : World σ R E S) (w : R) (a : Arg E S), aArg W w a = run W w (argActs a)) ∧
  (∀ (σ R E S : Type) (W : World σ R E S) (w : R) (a : Args E S), aArgs W w a = run W w (argsActs a))
theorem argsRow_proven : ArgsRow :=
  ⟨fun _ _ _ _ W w a => arg_run W w a,
    fun _ _ _ _ W w a => args_run W w a⟩
def LambdaRow : Prop :=
  ∀ (σ R E S : Type) (W : World σ R E S) (w : R) (a : Args E S) (b : E) (l : Int), aLambda W w a b l = run W w (lambdaActs a b l)
theorem lambdaRow_proven : LambdaRow :=
  fun _ _ _ _ W w a b l => lambda_run W w a b l
def IfexpRow : Prop :=
  ∀ (σ R E S : Type) (W : World σ R E S) (w : R) (t b o : E) (l : Int), aIfexp W w t b o l = run W w (ifexpActs t b o l)
theorem ifexpRow_proven : IfexpRow :=
  fun _ _ _ _ W w t b o l => ifexp_run W w t b o l
def DictRow : Prop :=
  ∀ (σ R E S : Type) (W : World σ R E S) (w : R) (ks : List (Option E)) (vs : List E), ks.length = vs.length → aDict W w ks vs = run W w (dictActs ks vs)
theorem dictRow_proven : DictRow :=
  fun _ _ _ _ W w ks vs h => dict_run W w ks vs h
def DisplaysRow : Prop :=
  (∀ (σ R E S : Type) (W : World σ R E S) (w : R) (xs : List E), aSet W w xs = run W w (.chr 123 :: eltsActs xs ++ [.chr 125])) ∧
  (∀ (σ R E S : Type) (W : World σ R E S) (w : R) (xs : List E), aList W w xs = run W w (.chr 91 :: eltsActs xs ++ [.chr 93])) ∧
  (∀ (σ R E S : Type) (W : World σ R E S) (w : R) (xs : List E) (l : Int), aTuple W w xs l = run W w (tupleActs xs l))
theorem displaysRow_proven : DisplaysRow :=
  ⟨fun _ _ _ _ W w xs => set_run W w xs,
    fun _ _ _ _ W w xs => list_run W w xs,
    fun _ _ _ _ W w xs l => tuple_run W w xs l⟩
def ComprehensionsRow : Prop :=
  (∀ (σ R E S : Type) (W : World σ R E S) (w : R) (g : Comp E), aComprehension W w g = run W w (compActs g)) ∧
  (∀ (σ R E S : Type) (W : World σ R E S) (w : R) (gs : List (Comp E)), aComprehensions W w gs = run W w (gs.flatMap compActs)) ∧
  (∀ (σ R E S : Type) (W : World σ R E S) (w : R) (x : E) (gs : List (Comp E)), aGenexp W w x gs = run W w (genActs 40 41 x gs)) ∧
  (∀ (σ R E S : Type) (W : World σ R E S) (w : R) (x : E) (gs : List (Comp E)), aListcomp W w x gs = run W w (genActs 91 93 x gs)) ∧
  (∀ (σ R E S : Type) (W : World σ R E S) (w : R) (x : E) (gs : List (Comp E)), aSetcomp W w x gs = run W w (genActs 123 125 x gs))
theorem comprehensionsRow_proven : ComprehensionsRow :=
  ⟨fun _ _ _ _ W w g => comp_run W w g,
    fun _ _ _ _ W w gs => comps_run W w gs,
    fun _ _ _ _ W w x gs => genexp_run W w x gs,
    fun _ _ _ _ W w x gs => listcomp_run W w x gs,
    fun _ _ _ _ W w x gs => setcomp_run W w x gs⟩
def DictcompRow : Prop :=
  ∀ (σ R E S : Type) (W : World σ R E S) (w : R) (k : E) (v : Option E) (gs : List (Comp E)), aDictcomp W w k v gs = run W w (dictcompActs k v gs)
theorem dictcompRow_proven : DictcompRow :=
  fun _ _ _ _ W w k v gs => dictcomp_run W w k v gs
def CompareRow : Prop :=
  ∀ (σ R E S : Type) (W : World σ R E S) (w : R) (a : E) (ops : List Int) (cs : List E) (l : Int), ops.length = cs.length → aCompare W w a ops cs l = run W w (compareActs a ops cs l)
theorem compareRow_proven : CompareRow :=
  fun _ _ _ _ W w a ops cs l h => compare_run W w a ops cs l h
def CallRow : Prop :=
  (∀ (σ R E S : Type) (W : World σ R E S) (w : R) (k : Kw E S), aKeyword W w k = run W w (kwActs k)) ∧
  (∀ (σ R E S : Type) (W : World σ R E S) (w : R) (f : E) (as : List E) (ks : List (Kw E S)), aCall W w f as ks = run W w (callActs W f as ks))
theorem callRow_proven : CallRow :=
  ⟨fun _ _ _ _ W w k => keyword_run W w k,
    fun _ _ _ _ W w f as ks => call_run W w f as ks⟩
def EscapeBracesRow : Prop :=
  (∀ (σ R E S : Type) (W : World σ R E S) (o : S) (s : σ) (r : Out σ S S), SEscape W o s r ↔ r = escapeBraces W o s) ∧
  (∀ (σ R E S : Type) (W : World σ R E S) (w : R) (o : S) (s : σ) (r : Out σ S Unit), SUnicode W w o s r ↔ r = fstringUnicode W w o s)
theorem escapeBracesRow_proven : EscapeBracesRow :=
  ⟨fun _ _ _ _ W o s r => escape_iff W o s r,
    fun _ _ _ _ W w o s r => unicode_iff W w o s r⟩
def FstringElementRow : Prop :=
  ∀ (σ R E S : Type) (W : World σ R E S) (w : R) (e : E) (b : Bool) (s : σ) (r : Out σ S Unit), SElement W w e b s r ↔ r = fstringElement W w e b s
theorem fstringElementRow_proven : FstringElementRow :=
  fun _ _ _ _ W w e b s r => element_iff W w e b s r
def FtstringBodyRow : Prop :=
  (∀ (σ R E S : Type) (W : World σ R E S) (vs : List E) (b : Bool) (s : σ) (r : Out σ S S),
    Fresh W (bodyActs vs b) s r (fun t s => r = (.ok t, s)) ↔ r = buildBody W vs b s) ∧
  (∀ (σ R E S : Type) (W : World σ R E S) (w : R) (vs : List E) (s : σ) (r : Out σ S Unit), STemplate W w vs s r ↔ r = templateStr W w vs s)
theorem ftstringBodyRow_proven : FtstringBodyRow :=
  ⟨fun _ _ _ _ W vs b s r => buildBody_iff W vs b s r,
    fun _ _ _ _ W w vs s r => template_iff W w vs s r⟩
def InterpolationRow : Prop :=
  (∀ (σ R E S : Type) (W : World σ R E S) (w : R) (o : S) (s : σ), interpStr W w o s = run W w (braceActs W o s) (W.findBrace o s).2) ∧
  (∀ (σ R E S : Type) (W : World σ R E S) (w : R) (e : E) (s : σ) (r : Out σ S Unit),
    Fresh W [.expr e prOr] s r (fun t s => r = run W w (braceActs W t s) (W.findBrace t s).2) ↔ r = interpValue W w e s) ∧
  (∀ (σ R E S : Type) (W : World σ R E S) (w : R) (c : Int), interpConversion W w c = run W w (convActs c)) ∧
  (∀ (σ R E S : Type) (W : World σ R E S) (w : R) (f : Option E), interpSpec W w f = run W w (specActs f)) ∧
  (∀ (σ R E S : Type) (W : World σ R E S) (w : R) (o : S) (c : Int) (f : Option E) (s : σ),
    interpolation W w o c f s = run W w (braceActs W o s ++ convActs c ++ specActs f ++ [.text "}"]) (W.findBrace o s).2) ∧
  (∀ (σ R E S : Type) (W : World σ R E S) (w : R) (v : E) (c : Int) (f : Option E) (s : σ) (r : Out σ S Unit),
    SFormatted W w v c f s r ↔ r = formattedValue W w v c f s)
theorem interpolationRow_proven : InterpolationRow :=
  ⟨fun _ _ _ _ W w o s => interpStr_eq W w o s,
    fun _ _ _ _ W w e s r => interpValue_iff W w e s r,
    fun _ _ _ _ W w c => conv_run W w c,
    fun _ _ _ _ W w f => spec_run W w f,
    fun _ _ _ _ W w o c f s => interpolation_eq W w o c f s,
    fun _ _ _ _ W w v c f s r => formatted_iff W w v c f s r⟩
def ConstantRow : Prop :=
  ∀ (σ R E S : Type) (W : World σ R E S) (w : R) (o : S) (s : σ) (r : Out σ S Unit), SConst W w o s r ↔ r = aConstant W w o s
theorem constantRow_proven : ConstantRow :=
  fun _ _ _ _ W w o s r => constant_iff W w o s r
def AttributeRow : Prop :=
  (∀ (σ R E S : Type) (W : World σ R E S) (w : R) (v : E) (a : S), aAttribute W w v a = run W w (attributeActs W v a)) ∧
  (∀ (σ R E S : Type) (W : World σ R E S) (w : R) (a b c : Option E), aSlice W w a b c = run W w (sliceActs a b c)) ∧
  (∀ (σ R E S : Type) (W : World σ R E S) (w : R) (v x : E), aSubscript W w v x = run W w ([.expr v prAtom, .chr 91, .expr x prTuple, .chr 93])) ∧
  (∀ (σ R E S : Type) (W : World σ R E S) (w : R) (v : E), aStarred W w v = run W w ([.chr 42, .expr v prExpr]))
theorem attributeRow_proven : AttributeRow :=
  ⟨fun _ _ _ _ W w v a => attribute_run W w v a,
    fun _ _ _ _ W w a b c => slice_run W w a b c,
    fun _ _ _ _ W w v x => subscript_run W w v x,
    fun _ _ _ _ W w v => starred_run W w v⟩
def YieldRow : Prop :=
  (∀ (σ R E S : Type) (W : World σ R E S) (w : R) (v : Option E), aYield W w v = run W w (yieldActs v)) ∧
  (∀ (σ R E S : Type) (W : World σ R E S) (w : R) (v : E), aYieldFrom W w v = run W w ([.text "(yield from ", .expr v prTest, .chr 41])) ∧
  (∀ (σ R E S : Type) (W : World σ R E S) (w : R) (v : E) (l : Int), aAwait W w v l = run W w (paren (l > prAwait) [.text "await ", .expr v prAtom])) ∧
  (∀ (σ R E S : Type) (W : World σ R E S) (w : R) (t v : E) (l : Int), aNamedExpr W w t v l = run W w (paren (l > prTuple) [.expr t prAtom, .text " := ", .expr v prAtom]))
theorem yieldRow_proven : YieldRow :=
  ⟨fun _ _ _ _ W w v => yield_run W w v,
    fun _ _ _ _ W w v => yieldFrom_run W w v,
    fun _ _ _ _ W w v l => await_run W w v l,
    fun _ _ _ _ W w t v l => namedExpr_run W w t v l⟩
def ExprRow : Prop :=
  ∀ (σ R E S : Type) (W : World σ R E S) (w : R) (e : E) (l : Int), Paired (W.node e) → ∀ (s : σ) (r : Out σ S Unit),
    SExpr W w e l s r ↔ r = aExpr W w e l s
theorem exprRow_proven : ExprRow :=
  fun _ _ _ _ W w e l h s r => expr_iff W w e l h s r
def AsUnicodeRow : Prop :=
  (∀ (σ R E S : Type) (W : World σ R E S) (e : E) (l : Int) (s : σ) (r : Out σ S S),
    Fresh W [.expr e l] s r (fun t s => r = (.ok t, s)) ↔ r = exprAsUnicode W e l s) ∧
  (∀ (σ R E S : Type) (W : World σ R E S) (e : E) (s : σ) (r : Out σ S S),
    Fresh W [.expr e prTest] s r (fun t s => r = (.ok t, s)) ↔ r = pyAstExprAsUnicode W e s)
theorem asUnicodeRow_proven : AsUnicodeRow :=
  ⟨fun _ _ _ _ W e l s r => exprAsUnicode_iff W e l s r,
    fun _ _ _ _ W e s r => exprAsUnicode_iff W e prTest s r⟩

def cScope : String := "Unparse/CVis/. The nodes are the C structs of any tree, for any type of expressions and objects; repr, PyUnicode_Replace, the writer and the calls for the children are any functions of the state, each of which can fail with any exception. What is written is given as the list of calls (the actions) with their arguments; run does them in order, and the first that fails ends the function with its exception. The statement is an equation, or an equivalence, with the body, so it leaves one function. Not in the model: the size of a writer, reference counts and the C stack. Difftest difftest/pygrammar_unparse_vis.py --part c: annotations compiled under from __future__ import annotations, parsed and mutated; a tree that the validator or the symbol table refuses is left out. No statement here relates the C code to ast.unparse."

def cEntries : List Entry := [
  { id := "pygrammar-unparse-cvis-append", pyFile := "Python/ast_unparse.c", pyFns := ["append_char", "append_charp"]
    statement := "append_char(writer, ch), for every writer and number: for ch up to 0x10FFFF, surrogates too, the character is written and 0 returned; else nothing is written, ValueError 'character must be in range(0x110000)' is set and -1 returned. append_charp(writer, charp), for every C string: the bytes before the first NUL are decoded as strict UTF-8, that is written and 0 returned; if they are not UTF-8, nothing is written, the UnicodeDecodeError is set and -1 returned. The two agree: the encoding of any characters but NUL and surrogates leaves the writer, its kind too, that append_char leaves for each of them in turn."
    source := "Python/ast_unparse.c:32-41", status := .proven
    prop := ``AppendRow, thm := some ``appendRow_proven
    notes := "Unparse/CVis/Append.lean, over the writer of unicodeobj-writer-text; these are the actions chr and text of the other entries. Unique up to the kind of the writer. Refuted: the low byte only, a number out of range replaced, 1 returned, each byte as a character, the NUL written, bad UTF-8 dropped in silence. Limit: allocation succeeds. ast_unparse.c calls them only with ASCII constants. Difftest difftest/pygrammar_append_diff.py, which calls the C functions." },
  { id := "pygrammar-unparse-cvis-repr", pyFile := "Python/ast_unparse.c", pyFns := ["append_repr"]
    statement := "append_repr(writer, obj): repr(obj) is written, and for an exact float that is infinite and for an exact complex with 1e309 for each 'inf' of it. A NaN stays 'nan', also in a complex, and an instance of a subclass keeps its 'inf'. An exception of repr or of the replacement goes out with nothing written."
    source := "Python/ast_unparse.c:87-114", status := .proven
    prop := ``ReprRow, thm := some ``reprRow_proven
    notes := cScope ++ " The Python twin, _write_constant, takes subclasses too and writes a NaN as (1e309-1e309)." },
  { id := "pygrammar-unparse-cvis-boolop", pyFile := "Python/ast_unparse.c", pyFns := ["append_ast_boolop"]
    statement := "append_ast_boolop(writer, e, level): the values with ' and ' between them, each at PR_NOT, in parentheses if level > PR_AND; for any other operator number ' or ', PR_AND and PR_OR."
    source := "Python/ast_unparse.c:140-159", status := .proven
    prop := ``BoolopRow, thm := some ``boolopRow_proven
    notes := cScope ++ " The Python twin raises the level from value to value." },
  { id := "pygrammar-unparse-cvis-binop", pyFile := "Python/ast_unparse.c", pyFns := ["append_ast_binop"]
    statement := "append_ast_binop(writer, e, level), by the table of the 13 operators (binTable): left, the operator between spaces and right, in parentheses if level is above that of the operator; left is at that level and right at the next, for ** the other way round. Any other operator number is the SystemError 'unknown binary operator' with nothing written."
    source := "Python/ast_unparse.c:162-194", status := .proven
    prop := ``BinopRow, thm := some ``binopRow_proven
    notes := cScope },
  { id := "pygrammar-unparse-cvis-unaryop", pyFile := "Python/ast_unparse.c", pyFns := ["append_ast_unaryop"]
    statement := "append_ast_unaryop(writer, e, level): '~', '+' or '-' and the operand at PR_FACTOR, or 'not ' and the operand at PR_NOT, in parentheses if level is above that; any other operator number is the SystemError 'unknown unary operator' with nothing written."
    source := "Python/ast_unparse.c:197-218", status := .proven
    prop := ``UnaryopRow, thm := some ``unaryopRow_proven
    notes := cScope },
  { id := "pygrammar-unparse-cvis-args", pyFile := "Python/ast_unparse.c", pyFns := ["append_ast_arg", "append_ast_args"]
    statement := "append_ast_arg(writer, arg): the name, and ': ' and the annotation if there is one. append_ast_args(writer, args), for lists of any lengths: with ', ' between them, posonlyargs and args, each with '=' and its default if it has one, the defaults belonging to the last arguments, and ', /' after the last posonlyarg; '*' and the vararg, or '*' alone if there are only kwonlyargs; each kwonlyarg with '=' and its default if that is not NULL; '**' and the kwarg."
    source := "Python/ast_unparse.c:221-297", status := .proven
    prop := ``ArgsRow, thm := some ``argsRow_proven
    notes := cScope },
  { id := "pygrammar-unparse-cvis-lambda", pyFile := "Python/ast_unparse.c", pyFns := ["append_ast_lambda"]
    statement := "append_ast_lambda(writer, e, level): 'lambda', a space only if there is a posonlyarg or an arg, the arguments, ': ' and the body at PR_TEST, in parentheses if level > PR_TEST. So lambda *a: 0 is written as lambda*a: 0."
    source := "Python/ast_unparse.c:300-311", status := .proven
    prop := ``LambdaRow, thm := some ``lambdaRow_proven
    notes := cScope },
  { id := "pygrammar-unparse-cvis-ifexp", pyFile := "Python/ast_unparse.c", pyFns := ["append_ast_ifexp"]
    statement := "append_ast_ifexp(writer, e, level): body, ' if ', test, ' else ' and orelse, in parentheses if level > PR_TEST; body and test are at PR_TEST + 1, orelse at PR_TEST."
    source := "Python/ast_unparse.c:314-324", status := .proven
    prop := ``IfexpRow, thm := some ``ifexpRow_proven
    notes := cScope },
  { id := "pygrammar-unparse-cvis-dict", pyFile := "Python/ast_unparse.c", pyFns := ["append_ast_dict"]
    statement := "append_ast_dict(writer, e): in braces, with ', ' between them, key, ': ' and value, both at PR_TEST, and for a key that is NULL '**' and the value at PR_EXPR."
    source := "Python/ast_unparse.c:327-350", status := .proven
    prop := ``DictRow, thm := some ``dictRow_proven
    notes := cScope ++ " Hypothesis: as many keys as values, which validate_expr of Python/ast.c asks for and the parser gives." },
  { id := "pygrammar-unparse-cvis-displays", pyFile := "Python/ast_unparse.c", pyFns := ["append_ast_set", "append_ast_list", "append_ast_tuple"]
    statement := "append_ast_set and append_ast_list: the elements at PR_TEST with ', ' between them, in braces or in brackets, so an empty set is '{}'. append_ast_tuple(writer, e, level): '()' for no elements at any level; else the elements at PR_TEST with ', ' between them and a comma after a single one, in parentheses if level > PR_TUPLE."
    source := "Python/ast_unparse.c:353-403", status := .proven
    prop := ``DisplaysRow, thm := some ``displaysRow_proven
    notes := cScope ++ " The Python twin writes an empty Set, which the parser never makes, as {*()}." },
  { id := "pygrammar-unparse-cvis-comprehensions", pyFile := "Python/ast_unparse.c", pyFns := ["append_ast_comprehension", "append_ast_comprehensions", "append_ast_genexp", "append_ast_listcomp", "append_ast_setcomp"]
    statement := "append_ast_comprehension(writer, gen): ' async for ' or ' for ', the target at PR_TUPLE, ' in ', the iter and, for each of the ifs, ' if ' and the condition, these at PR_TEST + 1. append_ast_comprehensions: one after the other. append_ast_genexp, append_ast_listcomp and append_ast_setcomp: elt at PR_TEST and the comprehensions, in parentheses, brackets or braces."
    source := "Python/ast_unparse.c:406-461", status := .proven
    prop := ``ComprehensionsRow, thm := some ``comprehensionsRow_proven
    notes := cScope },
  { id := "pygrammar-unparse-cvis-dictcomp", pyFile := "Python/ast_unparse.c", pyFns := ["append_ast_dictcomp"]
    statement := "append_ast_dictcomp(writer, e): in braces, key, ': ' and value, or '**' and key if value is NULL (3.15), all at PR_TEST, and the comprehensions."
    source := "Python/ast_unparse.c:464-478", status := .proven
    prop := ``DictcompRow, thm := some ``dictcompRow_proven
    notes := cScope },
  { id := "pygrammar-unparse-cvis-compare", pyFile := "Python/ast_unparse.c", pyFns := ["append_ast_compare"]
    statement := "append_ast_compare(writer, e, level): left and, for each pair, the operator by the table of the 10 comparisons (cmpTable) between spaces and the comparator, all operands at PR_CMP + 1, in parentheses if level > PR_CMP. Another operator number is the SystemError 'unexpected comparison kind' where it comes, with what is before it written."
    source := "Python/ast_unparse.c:481-542", status := .proven
    prop := ``CompareRow, thm := some ``compareRow_proven
    notes := cScope ++ " Hypothesis: as many operators as comparators, the assert of the function, which validate_expr of Python/ast.c asks for too." },
  { id := "pygrammar-unparse-cvis-call", pyFile := "Python/ast_unparse.c", pyFns := ["append_ast_keyword", "append_ast_call"]
    statement := "append_ast_keyword(writer, kw): the name and '=', or '**' if it is NULL, and the value at PR_TEST. append_ast_call(writer, e): func at PR_ATOM, and in parentheses the args at PR_TEST and then the keywords with ', ' between all of them; a call with one argument that is a generator expression, and no keyword, has only the parentheses of the generator expression."
    source := "Python/ast_unparse.c:545-595", status := .proven
    prop := ``CallRow, thm := some ``callRow_proven
    notes := cScope },
  { id := "pygrammar-unparse-cvis-escape-braces", pyFile := "Python/ast_unparse.c", pyFns := ["escape_braces", "append_fstring_unicode"]
    statement := "escape_braces(orig): every '{' is replaced by '{{', and in that result every '}' by '}}'; an exception of either goes out. append_fstring_unicode(writer, unicode): that text is written, and nothing if there is an exception."
    source := "Python/ast_unparse.c:598-624", status := .proven
    prop := ``EscapeBracesRow, thm := some ``escapeBracesRow_proven
    notes := cScope },
  { id := "pygrammar-unparse-cvis-fstring-element", pyFile := "Python/ast_unparse.c", pyFns := ["append_fstring_element"]
    statement := "append_fstring_element(writer, e, is_format_spec), by the kind of e, with what each function writes unfolded: a Constant is its value with the braces doubled; a JoinedStr is append_joinedstr with the same is_format_spec; a TemplateStr, a FormattedValue and an Interpolation do not depend on it; any other kind is the SystemError 'unknown expression kind inside f-string or t-string' with nothing written."
    source := "Python/ast_unparse.c:627-645", status := .proven
    prop := ``FstringElementRow, thm := some ``fstringElementRow_proven
    notes := cScope },
  { id := "pygrammar-unparse-cvis-ftstring-body", pyFile := "Python/ast_unparse.c", pyFns := ["build_ftstring_body", "append_templatestr"]
    statement := "build_ftstring_body(values, is_format_spec): a new writer is made, append_fstring_element writes each value to it in turn with the same is_format_spec, and its text is the result; if one fails the later ones are not written, the writer is discarded once and the exception goes out. append_templatestr(writer, e): the body with is_format_spec false, before anything is written, and then 't' and append_repr of it."
    source := "Python/ast_unparse.c:650-687", status := .proven
    prop := ``FtstringBodyRow, thm := some ``ftstringBodyRow_proven
    notes := cScope },
  { id := "pygrammar-unparse-cvis-interpolation", pyFile := "Python/ast_unparse.c", pyFns := ["append_interpolation_str", "append_interpolation_value", "append_interpolation_conversion", "append_interpolation_format_spec", "append_interpolation", "append_formattedvalue"]
    statement := "append_interpolation_str(writer, str): '{', or '{ ' if str begins with a brace, and str; the result -2 of a search that fails counts as no brace, and its error indicator stays set. append_interpolation_value(writer, e): that with the text a new writer gives for e at PR_TEST + 1. append_interpolation_conversion: nothing for a negative conversion, '!a', '!r' or '!s', and for any other number the SystemError 'unknown f-value conversion kind'. append_interpolation_format_spec: nothing for NULL, else ':' and the spec by append_fstring_element with is_format_spec true. append_interpolation: the str, the conversion, the format spec and '}'; append_formattedvalue the same with the value."
    source := "Python/ast_unparse.c:713-818", status := .proven
    prop := ``InterpolationRow, thm := some ``interpolationRow_proven
    notes := cScope },
  { id := "pygrammar-unparse-cvis-constant", pyFile := "Python/ast_unparse.c", pyFns := ["append_ast_constant"]
    statement := "append_ast_constant(writer, constant): for an exact tuple its items in parentheses, each by append_ast_constant again, with ', ' between them and a comma after a single one; for anything else, a frozenset and a subclass of tuple too, append_repr, which is unfolded."
    source := "Python/ast_unparse.c:821-839", status := .proven
    prop := ``ConstantRow, thm := some ``constantRow_proven
    notes := cScope },
  { id := "pygrammar-unparse-cvis-attribute", pyFile := "Python/ast_unparse.c", pyFns := ["append_ast_attribute", "append_ast_slice", "append_ast_subscript", "append_ast_starred"]
    statement := "append_ast_attribute(writer, e): the value at PR_ATOM, '.', or ' .' if the value is a Constant with an exact int, and attr. append_ast_slice: lower if there is one, ':', upper if there is one, and ':' and step if there is one, each at PR_TEST. append_ast_subscript: the value at PR_ATOM and in brackets the slice at PR_TUPLE. append_ast_starred: '*' and the value at PR_EXPR."
    source := "Python/ast_unparse.c:842-896", status := .proven
    prop := ``AttributeRow, thm := some ``attributeRow_proven
    notes := cScope ++ " The Python twin has the space for a bool too." },
  { id := "pygrammar-unparse-cvis-yield", pyFile := "Python/ast_unparse.c", pyFns := ["append_ast_yield", "append_ast_yield_from", "append_ast_await", "append_named_expr"]
    statement := "append_ast_yield(writer, e): '(yield)', or '(yield ', the value at PR_TEST and ')'; append_ast_yield_from: '(yield from ', the value at PR_TEST and ')'; both have their parentheses at every level. append_ast_await(writer, e, level): 'await ' and the value at PR_ATOM, in parentheses if level > PR_AWAIT. append_named_expr(writer, e, level): target, ' := ' and value, both at PR_ATOM, in parentheses if level > PR_TUPLE."
    source := "Python/ast_unparse.c:899-937", status := .proven
    prop := ``YieldRow, thm := some ``yieldRow_proven
    notes := cScope ++ " The symbol table refuses yield, await and := directly in an annotation (they pass in a lambda), so the difftest reaches these functions seldom." },
  { id := "pygrammar-unparse-cvis-expr", pyFile := "Python/ast_unparse.c", pyFns := ["append_ast_expr"]
    statement := "append_ast_expr(writer, e, level), for each of the 29 kinds of expression, what is written, down to the calls for the children: the statements about the functions above in one table (SExpr). A Constant that is Ellipsis is '...'; any other has its kind, if that is not NULL, before the constant. A Name is its id. Another kind is the SystemError 'unknown expression kind' with nothing written."
    source := "Python/ast_unparse.c:940-1014", status := .proven
    prop := ``ExprRow, thm := some ``exprRow_proven
    notes := cScope ++ " Hypothesis Paired: a Dict has as many keys as values and a Compare as many operators as comparators." },
  { id := "pygrammar-unparse-cvis-as-unicode", pyFile := "Python/ast_unparse.c", pyFns := ["expr_as_unicode", "_PyAST_ExprAsUnicode"]
    statement := "expr_as_unicode(e, level): the text that append_ast_expr(e, level) writes to a new writer; if it fails the writer is discarded and the exception goes out. _PyAST_ExprAsUnicode(e): that at PR_TEST."
    source := "Python/ast_unparse.c:1017-1035", status := .proven
    prop := ``AsUnicodeRow, thm := some ``asUnicodeRow_proven
    notes := cScope },
  { id := "pygrammar-unparse-c-find-error", pyFile := "Python/ast_unparse.c", pyFns := []
    statement := "append_interpolation_str fails when PyUnicode_Find fails."
    source := "the exception convention of the C API", status := .refuted
    prop := ``FindErrorReported, thm := some ``findErrorReported_refuted
    bug := some "pygrammar-unparse-c-find-error"
    notes := cScope ++ " The result -2 is compared only with 0 (:716), so the text is written and 0 is returned with the exception set: compile() of an annotation with Interpolation(str=None) under the annotations future is a SystemError." } ]

end PyLean.PyGrammar.Unparse.CVis
