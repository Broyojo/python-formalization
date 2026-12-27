import PyLean.Registry
import PyLean.PyGrammar.Unparse.Vis.Wrong

/-! Registry entries for the methods of `Unparser`, Lib/_ast_unparse.py. -/

namespace PyLean.PyGrammar.Unparse.Vis

open PyLean.Registry
open PyLean.JsonMod (PStr)

def NextRow : Prop :=
  NextExact
theorem nextRow_proven : NextRow := nextExact_proven
def InitRow : Prop :=
  InitExact
theorem initRow_proven : InitRow := initExact_proven
def InterleaveRow : Prop :=
  InterleaveExact
theorem interleaveRow_proven : InterleaveRow := interleaveExact_proven
def ItemsViewRow : Prop :=
  ItemsExact
theorem itemsViewRow_proven : ItemsViewRow := itemsExact_proven
def WriteRow : Prop :=
  WriteExact
theorem writeRow_proven : WriteRow := writeExact_proven
def MaybeRow : Prop :=
  MaybeExact
theorem maybeRow_proven : MaybeRow := maybeExact_proven
def FillRow : Prop :=
  FillExact
theorem fillRow_proven : FillRow := fillExact_proven
def BufferedRow : Prop :=
  BufferedExact
theorem bufferedRow_proven : BufferedRow := bufferedExact_proven
def BlockRow : Prop :=
  BlockExact
theorem blockRow_proven : BlockRow := blockExact_proven
def DelimitRow : Prop :=
  DelimitExact
theorem delimitRow_proven : DelimitRow := delimitExact_proven
def GetPrecedenceRow : Prop :=
  GetPrecExact
theorem getPrecedenceRow_proven : GetPrecedenceRow := getPrecExact_proven
def SetPrecedenceRow : Prop :=
  SetPrecExact
theorem setPrecedenceRow_proven : SetPrecedenceRow := setPrecExact_proven
def RequireParensRow : Prop :=
  ParensExact
theorem requireParensRow_proven : RequireParensRow := parensExact_proven
def RawDocstringRow : Prop :=
  ExactlyV Option rawDoc SRawDoc
theorem rawDocstringRow_proven : RawDocstringRow := rawDoc_is
def TypeCommentRow : Prop :=
  ExactlyV (fun _ => Option PStr) typeComment STypeComment
theorem typeCommentRow_proven : TypeCommentRow := typeComment_is
def TraverseRow : Prop :=
  Exactly traverse STraverse
theorem traverseRow_proven : TraverseRow := traverse_is
def VisitRow : Prop :=
  ExactlyV (fun _ => PStr) visit SVisit
theorem visitRow_proven : VisitRow := visit_is
def DocstringBodyRow : Prop :=
  Exactly docBody SDocBody
theorem docstringBodyRow_proven : DocstringBodyRow := docBody_is
def ModuleRow : Prop :=
  Exactly vModule SModule
theorem moduleRow_proven : ModuleRow := module_is
def InteractiveRow : Prop :=
  Exactly vInteractive SInteractive
theorem interactiveRow_proven : InteractiveRow := interactive_is
def FunctionTypeRow : Prop :=
  Exactly vFunctionType SFunctionType
theorem functionTypeRow_proven : FunctionTypeRow := functionType_is
def ExprRow : Prop :=
  Exactly vExpr SExpr
theorem exprRow_proven : ExprRow := expr_is
def NamedExprRow : Prop :=
  Exactly vNamedExpr SNamedExpr
theorem namedExprRow_proven : NamedExprRow := namedExpr_is
def ImportRow : Prop :=
  (Exactly vImport SImport) ∧
  (Exactly vImportFrom SImportFrom)
theorem importRow_proven : ImportRow := ⟨import_is, importFrom_is⟩
def AssignRow : Prop :=
  Exactly vAssign SAssign
theorem assignRow_proven : AssignRow := assign_is
def AugassignRow : Prop :=
  Exactly vAugAssign SAugAssign
theorem augassignRow_proven : AugassignRow := augAssign_is
def AnnassignRow : Prop :=
  Exactly vAnnAssign SAnnAssign
theorem annassignRow_proven : AnnassignRow := annAssign_is
def ReturnRow : Prop :=
  Exactly vReturn SReturn
theorem returnRow_proven : ReturnRow := return_is
def OneWordRow : Prop :=
  (Exactly vPass SPass) ∧
  (Exactly vBreak SBreak) ∧
  (Exactly vContinue SContinue) ∧
  (Exactly vEllipsis SEllipsis)
theorem oneWordRow_proven : OneWordRow := ⟨pass_is, break_is, continue_is, ellipsis_is⟩
def DeleteRow : Prop :=
  Exactly vDelete SDelete
theorem deleteRow_proven : DeleteRow := delete_is
def AssertRow : Prop :=
  Exactly vAssert SAssert
theorem assertRow_proven : AssertRow := assert_is
def GlobalRow : Prop :=
  (Exactly vGlobal SGlobal) ∧
  (Exactly vNonlocal SNonlocal)
theorem globalRow_proven : GlobalRow := ⟨global_is, nonlocal_is⟩
def AwaitRow : Prop :=
  (Exactly vAwait SAwait) ∧
  (Exactly vYield SYield) ∧
  (Exactly vYieldFrom SYieldFrom)
theorem awaitRow_proven : AwaitRow := ⟨await_is, yield_is, yieldFrom_is⟩
def RaiseRow : Prop :=
  Exactly vRaise SRaise
theorem raiseRow_proven : RaiseRow := raise_is
def TryRow : Prop :=
  (Exactly doTry SDoTry) ∧
  (Exactly vTry STry) ∧
  (Exactly vTryStar STryStar)
theorem tryRow_proven : TryRow := ⟨doTry_is, try_is, tryStar_is⟩
def ExceptRow : Prop :=
  Exactly vExceptHandler SExceptHandler
theorem exceptRow_proven : ExceptRow := exceptHandler_is
def ClassdefRow : Prop :=
  Exactly vClassDef SClassDef
theorem classdefRow_proven : ClassdefRow := classDef_is
def FunctionRow : Prop :=
  (∀ t, Exactly (fun W => functionHelper W t) (fun W => SFunctionHelper W t)) ∧
  (Exactly vFunctionDef (fun W => SFunctionHelper W "def")) ∧
  (Exactly vAsyncFunctionDef (fun W => SFunctionHelper W "async def"))
theorem functionRow_proven : FunctionRow := ⟨functionHelper_is, functionHelper_is _, functionHelper_is _⟩
def TypeParamsRow : Prop :=
  (Exactly typeParams STypeParams) ∧
  (Exactly vTypeVar STypeVar) ∧
  (Exactly vTypeVarTuple STypeVarTuple) ∧
  (Exactly vParamSpec SParamSpec) ∧
  (Exactly vTypeAlias STypeAlias)
theorem typeParamsRow_proven : TypeParamsRow := ⟨typeParams_is, typeVar_is, typeVarTuple_is, paramSpec_is, typeAlias_is⟩
def ForRow : Prop :=
  (∀ t, Exactly (fun W => forHelper W t) (fun W => SForHelper W t)) ∧
  (Exactly vFor (fun W => SForHelper W "for ")) ∧
  (Exactly vAsyncFor (fun W => SForHelper W "async for "))
theorem forRow_proven : ForRow := ⟨forHelper_is, forHelper_is _, forHelper_is _⟩
def IfRow : Prop :=
  Exactly vIf SIf
theorem ifRow_proven : IfRow := if_is
def WhileRow : Prop :=
  Exactly vWhile SWhile
theorem whileRow_proven : WhileRow := while_is
def WithRow : Prop :=
  (Exactly vWith SWith) ∧
  (Exactly vAsyncWith SAsyncWith) ∧
  (Exactly vWithitem SWithitem)
theorem withRow_proven : WithRow := ⟨with_is, asyncWith_is, withitem_is⟩
def StrLiteralRow : Prop :=
  (LiteralExact) ∧
  (WriteStrExact)
theorem strLiteralRow_proven : StrLiteralRow := ⟨literal_exact, writeStr_exact⟩
def FtstringRow : Prop :=
  FtExact
theorem ftstringRow_proven : FtstringRow := ft_exact
def WriteFtstringRow : Prop :=
  (∀ t, Exactly (fun W => writeFt W t) (fun W => SWriteFt W t)) ∧
  (Exactly vJoinedStr SJoinedStr) ∧
  (Exactly vTemplateStr STemplateStr)
theorem writeFtstringRow_proven : WriteFtstringRow := ⟨writeFt_is, joinedStr_is, templateStr_is⟩
def InterpolationRow : Prop :=
  (ExactlyV (fun _ => PStr) unparseValue SUnparseValue) ∧
  (∀ b, Exactly (fun W => writeInterpolation W b) (fun W => SInterpolation W b)) ∧
  (Exactly vFormattedValue SFormattedValue) ∧
  (Exactly vInterpolation SInterp)
theorem interpolationRow_proven : InterpolationRow := ⟨unparseValue_is, writeInterpolation_is, formattedValue_is, interp_is⟩
def NameRow : Prop :=
  (Exactly vName SName) ∧
  (Exactly vArg SArg) ∧
  (Exactly vAlias SAlias)
theorem nameRow_proven : NameRow := ⟨name_is, arg_is, alias_is⟩
def WriteDocstringRow : Prop :=
  Exactly writeDocstring SDocstring
theorem writeDocstringRow_proven : WriteDocstringRow := writeDocstring_is
def ConstantRow : Prop :=
  (Exactly vConstant SConstant) ∧
  (Exactly vMatchSingleton SMatchSingleton)
theorem constantRow_proven : ConstantRow := ⟨constant_is, matchSingleton_is⟩
def DisplaysRow : Prop :=
  (Exactly vList SList) ∧
  (Exactly vSet SSet) ∧
  (Exactly vMatchSequence SMatchSequence)
theorem displaysRow_proven : DisplaysRow := ⟨list_is, set_is, matchSequence_is⟩
def ComprehensionsRow : Prop :=
  (Exactly vListComp SListComp) ∧
  (Exactly vGeneratorExp SGeneratorExp) ∧
  (Exactly vSetComp SSetComp) ∧
  (Exactly vDictComp SDictComp) ∧
  (Exactly vComprehension SComprehension)
theorem comprehensionsRow_proven : ComprehensionsRow := ⟨listComp_is, generatorExp_is, setComp_is, dictComp_is, comprehension_is⟩
def IfexpRow : Prop :=
  Exactly vIfExp SIfExp
theorem ifexpRow_proven : IfexpRow := ifExp_is
def DictRow : Prop :=
  Exactly vDict SDict
theorem dictRow_proven : DictRow := dict_is
def TupleRow : Prop :=
  Exactly vTuple STuple
theorem tupleRow_proven : TupleRow := tuple_is
def UnaryopRow : Prop :=
  Exactly vUnaryOp SUnaryOp
theorem unaryopRow_proven : UnaryopRow := unaryOp_is
def BinopRow : Prop :=
  Exactly vBinOp SBinOp
theorem binopRow_proven : BinopRow := binOp_is
def CompareRow : Prop :=
  Exactly vCompare SCompare
theorem compareRow_proven : CompareRow := compare_is
def BoolopRow : Prop :=
  Exactly vBoolOp SBoolOp
theorem boolopRow_proven : BoolopRow := boolOp_is
def AttributeRow : Prop :=
  Exactly vAttribute SAttribute
theorem attributeRow_proven : AttributeRow := attribute_is
def CallRow : Prop :=
  (Exactly vCall SCall) ∧
  (Exactly vKeyword SKeyword)
theorem callRow_proven : CallRow := ⟨call_is, keyword_is⟩
def SubscriptRow : Prop :=
  (Exactly vSubscript SSubscript) ∧
  (Exactly vSlice SSlice)
theorem subscriptRow_proven : SubscriptRow := ⟨subscript_is, slice_is⟩
def StarredRow : Prop :=
  Exactly vStarred SStarred
theorem starredRow_proven : StarredRow := starred_is
def MatchRow : Prop :=
  (Exactly vMatch SMatch) ∧
  (Exactly vMatchCase SMatchCase)
theorem matchRow_proven : MatchRow := ⟨match_is, matchCase_is⟩
def ArgumentsRow : Prop :=
  Exactly vArguments SArguments
theorem argumentsRow_proven : ArgumentsRow := arguments_is
def LambdaRow : Prop :=
  Exactly vLambda SLambda
theorem lambdaRow_proven : LambdaRow := lambda_is
def MatchValueRow : Prop :=
  (Exactly vMatchValue SMatchValue) ∧
  (Exactly vMatchStar SMatchStar)
theorem matchValueRow_proven : MatchValueRow := ⟨matchValue_is, matchStar_is⟩
def MatchMappingRow : Prop :=
  Exactly vMatchMapping SMatchMapping
theorem matchMappingRow_proven : MatchMappingRow := matchMapping_is
def MatchClassRow : Prop :=
  Exactly vMatchClass SMatchClass
theorem matchClassRow_proven : MatchClassRow := matchClass_is
def MatchAsRow : Prop :=
  (Exactly vMatchAs SMatchAs) ∧
  (Exactly vMatchOr SMatchOr)
theorem matchAsRow_proven : MatchAsRow := ⟨matchAs_is, matchOr_is⟩

def visScope : String := "Unparse/Vis/. A node is any object: every attribute read, truth test, isinstance, iteration and dict operation on it is any function of the state, which can raise anything, change anything and answer differently the next time, so missing and odd fields are inside; self.traverse of a child is one too. The outcome is followed step by step and is the only one the statement allows (Exactly); an exception of any step goes out with what was written and stored before it. A new line is self.fill's, and if there is one, if it has one, is the truth test of the source. Limits: self is an Unparser with the methods of the class; an iterator gives itself for iter(), which the for loop of interleave calls on it once more; a str + an object and a str * an object give a str (no __radd__ or __rmul__ with another result); reading node.lineno does not replace _type_ignores, and nodes that a nested unparser visits do not change the outer one; the recursion limit, MemoryError, __context__, and iterations of more than World.fuel items are left open. Difftest difftest/pygrammar_unparse_vis.py: parsed and mutated trees, the text or the exception and all the attributes left; its nodes have plain attributes, so fields that run code, odd iterators and subclasses of str are in the statement but not tested, and a case that needs the repr of a node is left out."

def visEntries : List Entry := [
  { id := "pygrammar-unparse-vis-next", pyFile := "Lib/_ast_unparse.py", pyFns := ["_Precedence.next"]
    statement := "next() of a member of _Precedence, NAMED_EXPR (1) to ATOM (18): the member with one more, and ATOM for ATOM, whose ValueError is caught."
    source := "Lib/_ast_unparse.py:38-42", status := .proven
    prop := ``NextRow, thm := some ``nextRow_proven
    notes := visScope ++ " Wrong function refuted: one more for ATOM too." },
  { id := "pygrammar-unparse-vis-init", pyFile := "Lib/_ast_unparse.py", pyFns := ["Unparser.__init__"]
    statement := "__init__(), whatever attributes there were: _source is a new empty list (the old one is left as it was), _precedences and _type_ignores are empty, _indent is 0, _in_try_star and _in_interactive are False."
    source := "Lib/_ast_unparse.py:54-60", status := .proven
    prop := ``InitRow, thm := some ``initRow_proven
    notes := visScope },
  { id := "pygrammar-unparse-vis-interleave", pyFile := "Lib/_ast_unparse.py", pyFns := ["Unparser.interleave"]
    statement := "interleave(inter, f, seq), for any inter and f and any seq whose iterator gives itself for iter(): iter(seq); then f on the first item, and for each later one inter() and then f on it. Nothing is called for no items. A StopIteration that f raises for the first item ends the call quietly with the other items unread; one of a later f or of inter goes out, as every other exception does."
    source := "Lib/_ast_unparse.py:62-72", status := .proven
    prop := ``InterleaveRow, thm := some ``interleaveRow_proven
    notes := visScope },
  { id := "pygrammar-unparse-vis-items-view", pyFile := "Lib/_ast_unparse.py", pyFns := ["Unparser.items_view"]
    statement := "items_view(traverser, items), for any traverser and items: if len(items) is 1, traverser(items[0]) and a comma, without iter; else interleave with ', '."
    source := "Lib/_ast_unparse.py:74-82", status := .proven
    prop := ``ItemsViewRow, thm := some ``itemsViewRow_proven
    notes := visScope },
  { id := "pygrammar-unparse-vis-write", pyFile := "Lib/_ast_unparse.py", pyFns := ["Unparser.write"]
    statement := "write(*text): the parts come after those of self._source, in order; no other list and no other attribute changes."
    source := "Lib/_ast_unparse.py:104-106", status := .proven
    prop := ``WriteRow, thm := some ``writeRow_proven
    notes := visScope ++ " Hypothesis: self._source is one of the lists there are, an invariant of the state." },
  { id := "pygrammar-unparse-vis-maybe", pyFile := "Lib/_ast_unparse.py", pyFns := ["Unparser.maybe_newline", "Unparser.maybe_semicolon"]
    statement := "maybe_newline() writes one part, a newline, if self._source has any part, and nothing if it has none; maybe_semicolon() does the same with '; '. A part that is the empty text counts."
    source := "Lib/_ast_unparse.py:84-92", status := .proven
    prop := ``MaybeRow, thm := some ``maybeRow_proven
    notes := visScope },
  { id := "pygrammar-unparse-vis-fill", pyFile := "Lib/_ast_unparse.py", pyFns := ["Unparser.fill"]
    statement := "fill(text, allow_semicolon=...), for every text and state: in the interactive mode, at indentation 0 and with allow_semicolon, '; ' if the source has a part, and then text; else a newline if the source has a part, and then one part, four spaces for each level (none for a negative one) followed by text."
    source := "Lib/_ast_unparse.py:94-102", status := .proven
    prop := ``FillRow, thm := some ``fillRow_proven
    notes := visScope },
  { id := "pygrammar-unparse-vis-buffered", pyFile := "Lib/_ast_unparse.py", pyFns := ["Unparser.buffered"]
    statement := "with self.buffered() as b: body, for any body: body writes to a new list, which is b, and afterwards self._source is the list it was. If body raises, the exception goes out and self._source stays the new list."
    source := "Lib/_ast_unparse.py:109-116", status := .proven
    prop := ``BufferedRow, thm := some ``bufferedRow_proven
    notes := visScope ++ " Without a buffer argument, as every caller calls it." },
  { id := "pygrammar-unparse-vis-block", pyFile := "Lib/_ast_unparse.py", pyFns := ["Unparser.block"]
    statement := "with self.block(extra=extra): body, for any body: ':' and, if extra is not None or empty, extra as a part of its own; the body with _indent one more; and _indent one less after it. If the body raises, the exception goes out and _indent stays."
    source := "Lib/_ast_unparse.py:119-130", status := .proven
    prop := ``BlockRow, thm := some ``blockRow_proven
    notes := visScope },
  { id := "pygrammar-unparse-vis-delimit", pyFile := "Lib/_ast_unparse.py", pyFns := ["Unparser.delimit", "Unparser.delimit_if"]
    statement := "with self.delimit(start, end): body writes start, runs the body and writes end; if the body raises, end is not written. delimit_if does that if the condition is true, and else it is the body alone; an exception of the truth test of the condition is not stated here (visit_ClassDef, whose condition is an object, has it)."
    source := "Lib/_ast_unparse.py:133-145", status := .proven
    prop := ``DelimitRow, thm := some ``delimitRow_proven
    notes := visScope },
  { id := "pygrammar-unparse-vis-get-precedence", pyFile := "Lib/_ast_unparse.py", pyFns := ["Unparser.get_precedence"]
    statement := "get_precedence(node): the entry of node in _precedences, by its hash and ==, or TEST if it has none; an exception of the lookup, for an unhashable node, goes out."
    source := "Lib/_ast_unparse.py:151-152", status := .proven
    prop := ``GetPrecedenceRow, thm := some ``getPrecedenceRow_proven
    notes := visScope },
  { id := "pygrammar-unparse-vis-set-precedence", pyFile := "Lib/_ast_unparse.py", pyFns := ["Unparser.set_precedence"]
    statement := "set_precedence(p, *nodes): the entry of each node in _precedences becomes p, one after the other; an exception of a store goes out and keeps the entries before it."
    source := "Lib/_ast_unparse.py:154-156", status := .proven
    prop := ``SetPrecedenceRow, thm := some ``setPrecedenceRow_proven
    notes := visScope },
  { id := "pygrammar-unparse-vis-require-parens", pyFile := "Lib/_ast_unparse.py", pyFns := ["Unparser.require_parens"]
    statement := "with self.require_parens(p, node): body looks up get_precedence(node) first and once; if it is above p, '(' comes before the body and ')' after it, and if it is p or less the body is alone."
    source := "Lib/_ast_unparse.py:147-149", status := .proven
    prop := ``RequireParensRow, thm := some ``requireParensRow_proven
    notes := visScope },
  { id := "pygrammar-unparse-vis-raw-docstring", pyFile := "Lib/_ast_unparse.py", pyFns := ["Unparser.get_raw_docstring"]
    statement := "get_raw_docstring(node), for any node: None unless node is an AsyncFunctionDef, FunctionDef, ClassDef or Module with len(node.body) at least 1, node.body[0] is an Expr, and its value is a Constant whose value is a str; then that Constant. Each attribute is read where the source reads it, node.body twice."
    source := "Lib/_ast_unparse.py:158-172", status := .proven
    prop := ``RawDocstringRow, thm := some ``rawDocstringRow_proven
    notes := visScope },
  { id := "pygrammar-unparse-vis-type-comment", pyFile := "Lib/_ast_unparse.py", pyFns := ["Unparser.get_type_comment"]
    statement := "get_type_comment(node): ' # type: ' and the comment, which is the entry of node.lineno in _type_ignores if that is there and not empty, and else node.type_comment; None if that is None. An empty type_comment gives ' # type: '."
    source := "Lib/_ast_unparse.py:174-177", status := .proven
    prop := ``TypeCommentRow, thm := some ``typeCommentRow_proven
    notes := visScope },
  { id := "pygrammar-unparse-vis-traverse", pyFile := "Lib/_ast_unparse.py", pyFns := ["Unparser.traverse"]
    statement := "traverse(node): for a list, subclasses included, self.traverse(item) for each item in turn; for anything else NodeVisitor.visit(node), and nothing more."
    source := "Lib/_ast_unparse.py:179-184", status := .proven
    prop := ``TraverseRow, thm := some ``traverseRow_proven
    notes := visScope },
  { id := "pygrammar-unparse-vis-visit", pyFile := "Lib/_ast_unparse.py", pyFns := ["Unparser.visit"]
    statement := "visit(node): self._source is a new empty list, whatever was in the old one, then self.traverse(node) runs, and ''.join of the source as it is then is the value; an exception of either goes out."
    source := "Lib/_ast_unparse.py:189-194", status := .proven
    prop := ``VisitRow, thm := some ``visitRow_proven
    notes := visScope },
  { id := "pygrammar-unparse-vis-docstring-body", pyFile := "Lib/_ast_unparse.py", pyFns := ["Unparser._write_docstring_and_traverse_body"]
    statement := "_write_docstring_and_traverse_body(node): with a docstring (get_raw_docstring), which is written by _write_docstring, self.traverse(node.body[1:]); without one self.traverse(node.body)."
    source := "Lib/_ast_unparse.py:196-201", status := .proven
    prop := ``DocstringBodyRow, thm := some ``docstringBodyRow_proven
    notes := visScope ++ " The docstring node that get_raw_docstring gives is tested for truth, as in the source." },
  { id := "pygrammar-unparse-vis-module", pyFile := "Lib/_ast_unparse.py", pyFns := ["Unparser.visit_Module"]
    statement := "visit_Module(node): _type_ignores maps the lineno of each of node.type_ignores to 'ignore' and its tag, a later one in place of an earlier; then the docstring and the body; and then _type_ignores is empty, after an exception of the body too."
    source := "Lib/_ast_unparse.py:203-211", status := .proven
    prop := ``ModuleRow, thm := some ``moduleRow_proven
    notes := visScope },
  { id := "pygrammar-unparse-vis-interactive", pyFile := "Lib/_ast_unparse.py", pyFns := ["Unparser.visit_Interactive"]
    statement := "visit_Interactive(node): the docstring and the body run with _in_interactive True, and it is False afterwards, after an exception too."
    source := "Lib/_ast_unparse.py:213-218", status := .proven
    prop := ``InteractiveRow, thm := some ``interactiveRow_proven
    notes := visScope },
  { id := "pygrammar-unparse-vis-function-type", pyFile := "Lib/_ast_unparse.py", pyFns := ["Unparser.visit_FunctionType"]
    statement := "visit_FunctionType(node): '(', the argtypes with ', ' between them, ')', ' -> ' and the returns."
    source := "Lib/_ast_unparse.py:220-227", status := .proven
    prop := ``FunctionTypeRow, thm := some ``functionTypeRow_proven
    notes := visScope },
  { id := "pygrammar-unparse-vis-expr", pyFile := "Lib/_ast_unparse.py", pyFns := ["Unparser.visit_Expr"]
    statement := "visit_Expr(node): a new line, and node.value at the precedence YIELD, so that a yield has no parentheses."
    source := "Lib/_ast_unparse.py:229-232", status := .proven
    prop := ``ExprRow, thm := some ``exprRow_proven
    notes := visScope },
  { id := "pygrammar-unparse-vis-named-expr", pyFile := "Lib/_ast_unparse.py", pyFns := ["Unparser.visit_NamedExpr"]
    statement := "visit_NamedExpr(node): target, ' := ' and value, both at ATOM and set before either is written, in parentheses above NAMED_EXPR."
    source := "Lib/_ast_unparse.py:234-239", status := .proven
    prop := ``NamedExprRow, thm := some ``namedExprRow_proven
    notes := visScope },
  { id := "pygrammar-unparse-vis-import", pyFile := "Lib/_ast_unparse.py", pyFns := ["Unparser.visit_Import", "Unparser.visit_ImportFrom"]
    statement := "visit_Import(node): a new line with 'import ', or 'lazy import ' if is_lazy is true, and the names with ', ' between them. visit_ImportFrom(node): 'from ' or 'lazy from ', a dot for each level (none for None), the module if it is there and not empty, ' import ' and the names."
    source := "Lib/_ast_unparse.py:241-251", status := .proven
    prop := ``ImportRow, thm := some ``importRow_proven
    notes := visScope ++ " Wrong function refuted: 'import ' for a lazy one." },
  { id := "pygrammar-unparse-vis-assign", pyFile := "Lib/_ast_unparse.py", pyFns := ["Unparser.visit_Assign"]
    statement := "visit_Assign(node): a new line; each target at the precedence TUPLE, so without parentheses, and ' = ' after it; the value at the precedence it has; and the type comment, if there is one."
    source := "Lib/_ast_unparse.py:253-261", status := .proven
    prop := ``AssignRow, thm := some ``assignRow_proven
    notes := visScope ++ " Wrong function refuted: the targets at the precedence they have." },
  { id := "pygrammar-unparse-vis-augassign", pyFile := "Lib/_ast_unparse.py", pyFns := ["Unparser.visit_AugAssign"]
    statement := "visit_AugAssign(node): a new line, the target, one part ' op= ' with the operator of the class of node.op, and the value. A class that is no binary operator is a KeyError, with the target written."
    source := "Lib/_ast_unparse.py:263-267", status := .proven
    prop := ``AugassignRow, thm := some ``augassignRow_proven
    notes := visScope },
  { id := "pygrammar-unparse-vis-annassign", pyFile := "Lib/_ast_unparse.py", pyFns := ["Unparser.visit_AnnAssign"]
    statement := "visit_AnnAssign(node): a new line; the target, in parentheses if simple is false and the target is a Name; ': ' and the annotation; ' = ' and the value if there is one."
    source := "Lib/_ast_unparse.py:269-277", status := .proven
    prop := ``AnnassignRow, thm := some ``annassignRow_proven
    notes := visScope },
  { id := "pygrammar-unparse-vis-return", pyFile := "Lib/_ast_unparse.py", pyFns := ["Unparser.visit_Return"]
    statement := "visit_Return(node): a new line with 'return', and a space and the value if there is one."
    source := "Lib/_ast_unparse.py:279-283", status := .proven
    prop := ``ReturnRow, thm := some ``returnRow_proven
    notes := visScope ++ " Wrong function refuted: the space without a value." },
  { id := "pygrammar-unparse-vis-one-word", pyFile := "Lib/_ast_unparse.py", pyFns := ["Unparser.visit_Pass", "Unparser.visit_Break", "Unparser.visit_Continue", "Unparser.visit_Ellipsis"]
    statement := "visit_Pass, visit_Break and visit_Continue: a new line with 'pass', 'break' or 'continue', or after '; ' in the interactive mode at indentation 0. visit_Ellipsis: '...' where it is. None of them reads the node."
    source := "Lib/_ast_unparse.py:285-292,972-973", status := .proven
    prop := ``OneWordRow, thm := some ``oneWordRow_proven
    notes := visScope },
  { id := "pygrammar-unparse-vis-delete", pyFile := "Lib/_ast_unparse.py", pyFns := ["Unparser.visit_Delete"]
    statement := "visit_Delete(node): a new line with 'del ' and the targets with ', ' between them."
    source := "Lib/_ast_unparse.py:294-296", status := .proven
    prop := ``DeleteRow, thm := some ``deleteRow_proven
    notes := visScope },
  { id := "pygrammar-unparse-vis-assert", pyFile := "Lib/_ast_unparse.py", pyFns := ["Unparser.visit_Assert"]
    statement := "visit_Assert(node): a new line with 'assert ', the test, and ', ' and the msg if there is one."
    source := "Lib/_ast_unparse.py:298-303", status := .proven
    prop := ``AssertRow, thm := some ``assertRow_proven
    notes := visScope },
  { id := "pygrammar-unparse-vis-global", pyFile := "Lib/_ast_unparse.py", pyFns := ["Unparser.visit_Global", "Unparser.visit_Nonlocal"]
    statement := "visit_Global(node) and visit_Nonlocal(node): a new line with 'global ' or 'nonlocal ' and the names, written as they are, with ', ' between them."
    source := "Lib/_ast_unparse.py:305-311", status := .proven
    prop := ``GlobalRow, thm := some ``globalRow_proven
    notes := visScope },
  { id := "pygrammar-unparse-vis-await", pyFile := "Lib/_ast_unparse.py", pyFns := ["Unparser.visit_Await", "Unparser.visit_Yield", "Unparser.visit_YieldFrom"]
    statement := "visit_Await(node): 'await', and a space and the value at ATOM if there is one, in parentheses above AWAIT. visit_Yield(node): the same with 'yield' and YIELD. visit_YieldFrom(node): 'yield from ' and the value at ATOM, in parentheses above YIELD; without a value the ValueError \"Node can't be used without a value attribute.\", with '(' and 'yield from ' written."
    source := "Lib/_ast_unparse.py:313-335", status := .proven
    prop := ``AwaitRow, thm := some ``awaitRow_proven
    notes := visScope },
  { id := "pygrammar-unparse-vis-raise", pyFile := "Lib/_ast_unparse.py", pyFns := ["Unparser.visit_Raise"]
    statement := "visit_Raise(node): a new line with 'raise'; a space and exc if there is one, and then ' from ' and the cause if there is one. A cause without exc is the ValueError \"Node can't use cause without an exception.\", with 'raise' written."
    source := "Lib/_ast_unparse.py:337-347", status := .proven
    prop := ``RaiseRow, thm := some ``raiseRow_proven
    notes := visScope },
  { id := "pygrammar-unparse-vis-try", pyFile := "Lib/_ast_unparse.py", pyFns := ["Unparser.do_visit_try", "Unparser.visit_Try", "Unparser.visit_TryStar"]
    statement := "do_visit_try(node): 'try' and the body in a block, the handlers in turn, 'else' and 'finally' with their blocks if they have statements, each keyword in a new line in the interactive mode too. visit_Try runs it with _in_try_star False and visit_TryStar with True, and afterwards, after an exception too, the flag is what it was."
    source := "Lib/_ast_unparse.py:349-378", status := .proven
    prop := ``TryRow, thm := some ``tryRow_proven
    notes := visScope },
  { id := "pygrammar-unparse-vis-except", pyFile := "Lib/_ast_unparse.py", pyFns := ["Unparser.visit_ExceptHandler"]
    statement := "visit_ExceptHandler(node): 'except*' if _in_try_star is true and else 'except' in a new line, a space and the type if there is one, ' as ' and the name if there is one, and the body in a block."
    source := "Lib/_ast_unparse.py:380-389", status := .proven
    prop := ``ExceptRow, thm := some ``exceptRow_proven
    notes := visScope ++ " Wrong function refuted: always 'except'." },
  { id := "pygrammar-unparse-vis-classdef", pyFile := "Lib/_ast_unparse.py", pyFns := ["Unparser.visit_ClassDef"]
    statement := "visit_ClassDef(node): an empty line if something is written already, each decorator in a line after '@', 'class ' and the name, the type parameters if the node has the attribute, the bases and then the keywords with ', ' between all of them, in parentheses if there are any, and the docstring and the body in a block."
    source := "Lib/_ast_unparse.py:391-415", status := .proven
    prop := ``ClassdefRow, thm := some ``classdefRow_proven
    notes := visScope },
  { id := "pygrammar-unparse-vis-function", pyFile := "Lib/_ast_unparse.py", pyFns := ["Unparser._function_helper", "Unparser.visit_FunctionDef", "Unparser.visit_AsyncFunctionDef"]
    statement := "_function_helper(node, t): an empty line if something is written already, each decorator in a line after '@', t, a space and the name, the type parameters if the node has the attribute, the args in parentheses, ' -> ' and the returns if there are any, and the docstring and the body in a block with the type comment after the colon. visit_FunctionDef has 'def' for t, visit_AsyncFunctionDef 'async def'."
    source := "Lib/_ast_unparse.py:417-438", status := .proven
    prop := ``FunctionRow, thm := some ``functionRow_proven
    notes := visScope ++ " Wrong function refuted: no returns." },
  { id := "pygrammar-unparse-vis-type-params", pyFile := "Lib/_ast_unparse.py", pyFns := ["Unparser._type_params_helper", "Unparser.visit_TypeVar", "Unparser.visit_TypeVarTuple", "Unparser.visit_ParamSpec", "Unparser.visit_TypeAlias"]
    statement := "_type_params_helper(ps): nothing for None and for no items, and else the items in brackets with ', ' between them. visit_TypeVar: the name, ': ' and the bound if there is one, ' = ' and the default if there is one. visit_TypeVarTuple and visit_ParamSpec: '*' or '**' with the name in one part, and the default likewise. visit_TypeAlias: a new line with 'type ', the name, the type parameters, ' = ' and the value."
    source := "Lib/_ast_unparse.py:440-471", status := .proven
    prop := ``TypeParamsRow, thm := some ``typeParamsRow_proven
    notes := visScope },
  { id := "pygrammar-unparse-vis-for", pyFile := "Lib/_ast_unparse.py", pyFns := ["Unparser._for_helper", "Unparser.visit_For", "Unparser.visit_AsyncFor"]
    statement := "_for_helper(t, node): t in a new line, the target at the precedence TUPLE, ' in ', the iter, the body in a block with the type comment after the colon, and 'else' and its block if orelse has statements. visit_For has 'for ' for t, visit_AsyncFor 'async for '."
    source := "Lib/_ast_unparse.py:473-490", status := .proven
    prop := ``ForRow, thm := some ``forRow_proven
    notes := visScope },
  { id := "pygrammar-unparse-vis-if", pyFile := "Lib/_ast_unparse.py", pyFns := ["Unparser.visit_If"]
    statement := "visit_If(node): 'if ', the test and the body in a block; as long as orelse is exactly one If, 'elif ' with its test and body, and it takes the place of the node; and then 'else' and a block for the orelse of the last one, if that has statements."
    source := "Lib/_ast_unparse.py:492-508", status := .proven
    prop := ``IfRow, thm := some ``ifRow_proven
    notes := visScope ++ " A chain of more than World.fuel elifs is left open. Wrong function refuted: 'else' with the inner if in it." },
  { id := "pygrammar-unparse-vis-while", pyFile := "Lib/_ast_unparse.py", pyFns := ["Unparser.visit_While"]
    statement := "visit_While(node): 'while ' in a new line, the test, the body in a block, and 'else' and its block if orelse has statements."
    source := "Lib/_ast_unparse.py:510-518", status := .proven
    prop := ``WhileRow, thm := some ``whileRow_proven
    notes := visScope },
  { id := "pygrammar-unparse-vis-with", pyFile := "Lib/_ast_unparse.py", pyFns := ["Unparser.visit_With", "Unparser.visit_AsyncWith", "Unparser.visit_withitem"]
    statement := "visit_With(node) and visit_AsyncWith(node): 'with ' or 'async with ' in a new line, the items with ', ' between them, and the body in a block with the type comment after the colon. visit_withitem(node): context_expr, and ' as ' and optional_vars if there are any."
    source := "Lib/_ast_unparse.py:520-530,1073-1077", status := .proven
    prop := ``WithRow, thm := some ``withRow_proven
    notes := visScope },
  { id := "pygrammar-unparse-vis-str-literal", pyFile := "Lib/_ast_unparse.py", pyFns := ["Unparser._str_literal_helper", "Unparser._write_str_avoiding_backslashes"]
    statement := "_str_literal_helper(t, quote_types, escape_special_whitespace), for every str t and every list of the four quotes: with e for t with each backslash and each character that is not printable escaped (newline and tab only if asked), the quotes that can go around e are those that are not in e, and only the triple ones if e has a newline. If there are some, the text is e, the quotes that do not begin with the last character of e come first, in their order, and if there are none of these the last character gets a backslash. If there are none, the text is repr(t) without its quotes, with the first quote of quote_types made of that quote character. At least one quote comes back, and the assert never fails. _write_str_avoiding_backslashes writes one part, the text between the first of the quotes."
    source := "Lib/_ast_unparse.py:532-574", status := .proven
    prop := ``StrLiteralRow, thm := some ``strLiteralRow_proven
    notes := visScope ++ " Hypothesis: the quote types are some of the four, as at both calls." },
  { id := "pygrammar-unparse-vis-ftstring", pyFile := "Lib/_ast_unparse.py", pyFns := ["Unparser._ftstring_helper"]
    statement := "_ftstring_helper(parts), for every list of parts, a text and whether it is constant: one part is written, the text of ftOf between its quote. The quotes narrow from part to part: a constant is escaped and keeps those _str_literal_helper gives, and an expression those that are not in it, if there are any, and only the triple ones if it has a newline. If a constant leaves none of them, all parts are written between ''' with the constants escaped as repr escapes them. An expression with a newline when no triple quote is left is an AssertionError, with nothing written."
    source := "Lib/_ast_unparse.py:576-616", status := .proven
    prop := ``FtstringRow, thm := some ``ftstringRow_proven
    notes := visScope ++ " That AssertionError is python/cpython#164345 (a t-string with both triple quotes in it before an interpolation with a newline), fixed on main after 3.15.2; the model has the 3.15.2 behaviour." },
  { id := "pygrammar-unparse-vis-write-ftstring", pyFile := "Lib/_ast_unparse.py", pyFns := ["Unparser._write_ftstring", "Unparser.visit_JoinedStr", "Unparser.visit_TemplateStr"]
    statement := "_write_ftstring(values, prefix): the prefix, then _write_ftstring_inner(value) for each value into a list of its own, the joined text of which is a part, constant if the value is a Constant, and then _ftstring_helper(parts). visit_JoinedStr has the prefix 'f' and node.values, visit_TemplateStr 't'."
    source := "Lib/_ast_unparse.py:618-633", status := .proven
    prop := ``WriteFtstringRow, thm := some ``writeFtstringRow_proven
    notes := visScope },
  { id := "pygrammar-unparse-vis-interpolation", pyFile := "Lib/_ast_unparse.py", pyFns := ["Unparser._unparse_interpolation_value", "Unparser._write_interpolation", "Unparser.visit_FormattedValue", "Unparser.visit_Interpolation"]
    statement := "_unparse_interpolation_value(inner): the text a new unparser gives for inner at the precedence after TEST; no attribute of self changes. _write_interpolation(node, use_str_attr): '{', that text for node.value, or node.str if use_str_attr, after a space if it begins with '{'; '!' and chr(conversion) if conversion is not -1; ':' and the format spec if there is one; '}'. visit_FormattedValue uses the value, visit_Interpolation node.str unless that is None."
    source := "Lib/_ast_unparse.py:656-682", status := .proven
    prop := ``InterpolationRow, thm := some ``interpolationRow_proven
    notes := visScope },
  { id := "pygrammar-unparse-vis-name", pyFile := "Lib/_ast_unparse.py", pyFns := ["Unparser.visit_Name", "Unparser.visit_arg", "Unparser.visit_alias"]
    statement := "visit_Name(node): node.id as it is. visit_arg(node): node.arg, and ': ' and the annotation if there is one. visit_alias(node): the name, and ' as ' with asname in one part if there is one."
    source := "Lib/_ast_unparse.py:684-685,992-996,1068-1071", status := .proven
    prop := ``NameRow, thm := some ``nameRow_proven
    notes := visScope },
  { id := "pygrammar-unparse-vis-write-docstring", pyFile := "Lib/_ast_unparse.py", pyFns := ["Unparser._write_docstring"]
    statement := "_write_docstring(node): a new line, in the interactive mode too, 'u' if the kind is 'u', and the literal of _str_literal_helper for the value with the two triple quotes as quote_types."
    source := "Lib/_ast_unparse.py:687-691", status := .proven
    prop := ``WriteDocstringRow, thm := some ``writeDocstringRow_proven
    notes := visScope },
  { id := "pygrammar-unparse-vis-constant", pyFile := "Lib/_ast_unparse.py", pyFns := ["Unparser.visit_Constant", "Unparser.visit_MatchSingleton"]
    statement := "visit_Constant(node): for a tuple the constants of its items by _write_constant in parentheses, with ', ' between them and a comma after a single one; '...' for Ellipsis; and else 'u' if the kind is 'u' and _write_constant(node.value). visit_MatchSingleton: _write_constant(node.value). What _write_constant writes is unfolded: repr, and for a float or a complex the replacements for inf and nan."
    source := "Lib/_ast_unparse.py:705-715,1091-1092", status := .proven
    prop := ``ConstantRow, thm := some ``constantRow_proven
    notes := visScope },
  { id := "pygrammar-unparse-vis-displays", pyFile := "Lib/_ast_unparse.py", pyFns := ["Unparser.visit_List", "Unparser.visit_Set", "Unparser.visit_MatchSequence"]
    statement := "visit_List(node): the elts in brackets with ', ' between them. visit_Set(node): the elts in braces, and '{*()}' for no elts. visit_MatchSequence(node): the patterns in brackets."
    source := "Lib/_ast_unparse.py:717-719,775-782,1094-1098", status := .proven
    prop := ``DisplaysRow, thm := some ``displaysRow_proven
    notes := visScope ++ " Wrong function refuted: '{}' for an empty set." },
  { id := "pygrammar-unparse-vis-comprehensions", pyFile := "Lib/_ast_unparse.py", pyFns := ["Unparser.visit_ListComp", "Unparser.visit_GeneratorExp", "Unparser.visit_SetComp", "Unparser.visit_DictComp", "Unparser.visit_comprehension"]
    statement := "visit_ListComp, visit_GeneratorExp and visit_SetComp: elt and the generators in brackets, parentheses or braces. visit_DictComp: in braces key, ': ' and value, or '**' and key without a value (3.15), and the generators. visit_comprehension: ' async for ' or ' for ', the target at TUPLE, ' in ', the iter, and ' if ' and each of the ifs; the iter and the ifs are at the precedence after TEST, set before any of them is written."
    source := "Lib/_ast_unparse.py:721-763", status := .proven
    prop := ``ComprehensionsRow, thm := some ``comprehensionsRow_proven
    notes := visScope ++ " Wrong function refuted: ' for ' for an asynchronous one." },
  { id := "pygrammar-unparse-vis-ifexp", pyFile := "Lib/_ast_unparse.py", pyFns := ["Unparser.visit_IfExp"]
    statement := "visit_IfExp(node): body, ' if ', test, ' else ' and orelse, in parentheses above TEST; body and test at the precedence after TEST, orelse at TEST."
    source := "Lib/_ast_unparse.py:765-773", status := .proven
    prop := ``IfexpRow, thm := some ``ifexpRow_proven
    notes := visScope },
  { id := "pygrammar-unparse-vis-dict", pyFile := "Lib/_ast_unparse.py", pyFns := ["Unparser.visit_Dict"]
    statement := "visit_Dict(node): in braces, with ', ' between them and for as long as there are both keys and values, key, ': ' and value, and for a key that is None '**' and the value at EXPR."
    source := "Lib/_ast_unparse.py:784-804", status := .proven
    prop := ``DictRow, thm := some ``dictRow_proven
    notes := visScope ++ " Wrong function refuted: the value of ** at the precedence it has." },
  { id := "pygrammar-unparse-vis-tuple", pyFile := "Lib/_ast_unparse.py", pyFns := ["Unparser.visit_Tuple"]
    statement := "visit_Tuple(node): the elts by items_view, so a comma after a single one, in parentheses if there are none or the precedence is above TUPLE. The precedence is looked up only if there are some."
    source := "Lib/_ast_unparse.py:806-812", status := .proven
    prop := ``TupleRow, thm := some ``tupleRow_proven
    notes := visScope ++ " Wrong functions refuted: no comma after a single one, no parentheses for the empty one." },
  { id := "pygrammar-unparse-vis-unaryop", pyFile := "Lib/_ast_unparse.py", pyFns := ["Unparser.visit_UnaryOp"]
    statement := "visit_UnaryOp(node), by the class of node.op: '~', '+' or '-' and the operand at FACTOR, in parentheses above FACTOR; 'not', a space and the operand at NOT, in parentheses above NOT; for any other class its KeyError, with nothing written."
    source := "Lib/_ast_unparse.py:822-832", status := .proven
    prop := ``UnaryopRow, thm := some ``unaryopRow_proven
    notes := visScope ++ " Wrong function refuted: no space after not." },
  { id := "pygrammar-unparse-vis-binop", pyFile := "Lib/_ast_unparse.py", pyFns := ["Unparser.visit_BinOp"]
    statement := "visit_BinOp(node), for each of the 13 operator classes: left, the operator between spaces and right, in parentheses above the precedence of the operator; the left operand is at that precedence and the right one at the next, and for ** the other way round. For any other class the KeyError, with nothing written."
    source := "Lib/_ast_unparse.py:867-882", status := .proven
    prop := ``BinopRow, thm := some ``binopRow_proven
    notes := visScope ++ " Wrong functions refuted: both operands at the precedence of the operator, ** like the others." },
  { id := "pygrammar-unparse-vis-compare", pyFile := "Lib/_ast_unparse.py", pyFns := ["Unparser.visit_Compare"]
    statement := "visit_Compare(node): left, and for each pair of ops and comparators, as many as the shorter has, the operator of the class between spaces and the comparator, in parentheses above CMP; left and all the comparators are at EXPR, set before anything of them is written. A class that is no comparison is a KeyError where it comes."
    source := "Lib/_ast_unparse.py:897-903", status := .proven
    prop := ``CompareRow, thm := some ``compareRow_proven
    notes := visScope },
  { id := "pygrammar-unparse-vis-boolop", pyFile := "Lib/_ast_unparse.py", pyFns := ["Unparser.visit_BoolOp"]
    statement := "visit_BoolOp(node): the values with ' and ' or ' or ' between them, in parentheses above AND or OR; the precedence of the values goes up by one from value to value, from the one after the operator, and stays at ATOM."
    source := "Lib/_ast_unparse.py:908-920", status := .proven
    prop := ``BoolopRow, thm := some ``boolopRow_proven
    notes := visScope ++ " Wrong function refuted: every value one above the operator." },
  { id := "pygrammar-unparse-vis-attribute", pyFile := "Lib/_ast_unparse.py", pyFns := ["Unparser.visit_Attribute"]
    statement := "visit_Attribute(node): the value at ATOM, a space if it is a Constant with an int (a bool too), '.' and attr."
    source := "Lib/_ast_unparse.py:922-931", status := .proven
    prop := ``AttributeRow, thm := some ``attributeRow_proven
    notes := visScope ++ " Wrong function refuted: no space." },
  { id := "pygrammar-unparse-vis-call", pyFile := "Lib/_ast_unparse.py", pyFns := ["Unparser.visit_Call", "Unparser.visit_keyword"]
    statement := "visit_Call(node): func at ATOM and in parentheses the args and then the keywords with ', ' between all of them. visit_keyword(node): arg and '=', or '**' if arg is None, and the value."
    source := "Lib/_ast_unparse.py:933-949,1049-1055", status := .proven
    prop := ``CallRow, thm := some ``callRow_proven
    notes := visScope ++ " Wrong function refuted: no comma between the args and the keywords." },
  { id := "pygrammar-unparse-vis-subscript", pyFile := "Lib/_ast_unparse.py", pyFns := ["Unparser.visit_Subscript", "Unparser.visit_Slice"]
    statement := "visit_Subscript(node): the value at ATOM and in brackets the slice; a Tuple with elts goes without parentheses, by items_view. visit_Slice(node): lower if there is one, ':', upper if there is one, and ':' and step if there is one."
    source := "Lib/_ast_unparse.py:951-965,975-983", status := .proven
    prop := ``SubscriptRow, thm := some ``subscriptRow_proven
    notes := visScope ++ " Wrong function refuted: a tuple in parentheses." },
  { id := "pygrammar-unparse-vis-starred", pyFile := "Lib/_ast_unparse.py", pyFns := ["Unparser.visit_Starred"]
    statement := "visit_Starred(node): '*' and the value at EXPR."
    source := "Lib/_ast_unparse.py:967-970", status := .proven
    prop := ``StarredRow, thm := some ``starredRow_proven
    notes := visScope },
  { id := "pygrammar-unparse-vis-match", pyFile := "Lib/_ast_unparse.py", pyFns := ["Unparser.visit_Match", "Unparser.visit_match_case"]
    statement := "visit_Match(node): 'match ' in a new line, the subject and the cases in a block. visit_match_case(node): 'case ' in a new line, the pattern, ' if ' and the guard if there is one, and the body in a block."
    source := "Lib/_ast_unparse.py:985-990,1079-1086", status := .proven
    prop := ``MatchRow, thm := some ``matchRow_proven
    notes := visScope },
  { id := "pygrammar-unparse-vis-arguments", pyFile := "Lib/_ast_unparse.py", pyFns := ["Unparser.visit_arguments"]
    statement := "visit_arguments(node): posonlyargs + args with ', ' between them, each with '=' and its default if that is true, the defaults belonging to the last ones; ', /' after the last of posonlyargs; if there is a vararg or a kwonlyarg, '*' with the name and annotation of the vararg if there is one; each kwonlyarg after ', ' with '=' and its default if that is true; '**' with the name and annotation of the kwarg. ', ' comes before * and ** unless they are first."
    source := "Lib/_ast_unparse.py:998-1047", status := .proven
    prop := ``ArgumentsRow, thm := some ``argumentsRow_proven
    notes := visScope ++ " Wrong functions refuted: no '/', no bare '*'." },
  { id := "pygrammar-unparse-vis-lambda", pyFile := "Lib/_ast_unparse.py", pyFns := ["Unparser.visit_Lambda"]
    statement := "visit_Lambda(node): 'lambda', a space and the arguments if they write any part, ': ' and the body at TEST, in parentheses above TEST. The arguments are written into a list of their own first."
    source := "Lib/_ast_unparse.py:1057-1066", status := .proven
    prop := ``LambdaRow, thm := some ``lambdaRow_proven
    notes := visScope ++ " Wrong function refuted: the space without arguments." },
  { id := "pygrammar-unparse-vis-match-value", pyFile := "Lib/_ast_unparse.py", pyFns := ["Unparser.visit_MatchValue", "Unparser.visit_MatchStar"]
    statement := "visit_MatchValue(node): node.value and nothing else, at the precedence it has. visit_MatchStar(node): '*' and the name in one part, '*_' for None."
    source := "Lib/_ast_unparse.py:1088-1089,1100-1104", status := .proven
    prop := ``MatchValueRow, thm := some ``matchValueRow_proven
    notes := visScope },
  { id := "pygrammar-unparse-vis-match-mapping", pyFile := "Lib/_ast_unparse.py", pyFns := ["Unparser.visit_MatchMapping"]
    statement := "visit_MatchMapping(node): in braces, with ', ' between them, key, ': ' and pattern for each pair, then '**' and rest if that is not None, after ', ' if there are keys. If there are not as many keys as patterns, the ValueError of zip goes out where the shorter one ends."
    source := "Lib/_ast_unparse.py:1106-1124", status := .proven
    prop := ``MatchMappingRow, thm := some ``matchMappingRow_proven
    notes := visScope ++ " Wrong function refuted: no comma before **." },
  { id := "pygrammar-unparse-vis-match-class", pyFile := "Lib/_ast_unparse.py", pyFns := ["Unparser.visit_MatchClass"]
    statement := "visit_MatchClass(node): cls at ATOM and in parentheses the patterns, then name, '=' and pattern for each pair of kwd_attrs and kwd_patterns, with ', ' between all of them. If there are attributes and not as many patterns, the ValueError of zip goes out where the shorter one ends; patterns without attributes are left out."
    source := "Lib/_ast_unparse.py:1126-1147", status := .proven
    prop := ``MatchClassRow, thm := some ``matchClassRow_proven
    notes := visScope },
  { id := "pygrammar-unparse-vis-match-as", pyFile := "Lib/_ast_unparse.py", pyFns := ["Unparser.visit_MatchAs", "Unparser.visit_MatchOr"]
    statement := "visit_MatchAs(node): '_' if the name is None, whatever the pattern; the name if the pattern is None; and else the pattern at BOR and ' as ' with the name, in parentheses above TEST. visit_MatchOr(node): the patterns, all at the precedence after BOR, with ' | ' between them, in parentheses above BOR."
    source := "Lib/_ast_unparse.py:1149-1165", status := .proven
    prop := ``MatchAsRow, thm := some ``matchAsRow_proven
    notes := visScope ++ " Wrong function refuted: no parentheses." } ]

end PyLean.PyGrammar.Unparse.Vis
