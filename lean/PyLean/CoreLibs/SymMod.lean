import PyLean.Registry
import PyLean.CoreLibs.SymMod.Diff
import PyLean.CoreLibs.SymMod.MainWrong

/-! Lib/symtable.py, CPython 3.15.2: the entries. -/

namespace PyLean.CoreLibs.SymMod
open PyLean.Registry

def SymbolAll : Prop := SymLaw @symInit {} ∧ SymDefault @symInit ∧ ScopeLaw getScope
theorem symbolAll_proven : SymbolAll := ⟨sym_law, symDefault, getScope_eq⟩
def SymbolWrong : Prop := ¬SymLaw @symInit wSy1 ∧ ¬SymLaw @symInit wSy2 ∧ ¬SymLaw @symInit wSy3 ∧ ¬SymLaw @symInit wSy4 ∧ ¬SymLaw @symInit wSy5 ∧ ¬SymLaw @symInit wSy6 ∧ ¬SymLaw @symInit wSy7 ∧ ¬SymLaw @symInit wSy8 ∧
  ¬SymLaw @symInit wSy9 ∧ ¬SymLaw @symInit wSy10 ∧ ¬SymLaw @symInit wSy11 ∧ ¬SymLaw @symInit wSy12 ∧ ¬SymLaw @wSy13 {} ∧ ¬SymLaw @wSy14 {} ∧ ¬SymLaw @symInit wSy15 ∧ ¬SymLaw @symInit wSy16 ∧ ¬SymLaw @symInit wSy17 ∧
  ¬SymLaw @symInit wSy18 ∧ ¬SymLaw @symInit wSy19 ∧ ¬ScopeLaw wGe1
theorem symbolWrong_proven : SymbolWrong := ⟨wSy1_no, wSy2_no, wSy3_no, wSy4_no, wSy5_no, wSy6_no, wSy7_no, wSy8_no, wSy9_no, wSy10_no, wSy11_no, wSy12_no, wSy13_no, wSy14_no, wSy15_no, wSy16_no, wSy17_no, wSy18_no, wSy19_no, wGe1_no⟩
def TableAll : Prop := TabLaw {}
theorem tableAll_proven : TableAll := tab_law
def TableWrong : Prop := ¬TabLaw wTa1 ∧ ¬TabLaw wTa2 ∧ ¬TabLaw wTa3 ∧ ¬TabLaw wTa4 ∧ ¬TabLaw wTa5 ∧ ¬TabLaw wTa6 ∧ ¬TabLaw wTa7 ∧ ¬TabLaw wTa8 ∧ ¬TabLaw wTa9
theorem tableWrong_proven : TableWrong := ⟨wTa1_no, wTa2_no, wTa3_no, wTa4_no, wTa5_no, wTa6_no, wTa7_no, wTa8_no, wTa9_no⟩
def FunctionAll : Prop := MatchLaw @identsMatching ∧ ParamsLaw @getParameters ∧ LocalsLaw @getLocals ∧ GlobalsLaw @getGlobals ∧ NonlocalsLaw @getNonlocals ∧ FreesLaw @getFrees ∧ CellsLaw @getCells
theorem functionAll_proven : FunctionAll := ⟨match_law, params_law, locals_law, globals_law, nonlocals_law, frees_law, cells_law⟩
def FunctionWrong : Prop := ¬MatchLaw @wIm1 ∧ ¬ParamsLaw @wQu1 ∧ ¬ParamsLaw @wQu2 ∧ ¬LocalsLaw @wQu3 ∧ ¬GlobalsLaw @wQu4 ∧ ¬NonlocalsLaw @wQu5 ∧ ¬FreesLaw @wQu6 ∧ ¬CellsLaw @wQu7 ∧ ¬LocalsLaw @wQu8
theorem functionWrong_proven : FunctionWrong := ⟨wIm1_no, wQu1_no, wQu2_no, wQu3_no, wQu4_no, wQu5_no, wQu6_no, wQu7_no, wQu8_no⟩
def MethodsAll : Prop := MethodsLaw @getMethods
theorem methodsAll_proven : MethodsAll := methods_law
def MethodsWrong : Prop := ¬MethodsLaw @wMe1 ∧ ¬MethodsLaw @wMe2 ∧ ¬MethodsLaw @wMe3 ∧ ¬MethodsLaw @wMe4 ∧ ¬MethodsLaw @wMe5 ∧ ¬MethodsLaw @wMe6
theorem methodsWrong_proven : MethodsWrong := ⟨wMe1_no, wMe2_no, wMe3_no, wMe4_no, wMe5_no, wMe6_no⟩
def MemoAll : Prop := FactoryLaw @factoryInit ∧ NewLaw @new ∧ MakeLaw @make ∧ KidsLaw @getChildren ∧ ChildrenAre @getChildren ∧ CheckLaw @checkChildren ∧ SymtableLaw (fun N c a f b d s => symtable N c a f b d s) ∧ SymtableDefaultLaw (fun N c a f b s => symtable N c a f b (s := s))
theorem memoAll_proven : MemoAll := ⟨factory_law, new_law, make_law, kids_law, childrenAre, check_law, symtable_law, symtable_default_law⟩
def MemoWrong : Prop := ¬FactoryLaw @wFa1 ∧ ¬FactoryLaw @wFa2 ∧ ¬NewLaw @wNe1 ∧ ¬NewLaw @wNe2 ∧ ¬MakeLaw @wMk1 ∧ ¬MakeLaw @wMk2 ∧ ¬MakeLaw @wMk3 ∧ ¬MakeLaw @wMk4 ∧ ¬MakeLaw @wMk5 ∧ ¬KidsLaw @wKi1 ∧ ¬KidsLaw @wKi2 ∧ ¬ChildrenAre @wCa1 ∧
  ¬CheckLaw @wCh1 ∧ ¬CheckLaw @wCh2 ∧ ¬SymtableLaw (fun N c a f b d s => wSt1 N c a f b d s) ∧ ¬SymtableLaw (fun N c a f b d s => wSt2 N c a f b d s) ∧ ¬SymtableDefaultLaw @wSt3 ∧ ¬SymtableDefaultLaw @wSt4
theorem memoWrong_proven : MemoWrong := ⟨wFa1_no, wFa2_no, wNe1_no, wNe2_no, wMk1_no, wMk2_no, wMk3_no, wMk4_no, wMk5_no, wKi1_no, wKi2_no, wCa1_no, wCh1_no, wCh2_no, wSt1_no, wSt2_no, wSt3_no, wSt4_no⟩
def LookupAll : Prop := LookupLaw @lookup ∧ SymbolsLaw @getSymbols
theorem lookupAll_proven : LookupAll := ⟨lookup_law, symbols_law⟩
def LookupWrong : Prop := ¬LookupLaw @wLo1 ∧ ¬LookupLaw @wLo2 ∧ ¬LookupLaw @wLo3 ∧ ¬LookupLaw @wLo4 ∧ ¬SymbolsLaw @wGs1 ∧ ¬SymbolsLaw @wGs2
theorem lookupWrong_proven : LookupWrong := ⟨wLo1_no, wLo2_no, wLo3_no, wLo4_no, wGs1_no, wGs2_no⟩
def MainAll : Prop := MainLaw @main
theorem mainAll_proven : MainAll := main_law
def MainWrong : Prop := ¬MainLaw @wMn1 ∧ ¬MainLaw @wMn2 ∧ ¬MainLaw @wMn3 ∧ ¬MainLaw @wMn4 ∧ ¬MainLaw @wMn5 ∧ ¬MainLaw @wMn6 ∧ ¬MainLaw @wMn7 ∧ ¬MainLaw @wMn8 ∧ ¬MainLaw @wMn9
theorem mainWrong_proven : MainWrong := ⟨wMn1_no, wMn2_no, wMn3_no, wMn4_no, wMn5_no, wMn6_no, wMn7_no, wMn8_no, wMn9_no⟩

def test : String := "Direct test: difftest/corelibs_symtable.py --cases 20000, seeds 1 to 4: the real functions, on tables of the real compiler and on objects with the same attributes and any flags, types and children; answers, objects by identity, their state afterwards and the log of calls compared."
def input : String := "The compiler's table is the input: name, type, id, lineno, nested, symbols (names with flags that are not negative) and children; its attributes do not raise."

def entries : List Entry := [
  { id := "symtable-symbol", pyFile := "Lib/symtable.py"
    pyFns := ["_get_scope", "Symbol.__init__", "Symbol.__repr__", "Symbol._scope_str", "Symbol._flags_str", "Symbol.get_name", "Symbol.is_referenced", "Symbol.is_parameter", "Symbol.is_type_parameter", "Symbol.is_global", "Symbol.is_nonlocal",
      "Symbol.is_declared_global", "Symbol.is_local", "Symbol.is_annotated", "Symbol.is_free", "Symbol.is_cell", "Symbol.is_free_class", "Symbol.is_imported", "Symbol.is_assigned", "Symbol.is_comp_iter", "Symbol.is_comp_cell",
      "Symbol.is_namespace", "Symbol.get_namespaces", "Symbol.get_namespace"]
    statement := "Symbol(name, flags, namespaces=None, *, module_scope=False), for any flags: the scope is flags // 4096 % 16 (_get_scope). One bit each says is_referenced (4), is_parameter (2), is_type_parameter (10), is_nonlocal (3), is_annotated (8), is_free_class (6), is_imported (7), is_assigned (1), is_comp_iter (9), is_comp_cell (11). is_global: scope 2 or 3, or module_scope and one of the bits 1, 2, 7. is_local: scope 1 or 5, or the same with module_scope. is_declared_global: scope 2; is_free: 4; is_cell: 5. _scope_str: the word of the scope, for others the number. _flags_str: the words in the order of _flags; DEF_BOUND needs all of the bits 1, 2 and 7. repr: '<symbol NAME: SCOPE, FLAG|FLAG>' with the repr of the name. is_namespace: a namespace was given. get_namespaces: the list that was given, or () for None and for an empty list. get_namespace: the only one; ValueError with one text for none and another for more."
    source := "Lib/symtable.py:175-176, :280-417", status := .proven, prop := ``SymbolAll, thm := some ``symbolAll_proven
    notes := s!"_flags_str is a generator; here all that it gives. module_scope is a bool. The flag queries have bodies of one expression; the statement says bits and scope numbers. Limits: flags are ints that are not negative, namespaces is None or a list; that get_namespaces gives the very list is asserted by the test. The answers of the queries are bools. {test}" },
  { id := "symtable-symbol-wrong", pyFile := "Lib/symtable.py"
    pyFns := ["_get_scope", "Symbol.__init__", "Symbol.__repr__", "Symbol._scope_str", "Symbol._flags_str", "Symbol.is_referenced", "Symbol.is_parameter", "Symbol.is_type_parameter", "Symbol.is_global", "Symbol.is_nonlocal", "Symbol.is_declared_global",
      "Symbol.is_local", "Symbol.is_annotated", "Symbol.is_free", "Symbol.is_cell", "Symbol.is_free_class", "Symbol.is_imported", "Symbol.is_assigned", "Symbol.is_comp_iter", "Symbol.is_comp_cell", "Symbol.is_namespace", "Symbol.get_namespace"]
    statement := "Twenty wrong functions do not have the laws of symtable-symbol: global by the scope only; local without cells; local by the scope only; assigned by any binding; a word for any bit of a flag; declared global for any global; free and cell exchanged; referenced by any flag; a namespace only if alone; type parameters as parameters; the first of more namespaces; an unknown scope without a text; an empty list kept; the scope with higher bits (in Symbol and in _get_scope); type parameter and comprehension cell exchanged; nonlocal as parameter; annotated and comprehension variable exchanged; class-free and imported exchanged; the repr without quotes."
    source := "Lib/symtable.py:175-176, :280-417", status := .proven, prop := ``SymbolWrong, thm := some ``symbolWrong_proven, notes := "Wrong.lean." },
  { id := "symtable-table", pyFile := "Lib/symtable.py"
    pyFns := ["SymbolTable.__init__", "SymbolTable.__repr__", "SymbolTable.get_type", "SymbolTable.get_id", "SymbolTable.get_name", "SymbolTable.get_lineno", "SymbolTable.is_optimized", "SymbolTable.is_nested", "SymbolTable.has_children",
      "SymbolTable.get_identifiers"]
    statement := "The constructor keeps the table and the file name, with no symbols and no kept answers. get_type: the member of SymbolTableType for the types 0 to 6 (function, class, module, annotation, type alias, type parameters, type variable), with its text; for another int AssertionError 'unexpected type: N', or the ValueError of an int of more than 4300 digits. repr: '<[CLASS ]SymbolTable for module FILE>' if the name is 'top', else '<[CLASS ]SymbolTable for NAME in FILE>', the class only if it is not SymbolTable itself; an exception of formatting the file name goes out. get_id, get_name, get_lineno: the field. is_optimized: the type is function. is_nested: nested is not 0. has_children: there is a child. get_identifiers: the names of the symbols in order."
    source := "Lib/symtable.py:62-141", status := .proven, prop := ``TableAll, thm := some ``tableAll_proven
    notes := s!"The bodies of get_id, get_name and get_lineno return one field. Limits: python without -O (no assert there); get_identifiers gives a live view of the dict, here its names. {input} {test}" },
  { id := "symtable-table-wrong", pyFile := "Lib/symtable.py"
    pyFns := ["SymbolTable.__repr__", "SymbolTable.get_type", "SymbolTable.get_id", "SymbolTable.is_optimized", "SymbolTable.is_nested", "SymbolTable.has_children", "SymbolTable.get_identifiers"]
    statement := "Nine wrong functions do not have the laws of symtable-table: type parameters and type variable exchanged; an unknown type as module; 'module' by the type; the class left out; children by the names; optimized for a class too; the names in the other order; nested for functions only; the line for the id."
    source := "Lib/symtable.py:62-141", status := .proven, prop := ``TableWrong, thm := some ``tableWrong_proven, notes := "Wrong.lean." },
  { id := "symtable-function", pyFile := "Lib/symtable.py"
    pyFns := ["Function.__idents_matching", "Function.get_parameters", "Function.get_locals", "Function.get_globals", "Function.get_nonlocals", "Function.get_frees", "Function.get_cells"]
    statement := "__idents_matching(test): the names whose flags pass the test, in the order of the table. Each query gives back the answer that the object keeps for it. If there is none, it computes and keeps it, and nothing else of the object changes: get_parameters by bit 2, get_nonlocals by bit 3, get_locals by scope 1 or 5, get_globals by 2 or 3, get_frees by 4, get_cells by 5."
    source := "Lib/symtable.py:189-239", status := .proven, prop := ``FunctionAll, thm := some ``functionAll_proven
    notes := s!"The answer is a tuple; here its names in order (the test asserts the type of the kept one). Limits: the test gives an int and does not raise, as the six lambdas; no name is twice in the dict. {input} {test}" },
  { id := "symtable-function-wrong", pyFile := "Lib/symtable.py"
    pyFns := ["Function.__idents_matching", "Function.get_parameters", "Function.get_locals", "Function.get_globals", "Function.get_nonlocals", "Function.get_frees", "Function.get_cells"]
    statement := "Nine wrong functions do not have the laws of symtable-function: the names that fail the test; the answer not kept; locals as parameters; locals without cells; globals without the declared ones; all frees as nonlocals; frees without the nonlocals; cells kept as frees; computed again in spite of a kept answer."
    source := "Lib/symtable.py:189-239", status := .proven, prop := ``FunctionWrong, thm := some ``functionWrong_proven, notes := "Wrong.lean." },
  { id := "symtable-methods", pyFile := "Lib/symtable.py", pyFns := ["Class.get_methods"]
    statement := "Every call first gives warnings.warn the text 'MODULE.CLASS.get_methods() is deprecated and will be removed in Python 3.16.' with DeprecationWarning and stacklevel 2; its exception goes out and nothing changes. Then the kept answer, if there is one. Else the names, each once and in the order of their first child, of the children that count: the name is a symbol of the class with the scope LOCAL, and the child is a function, or holds type parameters and has a function with its own name as a child. The answer is kept, and nothing else of the object changes."
    source := "Lib/symtable.py:246-277", status := .proven, prop := ``MethodsAll, thm := some ``methodsAll_proven
    notes := s!"The answer is a tuple; here its names in order (the test asserts the type of the kept one). {input} For private names see symtable-private-method. {test}" },
  { id := "symtable-methods-wrong", pyFile := "Lib/symtable.py", pyFns := ["Class.get_methods"]
    statement := "Six wrong functions do not have the law of symtable-methods: no warning; classes too; generic functions left out; functions that are no local names too; a name once for each definition; an answer in spite of an exception of the warning."
    source := "Lib/symtable.py:246-277", status := .proven, prop := ``MethodsWrong, thm := some ``methodsWrong_proven, notes := "Wrong.lean." },
  { id := "symtable-memo", pyFile := "Lib/symtable.py"
    pyFns := ["symtable", "SymbolTableFactory.__init__", "SymbolTableFactory.new", "SymbolTableFactory.__call__", "SymbolTable.get_children", "SymbolTable.__check_children"]
    statement := "A new factory has no objects in its memo, and the memo holds them weakly: while the object that it gave for a table and file name lives the next call gives that object; when the last reference outside of the memo goes, its entry goes, and the next call makes another object. new: a Function for type 0, a Class for type 1, else a SymbolTable. __call__(table, filename): an exception of hashing the file name goes out, a TypeError as \"cannot use 'tuple' as a dict key (TEXT)\"; the object that the memo has for this table and file name; or a new one, which the memo has from then on, with no other change. get_children and __check_children: that call for each child, or each child with the name, in order, up to the first exception. If the name can be hashed get_children does not fail; each child gives the object of that very table and of the parent's file name, and later calls give the same objects. symtable(code, filename, compile_type, module=None): the four go to _symtable.symtable as they are, and a call without module hands on None; its exception goes out; its table goes to the factory."
    source := "Lib/symtable.py:20-45, :163-172", status := .proven, prop := ``MemoAll, thm := some ``memoAll_proven
    notes := s!"Limits: that a WeakValueDictionary loses an entry with the last reference, and a dict does not, is the meaning given to `release`; the statement of __call__ is for any state of the memo. Later calls of get_children give the same objects for a memo that only __call__ has filled (each entry leads to the object of its table and file) and with one identity for one table, for as long as they live; the test lets them die too. File names that are equal count as one name; the object keeps the first of them. Comparing file names does not raise. {input} {test}" },
  { id := "symtable-memo-wrong", pyFile := "Lib/symtable.py"
    pyFns := ["symtable", "SymbolTableFactory.__init__", "SymbolTableFactory.new", "SymbolTableFactory.__call__", "SymbolTable.get_children", "SymbolTable.__check_children"]
    statement := "Eighteen wrong functions do not have the laws of symtable-memo. __init__: an old memo kept; a dict as the memo, which keeps every table alive. new: a class made a Function; always a SymbolTable. __call__: always a new object; the file name not in the key; the hash not asked; the object not kept; the TypeError of the hash as it is. get_children: in the other order; functions only; new objects every time. __check_children: all; the first only. symtable: the module left out; an exception taken for a table; without a module '__main__', or '', in place of None."
    source := "Lib/symtable.py:20-45, :163-172", status := .proven, prop := ``MemoWrong, thm := some ``memoWrong_proven, notes := "Wrong.lean, MainWrong.lean." },
  { id := "symtable-lookup", pyFile := "Lib/symtable.py", pyFns := ["SymbolTable.lookup", "SymbolTable.get_symbols"]
    statement := "lookup(name): the TypeError of a name without a hash, in the words of the dict, or another exception of its hash; the symbol that the table keeps for the name; KeyError(name) for a name that is not in the table; an exception of the children's objects; else a new Symbol with the name, its flags, the objects of the children of that name in order, and module_scope if the table's name is 'top'. The table keeps it, and nothing else changes but the memo. get_symbols: lookup of each name in the order of the table, up to the first exception."
    source := "Lib/symtable.py:143-161", status := .proven, prop := ``LookupAll, thm := some ``lookupAll_proven
    notes := s!"The type in the message of a TypeError is its full name, with the module outside builtins and __main__ (%T). Limits: a name is a str, an object that equals no str, or one whose hash raises. For a function that is called top see symtable-top-name. {input} {test}" },
  { id := "symtable-lookup-wrong", pyFile := "Lib/symtable.py", pyFns := ["SymbolTable.lookup", "SymbolTable.get_symbols"]
    statement := "Six wrong functions do not have the laws of symtable-lookup: the symbol not kept; module_scope by the type; a symbol for a name that is not there; no namespaces; get_symbols for bound names only; the symbols not kept."
    source := "Lib/symtable.py:143-161", status := .proven, prop := ``LookupWrong, thm := some ``lookupWrong_proven, notes := "Wrong.lean." },
  { id := "symtable-main", pyFile := "Lib/symtable.py", pyFns := ["main"]
    statement := "main(args): for each argument, or for '-' if there is none: sys.stdin.read() with the name '<stdin>' for '-'; else the file opened with 'rb', read and closed in any case (an exception of closing wins). The source, the name and 'exec' go to the compiler. Then these lines are printed, one print each: 'symbol table for [nested ]TYPE NAME:' (for a module 'from file FILE'), a line 'SCOPE symbol NAME: FLAG, FLAG' for each name in order, an empty line, and the same for each child, one level (4 blanks) deeper. The first exception ends all."
    source := "Lib/symtable.py:420-447", status := .proven, prop := ``MainAll, thm := some ``mainAll_proven
    notes := s!"args is a list of texts; open is open(name, 'rb'), and the mode is in the statement. Main.lean proves that the memo and the kept symbols do not change what is printed. Limits: the tables are as the compiler makes them (types 0 to 6, no name twice, two tables are two objects); no RecursionError for deep ones. The compiler, the files and print are any functions of the world. {test}" },
  { id := "symtable-main-wrong", pyFile := "Lib/symtable.py", pyFns := ["main"]
    statement := "Nine wrong functions do not have the law of symtable-main: the file opened as text; nothing without arguments; '-' opened as a file; no children; no empty line; compiled for 'eval'; the file left open if reading fails; the first argument only; 'nested' left out."
    source := "Lib/symtable.py:420-447", status := .proven, prop := ``MainWrong, thm := some ``mainWrong_proven, notes := "MainWrong.lean." },
  { id := "symtable-top-name", pyFile := "Lib/symtable.py", pyFns := ["SymbolTable.lookup", "Symbol.is_global"]
    statement := "In the table of a function, a name is global (is_global()) only if its scope is GLOBAL_EXPLICIT or GLOBAL_IMPLICIT."
    source := "Doc/library/symtable.rst:269-271", status := .refuted, prop := ``GlobalByScope, thm := some ``globalByScope_refuted
    notes := "False for a function that is called top. The repr of its table says module as well.", bug := some "corelibs-symtable-top-name" },
  { id := "symtable-private-method", pyFile := "Lib/symtable.py", pyFns := ["SymbolTable.lookup", "Class.get_methods"]
    statement := "A function that is defined in a class body, whose name (as the compiler writes it in the class) is a local name of the class, is in get_methods(), and its symbol is a namespace."
    source := "Doc/library/symtable.rst:192-196, :342-343", status := .refuted, prop := ``PrivateMethods, thm := some ``privateMethods_refuted
    notes := "False for a private name: the symbol is _C__m and the function's table __m.", bug := some "corelibs-symtable-private-method" }]
end PyLean.CoreLibs.SymMod
