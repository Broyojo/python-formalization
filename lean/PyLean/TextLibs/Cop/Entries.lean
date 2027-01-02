import PyLean.TextLibs.Cop.WrongCop
import PyLean.TextLibs.Cp.Entries
import PyLean.TextLibs.Cop.WrongCop1
import PyLean.TextLibs.Cop.WrongCop2

/-! Lib/codeop.py: the entries -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli
def CodeopMaybeCompile : Prop := Law CopMaybe copMaybe
theorem codeopMaybeCompile : CodeopMaybeCompile := law copMaybe_iff
def CodeopFunctions : Prop := Law CopPlain copPlain ∧ Law CopCommand copCommand
theorem codeopFunctions : CodeopFunctions := ⟨law copPlain_iff, law copCommand_iff⟩
def CodeopClasses : Prop := Law CopInit copInit ∧ Law CopCall copCall ∧ Law CopMake copMake ∧ Law CopAsk copAsk
theorem codeopClasses : CodeopClasses := ⟨law copInit_iff, law copCall_iff, law copMake_iff, law copAsk_iff⟩

def copFrame : String := " Limits that all entries of this file share: self, the compiler, compile(), the code objects, _maybe_compile() and Compile() where another function calls them, and the module warnings are objects and functions of the outside. So these laws say which texts and flags are handed to the compiler, and not what it thinks of them. Flags are ints, or objects whose own operators are asked; None for flags is a TypeError: of `|=` in Compile.__call__() and in _compile() with a true incomplete_input, and of compile() itself with a false one; _maybe_compile() hands flags on as they are. What a body reads of them, sets on them or calls on them is asked, in this order, with its arguments, and the answers may be anything and may be exceptions of any kind. An exception of any step goes on, and what would come after it is not done, unless the entry says otherwise. An exception is known by its class names and its text. Where a parameter is left out, the law has the default. `None.` at the end of a sentence says what the function gives. "
def copTried : String := " Difftest: difftest/textlibs_sitecodehash.py: the real function runs with stand-ins for all these that write down each question and give or raise something made at random. The model gets the same answers and must make the same calls, give the same outcome and leave the same attributes."
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
namespace PyLean.TextLibs
open PyLean.Registry Pdb.Out.Dt.Ut Pdb.Out.Dt.Ut.Sl.Sk Pdb.Out.Dt.Ut.Sl.Sk.Wh Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

def copEntries : List Entry := [
  { id := "codeop-maybe-compile", pyFile := "Lib/codeop.py", pyFns := ["_maybe_compile"]
    statement := "_maybe_compile(compiler, source, filename, symbol, flags): a source whose lines, cut at '\\n' and stripped, are all empty or begin with '#' becomes 'pass' unless symbol is 'eval'. In warnings.catch_warnings(), after warnings.simplefilter('ignore', (SyntaxWarning, DeprecationWarning)): compiler(source, filename, symbol, flags=flags) is tried. When this is a SyntaxError, compiler(source + '\\n', filename, symbol, flags=flags) is tried while that one is handled: the answer is None when it gives anything and when it raises an _IncompleteInputError, and another SyntaxError is dropped. An exception that is no SyntaxError goes on. In all other cases the with statement ends, and the answer is that of compiler(source, filename, symbol, incomplete_input=False), with its exceptions. This last call does not get the flags, so that compile_command(source, flags=ast.PyCF_ONLY_AST) gives a code object. A source that is no str is an AttributeError (None, an int) or a TypeError (bytes) of split(), before the compiler is asked."
    source := "Lib/codeop.py:50-75", status := .proven, prop := ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.CodeopMaybeCompile, thm := some ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.codeopMaybeCompile
    notes := "Cop/Model.lean. A source that is an object with a split() of its own is not covered (NOT THE SHAPE). An _IncompleteInputError of the first try is a SyntaxError and leads to the second. Wrong functions refuted (Cop/WrongCop1.lean): copMaybe_wrong1 to 9." ++ utFrame ++ whFrame ++ copFrame ++ copTried },
  { id := "codeop-functions", pyFile := "Lib/codeop.py", pyFns := ["_compile", "compile_command"]
    statement := "_compile(source, filename, symbol, incomplete_input=True, *, flags=0): compile(source, filename, symbol, flags), where flags gets PyCF_ALLOW_INCOMPLETE_INPUT (0x4000) and PyCF_DONT_IMPLY_DEDENT (0x200) added when incomplete_input is true. compile_command(source, filename='<input>', symbol='single', flags=0): _maybe_compile(_compile, source, filename, symbol, flags)."
    source := "Lib/codeop.py:77-102", status := .proven, prop := ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.CodeopFunctions, thm := some ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.codeopFunctions
    notes := "Cop/Model.lean. Wrong functions refuted (Cop/WrongCop1.lean): copPlain_wrong1 to 5, copCommand_wrong1 to 4." ++ utFrame ++ whFrame ++ copFrame ++ copTried },
  { id := "codeop-classes", pyFile := "Lib/codeop.py", pyFns := ["Compile.__init__", "Compile.__call__", "CommandCompiler.__init__", "CommandCompiler.__call__"]
    statement := "Compile.__init__(self): self.flags = 0x4200. None. Compile.__call__(self, source, filename, symbol, flags=0, **kwargs): flags |= self.flags; when kwargs has incomplete_input and this is False itself, no 0 or None, 0x200 and 0x4000 are taken away again; the other names of kwargs are not looked at. code = compile(source, filename, symbol, flags, True). When flags has PyCF_ONLY_AST (0x400) code is the answer, and nothing is remembered. Else, for each of the ten features of __future__ in the order of all_feature_names whose compiler_flag is in code.co_flags, which is read each time, self.flags |= compiler_flag; the answer is code. CommandCompiler.__init__(self): self.compiler = Compile(). None. CommandCompiler.__call__(self, source, filename='<input>', symbol='single'): _maybe_compile(self.compiler, source, filename, symbol, flags=self.compiler.flags)."
    source := "Lib/codeop.py:109-154", status := .proven, prop := ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.CodeopClasses, thm := some ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.codeopClasses
    notes := "Cop/Model.lean. The flags of the features are written out as numbers in the law; they are those of CPython 3.15.2. generators has the flag 0 and is never remembered. Wrong functions refuted (Cop/WrongCop1.lean, Cop/WrongCop2.lean): copInit_wrong1 to 3, copCall_wrong1 to 7, copMake_wrong1 to 3, copAsk_wrong1 to 4." ++ utFrame ++ whFrame ++ copFrame ++ copTried }
]
end PyLean.TextLibs
