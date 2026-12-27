import PyLean.Registry
import PyLean.CoreLibs.DisMod.Rows4

/-! Lib/dis.py. -/

namespace PyLean.CoreLibs.DisMod

open PyLean.Registry

/-- What the entries on numbers and bytes take for granted. -/
def limits : String := "The tables of opcode.py are constants, read from 3.15.2 by gen_tab.py. A list has fewer than 2^63 items. An exception is its class and its text; the text is not given where it depends on more than the arguments."
/-- What the entries on objects take for granted. -/
def objLimits : String := "The objects of the user are a structure of fixed answers (hasattr, an attribute, repr, compile, sorted(__dict__.items()), isinstance), each of which may be an exception. Limits: an object answers a second question about the same attribute as the first; a question changes nothing; the file takes every text, and one print is one step, so what is printed is a list of lines, up to the first exception; the machine is little-endian; the number of nested calls is a parameter, and RecursionError comes where it is used up. The callees that are rows of this file are their models, not arbitrary functions."
def entries : List PyLean.Registry.Entry := [
  { id := "dis-opcodes", pyFile := "Lib/dis.py"
    pyFns := ["_deoptop", "_get_cache_size", "_get_jump_target", "_is_backward_jump"]
    statement := "_deoptop gives the opcode that deoptmap has for the name of this one, or the number itself as it was given. _get_cache_size gives the entry of the table for the name, or 0. _is_backward_jump is true for JUMP_BACKWARD, JUMP_BACKWARD_NO_INTERRUPT and END_ASYNC_FOR. _get_jump_target gives, for a relative jump, offset + 2 + 2*arg (or - 2*arg if it goes back) + 2*caches of the base, and None for any other opcode; the table of absolute jumps is empty. A negative opcode counts from the end of the tables; an opcode outside of them is an IndexError. Wrong functions are refuted for each (16)."
    source := "Lib/dis.py:215-217, 340-341, 343-359, 761-764", status := .proven
    prop := ``OpsRow, thm := some ``opsRow_proven, notes := limits },
  { id := "dis-pretty-flags", pyFile := "Lib/dis.py"
    pyFns := ["pretty_flags"]
    statement := "For every int: the names of the bits 0 to 31 that are set, in the order of the bits, or the hexadecimal number of a bit without a name, joined by ', '; then what is above bit 31 as one hexadecimal number, if it is not 0, or if no bit is set. Four wrong functions are refuted."
    source := "Lib/dis.py:171-183", status := .proven
    prop := ``FlagsRow, thm := some ``flagsRow_proven, notes := limits },
  { id := "dis-unpack-opargs", pyFile := "Lib/dis.py"
    pyFns := ["_unpack_opargs"]
    statement := "For every list of bytes, also with an incomplete end: one item for each instruction and for each EXTENDED_ARG, with its offset, the offset of the first EXTENDED_ARG before it, the opcode, and the argument with the higher bytes put before, minus 2^32 if it is 2^31 or more after an EXTENDED_ARG; None for an opcode without an argument. The caches are passed over, by the base of the opcode. An end without the second byte is an IndexError after the items before it. Five wrong functions are refuted."
    source := "Lib/dis.py:946-975", status := .proven
    prop := ``UnpackRow, thm := some ``unpackRow_proven, notes := limits },
  { id := "dis-findlabels", pyFile := "Lib/dis.py"
    pyFns := ["findlabels"]
    statement := "For every list of bytes: the targets of the jumps with an argument, by _get_jump_target, each once, in the order of the first jump to it, and nothing else; the IndexError of an incomplete end passes. Four wrong functions are refuted."
    source := "Lib/dis.py:977-991", status := .proven
    prop := ``LabelsRow, thm := some ``labelsRow_proven, notes := limits },
  { id := "dis-exception-table", pyFile := "Lib/dis.py"
    pyFns := ["_parse_varint", "_parse_exception_table"]
    statement := "_parse_varint: the lower six bits of the bytes up to the first without bit 64, the highest digit first, and the bytes that are left; StopIteration if they run out. _parse_exception_table: from each four such numbers a, b, c, d the entry with start 2a, end 2a+2b, target 2c, depth d//2 and lasti d odd, until there are no four numbers more; a broken end is dropped. For every list of bytes. Seven wrong functions are refuted."
    source := "Lib/dis.py:736-743, 745-759", status := .proven
    prop := ``TableRow, thm := some ``tableRow_proven, notes := limits },
  { id := "dis-findlinestarts", pyFile := "Lib/dis.py"
    pyFns := ["findlinestarts"]
    statement := "For every list that co_lines() can give: the start and the line of each item whose line, which may be None, is not that of the item before; the first always counts. Four wrong functions are refuted."
    source := "Lib/dis.py:993-1005", status := .proven
    prop := ``StartsRow, thm := some ``startsRow_proven, notes := limits ++ " The body compares the lines by identity (is not); co_lines() makes one item of neighbours with the same line, so two equal ints that are different objects do not follow each other." },
  { id := "dis-find-names", pyFile := "Lib/dis.py"
    pyFns := ["_find_imports", "_find_store_names"]
    statement := "_find_store_names: for each STORE_NAME and STORE_GLOBAL in order the name with the number of its argument; a number that is not there is an IndexError at this point. _find_imports: for each IMPORT_NAME whose two instructions before it, without EXTENDED_ARG, are constants: the name with the number arg >> 2, the level and the fromlist, by _get_const_value. An incomplete end of the code is an IndexError, for _find_imports before the first item. Eight wrong functions are refuted."
    source := "Lib/dis.py:1007-1031, 1033-1046", status := .proven
    prop := ``StoresRow, thm := some ``storesRow_proven, notes := limits },
  { id := "dis-labels-map", pyFile := "Lib/dis.py"
    pyFns := ["_make_labels_map"]
    statement := "The offsets with a label are the targets of the jumps and the starts, ends and targets of the entries, and no others; the labels are 1, 2, ... in the order of the offsets. The labels that are stored in the entries are in dis-labels-stored. Four wrong functions are refuted."
    source := "Lib/dis.py:862-875", status := .proven
    prop := ``MapRow, thm := some ``mapRow_proven, notes := limits },
  { id := "dis-constants", pyFile := "Lib/dis.py"
    pyFns := ["_get_const_value", "_get_const_info", "_get_name_info"]
    statement := "_get_const_value: the number for LOAD_SMALL_INT, the common constant for LOAD_COMMON_CONSTANT (UNKNOWN for the first seven), co_consts[arg] for LOAD_CONST or UNKNOWN without co_consts; any other opcode is an AssertionError; indices count from the end if negative, and IndexError passes. _get_const_info: this and its repr, or UNKNOWN and an empty text; an exception of repr passes. _get_name_info: the answer of get_name twice, or its exception; UNKNOWN and an empty text without get_name. Ten wrong functions are refuted."
    source := "Lib/dis.py:689-708, 710-720, 722-734", status := .proven
    prop := ``ConstRow, thm := some ``constRow_proven, notes := limits },
  { id := "dis-argument", pyFile := "Lib/dis.py"
    pyFns := ["ArgResolver.get_argval_argrepr"]
    statement := "For every opcode, argument and offset the value and the text, one case for each kind of opcode: constants, names with their shifted index and '+ NULL' or '+ NULL|self', jumps with 'to' or 'from' and the label (AssertionError without one), the two locals of a double instruction, comparisons with bool(), conversions, flags of SET_FUNCTION_ATTRIBUTE, operators, intrinsics, special names; None and an empty text without an argument. An index out of its table is the exception of that table. Nine wrong functions are refuted."
    source := "Lib/dis.py:578-657", status := .proven
    prop := ``ArgRow, thm := some ``argRow_proven, notes := limits },
  { id := "dis-fields", pyFile := "Lib/dis.py"
    pyFns := ["_Unknown.__repr__", "Instruction.make", "Instruction.oparg", "Instruction.cache_offset", "Instruction.end_offset", "Instruction.is_jump_target", "Formatter.__init__", "ArgResolver.__init__", "ArgResolver.offset_from_jump_arg"]
    statement := "make puts the opcode with the given name into the tuple and the other arguments into their fields; a name that is no opcode is a KeyError. oparg is arg; cache_offset is offset + 2; end_offset adds two for each cache that the opcode itself (not its base) has; offset_from_jump_arg of its three arguments is what _get_jump_target gives for them; is_jump_target is that the label is not None. Formatter.__init__ keeps the file and the five options and drops line_offset; ArgResolver.__init__ keeps its arguments, with an empty dict for a labels_map that is None. repr of UNKNOWN is '<unknown>'; this body is constant, and several others return one field. Wrong functions are refuted for each."
    source := "Lib/dis.py:186-187, 383-432, 443-462, 557-561, 563-573", status := .proven
    prop := ``FieldsRow, thm := some ``fieldsRow_proven, notes := limits ++ " end_offset is wrong for a specialized opcode that has caches (it is then the offset of the first cache): the entry states what the body gives." },
  { id := "dis-instructions", pyFile := "Lib/dis.py"
    pyFns := ["_get_instructions_bytes"]
    statement := "One Instruction for each item of _unpack_opargs of the original code (or of the code itself without one), up to the first exception: the opcode from the code that is shown, the argument from the original, the value and text of the resolver, or the argument and its repr without one, the line of the last line start so far plus line_offset, whether it starts a line, the label of its offset, the position with the number of its code unit (all None behind the end), and for each cache entry of the base its name, size and bytes in the code that is shown. For all arguments. Eight wrong functions are refuted."
    source := "Lib/dis.py:766-819", status := .proven
    prop := ``GenRow, thm := some ``genRow_proven, notes := limits },
  { id := "dis-formatter", pyFile := "Lib/dis.py"
    pyFns := ["Formatter.print_instruction", "Formatter.print_instruction_line", "Formatter.print_exception_table", "Instruction.__str__"]
    statement := "print_instruction_line gives exactly the columns: positions or line number, label, offset, arrow, name, argument and its text in parentheses, each with its width, a space between them, no spaces at the end, after an empty line where a new source line starts at an offset over 0. print_instruction gives this line and, with show_caches, one for each code unit of the caches, the first of each entry with name and value. str is the lines of the default Formatter, each with its line feed. print_exception_table gives a heading and one line for each entry, with [lasti], and nothing without entries. 14 wrong functions are refuted."
    source := "Lib/dis.py:434-438, 464-480, 482-542, 544-553", status := .proven
    prop := ``FormatRow, thm := some ``formatRow_proven, notes := limits ++ " The lines are lists of code points without the line feed that print adds. The trailing spaces are the only white space that rstrip can meet, since the names of opcodes have none and a text ends in a parenthesis. The integers of the caches are read as little-endian." },
  { id := "dis-widths", pyFile := "Lib/dis.py"
    pyFns := ["_get_lineno_width", "_get_positions_width"]
    statement := "_get_lineno_width: 0 without lines or if the greatest is -1; else the length of the greatest line that is neither None nor 0, at least 3, and at least 4 if a line is None. _get_positions_width: 0 if no position has a number; else 5 at least, and one more than the widest text with its three separators. Eight wrong functions are refuted."
    source := "Lib/dis.py:879-889, 891-906", status := .proven
    prop := ``WidthRow, thm := some ``widthRow_proven, notes := limits },
  { id := "dis-print", pyFile := "Lib/dis.py"
    pyFns := ["print_instructions", "_disassemble_bytes"]
    statement := "print_instructions prints each instruction by print_instruction, marked if lasti is at it or in its caches (by _get_cache_size of the base), and after the last one the exception table; an exception of the generator or the formatter ends it there. _disassemble_bytes gives it the instructions of _get_instructions_bytes with all arguments passed on; without a formatter or a resolver it is an AssertionError as soon as it is called. Eight wrong functions are refuted."
    source := "Lib/dis.py:908-922, 925-932", status := .proven
    prop := ``PrintRow, thm := some ``printRow_proven, notes := limits },
  { id := "dis-get-code-object", pyFile := "Lib/dis.py"
    pyFns := ["_try_compile", "_get_code_object"]
    statement := "_try_compile compiles in the mode 'eval', and only after a SyntaxError or a subclass in the mode 'exec'. _get_code_object takes __func__ if it is there, then the first of __code__, gi_code, ag_code and cr_code that is there, compiles a str under the name <disassembly>, and gives the result if it has co_code, else the TypeError with the name of its type. An exception of a question passes. Eight wrong functions are refuted."
    source := "Lib/dis.py:73-84, 192-213", status := .proven
    prop := ``GetCodeRow, thm := some ``getCodeRow_proven, notes := objLimits },
  { id := "dis-code-info", pyFile := "Lib/dis.py"
    pyFns := ["_format_code_info", "code_info", "show_code"]
    statement := "The text is exactly eight lines (name, filename, four counts, stack size, flags by pretty_flags) and a numbered section for constants, names, variable names, free and cell variables, if there are any; a constant whose repr raises ends it. code_info does this for _get_code_object of its argument, and show_code prints it as one text. 11 wrong functions are refuted."
    source := "Lib/dis.py:242-244, 246-276, 278-283", status := .proven
    prop := ``InfoRow, thm := some ``infoRow_proven, notes := objLimits },
  { id := "dis-code-array", pyFile := "Lib/dis.py"
    pyFns := ["_get_code_array"]
    statement := "co_code; or, with adaptive, the adaptive code, where each ENTER_EXECUTOR with an executor at its offset has the opcode and the argument of the executor; a ValueError or RuntimeError of get_executor counts as no executor, and another exception passes. For adaptive code of even length, which is an invariant of code objects. Five wrong functions are refuted."
    source := "Lib/dis.py:219-240", status := .proven
    prop := ``ArrayRow, thm := some ``arrayRow_proven, notes := objLimits },
  { id := "dis-get-instructions", pyFile := "Lib/dis.py"
    pyFns := ["get_instructions"]
    statement := "What _get_instructions_bytes gives for the code array of _get_code_object(x), with co_code as the original code, its lines, positions, constants, names and variables, the labels of the jumps alone, and first_line - co_firstlineno added to the lines; adaptive is passed on, and show_caches is not looked at. The exceptions of the parts before the generator come from the call itself. Four wrong functions are refuted."
    source := "Lib/dis.py:659-687", status := .proven
    prop := ``GetInstrsRow, thm := some ``getInstrsRow_proven, notes := objLimits },
  { id := "dis-dis", pyFile := "Lib/dis.py"
    pyFns := ["dis", "distb", "disassemble", "_disassemble_recursive", "_disassemble_str"]
    statement := "disassemble prints the instructions and the exception table of one code object, with labels for both, and passes on lasti and the four options. _disassemble_recursive prints this and then, unless depth is 0 or less, a heading and the same with depth - 1 for each constant with a co_code. _disassemble_str compiles under the name <dis> first. distb takes the given traceback as it is, or else the last frame of sys.last_exc, or of sys.last_traceback; RuntimeError without both. dis goes by the kind of its object in this order: None, what is behind __func__ and the code attributes, an object with __dict__ (each function, class and so on in it by name, where a TypeError becomes a 'Sorry:' line), code, bytes (arguments alone), str, and else a TypeError; depth and all options are passed on, but for bytes only show_caches and show_offsets. 25 wrong functions are refuted."
    source := "Lib/dis.py:86-138, 140-151, 822-845, 847-859, 934-936", status := .proven
    prop := ``DisRow, thm := some ``disRow_proven, notes := objLimits ++ " A subclass of str is a str. The file is passed on to every print; the difftest checks this. Bytes, and bytearrays of whole code units, are meant: for a bytearray with an incomplete end CPython has another text of the IndexError ('bytearray index out of range'). sys.last_exc, if it is there, is an exception, as documented; for None CPython gives the RuntimeError and does not look at sys.last_traceback." },
  { id := "dis-bytecode", pyFile := "Lib/dis.py"
    pyFns := ["Bytecode.__init__", "Bytecode.__iter__", "Bytecode.__repr__", "Bytecode.info", "Bytecode.dis"]
    statement := "__init__ keeps the code of the object, the object, the first line and its difference from co_firstlineno, the line starts, the exception table, current_offset and the four options. __iter__ is _get_instructions_bytes with labels of jumps and of the table. __repr__ is the class name and the repr of the original object in parentheses. from_traceback is in dis-from-traceback. info is _format_code_info. dis is the text that _disassemble_bytes prints, with the instruction at current_offset marked; an exception passes. The width of the line column is that of the numbers before the difference is added. 23 wrong functions are refuted."
    source := "Lib/dis.py:1057-1072, 1074-1087, 1089-1091, 1094-1100, 1102-1104, 1106-1143", status := .proven
    prop := ``BytecodeRow, thm := some ``bytecodeRow_proven, notes := objLimits },
  { id := "dis-instruction-properties", pyFile := "Lib/dis.py"
    pyFns := ["Instruction.baseopcode", "Instruction.baseopname", "Instruction.jump_target"]
    statement := "For every instruction, with all its fields: baseopcode is the outcome of _deoptop for the field opcode; baseopname is the name of this base; jump_target is the outcome of _get_jump_target for the fields opcode, arg and offset. No other field is looked at: an opcode that is no index of the tables is the IndexError of _deoptop, and a jump without an argument is a TypeError. 13 wrong functions are refuted, among them those that take start_offset, argval, label or the field opname."
    source := "Lib/dis.py:395-401, 403-409, 421-427", status := .proven
    prop := ``InstrRow, thm := some ``instrRow_proven, notes := limits ++ " baseopname reads dis.opname; this list has the same names as _all_opname, which the model reads." },
  { id := "dis-labels-stored", pyFile := "Lib/dis.py"
    pyFns := ["_make_labels_map", "ArgResolver.get_label_for_offset"]
    statement := "get_label_for_offset gives, for every resolver and every offset, the value that its dict labels_map has for the offset, and None if the offset is no key. _make_labels_map gives the dict with the offsets of dis-labels-map in their order as keys and 1, 2, ... as values; after it each entry, whose other fields are as before, has as start_label, end_label and target_label the values of this dict for its start, end and target; if findlabels raises, no entry is changed. For this dict the lookup is the label of dis-labels-map. 13 wrong functions are refuted."
    source := "Lib/dis.py:575-576, 862-875", status := .proven
    prop := ``LabelRow, thm := some ``labelRow_proven, notes := limits ++ " The keys of labels_map are ints; a dict has each key once. The entries are different objects, as _parse_exception_table makes them." },
  { id := "dis-from-traceback", pyFile := "Lib/dis.py"
    pyFns := ["Bytecode.from_traceback"]
    statement := "The outcome is that of one call of the class on which the method is called: with the code object of the last frame, which tb_next leads to, and with the keywords current_offset (the tb_lasti of this frame), show_caches and adaptive, and no other. The class is any function with any result or exception. For Bytecode, or a subclass with its __init__, it is an instance of this class with the fields that dis-bytecode states for these arguments. Seven wrong functions are refuted, one of which makes a Bytecode for a subclass."
    source := "Lib/dis.py:1093-1100", status := .proven
    prop := ``FromTbRow, thm := some ``fromTbRow_proven, notes := objLimits ++ " The list of tracebacks is finite: a loop of tb_next, which CPython refuses to make, does not end." },
  { id := "dis-main", pyFile := "Lib/dis.py"
    pyFns := ["main"]
    statement := "With the parser of argparse (CoreLibs/Cli) for -C, -O, -P, -S and an optional file: the help or the error of the parser; else the standard input for '-', also without an argument, or the file, is read as bytes, compiled as 'exec' under the name <stdin> or that of the file, and dis prints it with the four options. An exception of opening, reading or compiling passes. Nine wrong functions are refuted."
    source := "Lib/dis.py:1146-1169", status := .proven
    prop := ``MainRow, thm := some ``mainRow_proven, notes := objLimits ++ " The exit code and the text of the help are those of argparse, and are not stated." },
  { id := "dis-oparg-law", pyFile := "Lib/dis.py"
    pyFns := ["_unpack_opargs"]
    statement := "_unpack_opargs undoes write_instr of the assembler: for every list of instructions (an opcode that is not EXTENDED_ARG, an argument under 2^32, any bytes in its caches) the items without EXTENDED_ARG have the same opcodes in the same order, each at its offset and with its start, and the same argument as a C int, or None if the opcode has none."
    source := "Lib/dis.py:946-975; Python/assemble.c:368-405", status := .proven
    prop := ``OpargLaw, thm := some ``opargLaw_proven, notes := limits ++ " The assembler writes three EXTENDED_ARG at most; with more, which only made-up code has, the argument is not cut to 32 bits, as the interpreter does. Also tested directly on CPython: difftest/corelibs_laws.py, dis-oparg-law." },
  { id := "dis-table-law", pyFile := "Lib/dis.py"
    pyFns := ["_parse_exception_table", "_parse_varint"]
    statement := "_parse_exception_table undoes the encoding of the assembler, for every list of entries whose start, size and target are below 2^30 code units, which the assembler asserts, and whose depth is below 2^29."
    source := "Lib/dis.py:736-743, 745-759; Python/assemble.c:104-155", status := .proven
    prop := ``TableLaw, thm := some ``tableLaw_proven, notes := limits ++ " Also tested directly on CPython, with the tables of compiled code: difftest/corelibs_laws.py, dis-table-law." },
  { id := "dis-no-gaps-law", pyFile := "Lib/dis.py"
    pyFns := ["_unpack_opargs"]
    statement := "For code of whole instructions the first item of _unpack_opargs is at 0, each begins where the one before ends with its caches, and the last ends at the end of the code."
    source := "Lib/dis.py:946-975", status := .proven
    prop := ``NoGaps, thm := some ``noGaps_proven, notes := limits ++ " Also tested directly on CPython: difftest/corelibs_laws.py, dis-gaps-law, which checks findlabels against the targets too. The caches are those of the tables of dis, which has none for INSTRUMENTED_*." },
  { id := "dis-tables-law", pyFile := "Lib/dis.py"
    pyFns := ["_deoptop", "_get_cache_size"]
    statement := "The tables that dis uses agree with those of the interpreter, as modelled in Bytecode/Opcode.lean, for each of its 234 opcodes that is not INSTRUMENTED_*: the base, the number of caches and whether there is an argument. For every opcode they agree on whether it is a relative jump."
    source := "Lib/dis.py:215-217, 340-341", status := .proven
    prop := ``TablesLaw, thm := some ``tablesLaw_proven, notes := limits ++ " For INSTRUMENTED_* they differ: opcode.py has no base and no caches for them; see dis-adaptive-instrumented." },
  { id := "dis-agree-law", pyFile := "Lib/dis.py"
    pyFns := ["get_instructions", "Bytecode.__init__", "Bytecode.__iter__"]
    statement := "For every object whose code has no exception table, Bytecode(x, first_line=n, adaptive=a), with any other options, gives exactly what get_instructions(x, first_line=n, adaptive=a) gives, exceptions included."
    source := "Lib/dis.py:659-687, 1057-1072, 1074-1087", status := .proven
    prop := ``AgreeLaw, thm := some ``agreeLaw_proven, notes := objLimits ++ " With an exception table it is false: dis-get-instructions-labels. Also tested directly on CPython: difftest/corelibs_laws.py, dis-agree-law." },
  { id := "dis-print-law", pyFile := "Lib/dis.py"
    pyFns := ["disassemble", "get_instructions"]
    statement := "For every code object without an exception table, disassemble prints exactly what print_instructions makes of get_instructions, with the widths that disassemble computes."
    source := "Lib/dis.py:659-687, 822-845", status := .proven
    prop := ``PrintLaw, thm := some ``printLaw_proven, notes := objLimits ++ " Also tested directly on CPython: difftest/corelibs_laws.py, dis-agree-law." },
  { id := "dis-get-instructions-labels", pyFile := "Lib/dis.py"
    pyFns := ["get_instructions", "Bytecode.__iter__"]
    statement := "get_instructions(x) gives the instructions of Bytecode(x), for every object. False: where the code has an exception table, the labels, and with them is_jump_target and the texts 'to L3', differ."
    source := "Lib/dis.py:659-687, 1074-1087", status := .refuted
    prop := ``LabelsAgree, thm := some ``labelsAgree_refuted, bug := some "corelibs-dis-get-instructions-labels", notes := objLimits },
  { id := "dis-adaptive-instrumented", pyFile := "Lib/dis.py"
    pyFns := ["get_instructions", "_get_jump_target", "ArgResolver.get_argval_argrepr"]
    statement := "If get_instructions(x) ends without an exception, and the adaptive code has a form of the same opcode (itself, specialized or instrumented) with the same argument at each instruction, then get_instructions(x, adaptive=True) ends without an exception. False: an instrumented FOR_ITER is an AssertionError."
    source := "Lib/dis.py:343-359, 578-657, 659-687", status := .refuted
    prop := ``AdaptiveWorks, thm := some ``adaptiveWorks_refuted, bug := some "corelibs-dis-adaptive-monitoring", notes := objLimits }
]
end PyLean.CoreLibs.DisMod
