import PyLean.CoreLibs.InspectMod.Outside

/-! The tables of `opcode` that Lib/dis.py uses, CPython 3.15.2. Written by gen_tab.py from the interpreter; difftest/corelibs_dis_diff.py compares every use of them. An opcode stands for its name in a dict that has names for keys. -/

namespace PyLean.CoreLibs.DisMod.Tab

/-- `_all_opname`, which is equal to `opname`. -/
def allNames : List String := ["CACHE", "BINARY_SLICE", "BUILD_TEMPLATE", "BINARY_OP_INPLACE_ADD_UNICODE", "CALL_FUNCTION_EX", "CHECK_EG_MATCH", "CHECK_EXC_MATCH", "CLEANUP_THROW", "DELETE_SUBSCR", "END_FOR", "END_SEND", "EXIT_INIT_CHECK", "FORMAT_SIMPLE", "FORMAT_WITH_SPEC", "GET_AITER", "GET_ANEXT", "GET_LEN", "RESERVED", "INTERPRETER_EXIT", "LOAD_BUILD_CLASS", "LOAD_LOCALS", "MAKE_FUNCTION", "MATCH_KEYS", "MATCH_MAPPING", "MATCH_SEQUENCE", "NOP", "NOT_TAKEN", "POP_EXCEPT", "POP_ITER", "POP_TOP", "PUSH_EXC_INFO", "PUSH_NULL", "RETURN_GENERATOR", "RETURN_VALUE", "SETUP_ANNOTATIONS", "STORE_SLICE", "STORE_SUBSCR", "TO_BOOL", "UNARY_INVERT", "UNARY_NEGATIVE", "UNARY_NOT", "WITH_EXCEPT_START", "BINARY_OP", "BUILD_INTERPOLATION", "BUILD_LIST", "BUILD_MAP", "BUILD_SET", "BUILD_SLICE", "BUILD_STRING", "BUILD_TUPLE", "CALL", "CALL_INTRINSIC_1", "CALL_INTRINSIC_2", "CALL_KW", "COMPARE_OP", "CONTAINS_OP", "CONVERT_VALUE", "COPY", "COPY_FREE_VARS", "DELETE_ATTR", "DELETE_DEREF", "DELETE_FAST", "DELETE_GLOBAL", "DELETE_NAME", "DICT_MERGE", "DICT_UPDATE", "END_ASYNC_FOR", "EXTENDED_ARG", "FOR_ITER", "GET_AWAITABLE", "GET_ITER", "IMPORT_FROM", "IMPORT_NAME", "IS_OP", "JUMP_BACKWARD", "JUMP_BACKWARD_NO_INTERRUPT", "JUMP_FORWARD", "LIST_APPEND", "LIST_EXTEND", "LOAD_ATTR", "LOAD_COMMON_CONSTANT", "LOAD_CONST", "LOAD_DEREF", "LOAD_FAST", "LOAD_FAST_AND_CLEAR", "LOAD_FAST_BORROW", "LOAD_FAST_BORROW_LOAD_FAST_BORROW", "LOAD_FAST_CHECK", "LOAD_FAST_LOAD_FAST", "LOAD_FROM_DICT_OR_DEREF", "LOAD_FROM_DICT_OR_GLOBALS", "LOAD_GLOBAL", "LOAD_NAME", "LOAD_SMALL_INT", "LOAD_SPECIAL", "LOAD_SUPER_ATTR", "MAKE_CELL", "MAP_ADD", "MATCH_CLASS", "POP_JUMP_IF_FALSE", "POP_JUMP_IF_NONE", "POP_JUMP_IF_NOT_NONE", "POP_JUMP_IF_TRUE", "RAISE_VARARGS", "RERAISE", "SEND", "SET_ADD", "SET_FUNCTION_ATTRIBUTE", "SET_UPDATE", "STORE_ATTR", "STORE_DEREF", "STORE_FAST", "STORE_FAST_LOAD_FAST", "STORE_FAST_STORE_FAST", "STORE_GLOBAL", "STORE_NAME", "SWAP", "UNPACK_EX", "UNPACK_SEQUENCE", "YIELD_VALUE", "<120>", "<121>", "<122>", "<123>", "<124>", "<125>", "<126>", "<127>", "RESUME", "BINARY_OP_ADD_FLOAT", "BINARY_OP_ADD_INT", "BINARY_OP_ADD_UNICODE", "BINARY_OP_EXTEND", "BINARY_OP_MULTIPLY_FLOAT", "BINARY_OP_MULTIPLY_INT", "BINARY_OP_SUBSCR_DICT", "BINARY_OP_SUBSCR_GETITEM", "BINARY_OP_SUBSCR_LIST_INT", "BINARY_OP_SUBSCR_LIST_SLICE", "BINARY_OP_SUBSCR_STR_INT", "BINARY_OP_SUBSCR_TUPLE_INT", "BINARY_OP_SUBSCR_USTR_INT", "BINARY_OP_SUBTRACT_FLOAT", "BINARY_OP_SUBTRACT_INT", "CALL_ALLOC_AND_ENTER_INIT", "CALL_BOUND_METHOD_EXACT_ARGS", "CALL_BOUND_METHOD_GENERAL", "CALL_BUILTIN_CLASS", "CALL_BUILTIN_FAST", "CALL_BUILTIN_FAST_WITH_KEYWORDS", "CALL_BUILTIN_O", "CALL_EX_NON_PY_GENERAL", "CALL_EX_PY", "CALL_ISINSTANCE", "CALL_KW_BOUND_METHOD", "CALL_KW_NON_PY", "CALL_KW_PY", "CALL_LEN", "CALL_LIST_APPEND", "CALL_METHOD_DESCRIPTOR_FAST", "CALL_METHOD_DESCRIPTOR_FAST_WITH_KEYWORDS", "CALL_METHOD_DESCRIPTOR_NOARGS", "CALL_METHOD_DESCRIPTOR_O", "CALL_NON_PY_GENERAL", "CALL_PY_EXACT_ARGS", "CALL_PY_GENERAL", "CALL_STR_1", "CALL_TUPLE_1", "CALL_TYPE_1", "COMPARE_OP_FLOAT", "COMPARE_OP_INT", "COMPARE_OP_STR", "CONTAINS_OP_DICT", "CONTAINS_OP_SET", "FOR_ITER_GEN", "FOR_ITER_LIST", "FOR_ITER_RANGE", "FOR_ITER_TUPLE", "FOR_ITER_VIRTUAL", "GET_ITER_SELF", "GET_ITER_VIRTUAL", "JUMP_BACKWARD_JIT", "JUMP_BACKWARD_NO_JIT", "LOAD_ATTR_CLASS", "LOAD_ATTR_CLASS_WITH_METACLASS_CHECK", "LOAD_ATTR_GETATTRIBUTE_OVERRIDDEN", "LOAD_ATTR_INSTANCE_VALUE", "LOAD_ATTR_METHOD_LAZY_DICT", "LOAD_ATTR_METHOD_NO_DICT", "LOAD_ATTR_METHOD_WITH_VALUES", "LOAD_ATTR_MODULE", "LOAD_ATTR_NONDESCRIPTOR_NO_DICT", "LOAD_ATTR_NONDESCRIPTOR_WITH_VALUES", "LOAD_ATTR_PROPERTY", "LOAD_ATTR_SLOT", "LOAD_ATTR_WITH_HINT", "LOAD_GLOBAL_BUILTIN", "LOAD_GLOBAL_MODULE", "LOAD_SUPER_ATTR_ATTR", "LOAD_SUPER_ATTR_METHOD", "RESUME_CHECK", "RESUME_CHECK_JIT", "SEND_ASYNC_GEN", "SEND_GEN", "SEND_VIRTUAL", "STORE_ATTR_INSTANCE_VALUE", "STORE_ATTR_SLOT", "STORE_ATTR_WITH_HINT", "STORE_SUBSCR_DICT", "STORE_SUBSCR_LIST_INT", "TO_BOOL_ALWAYS_TRUE", "TO_BOOL_BOOL", "TO_BOOL_INT", "TO_BOOL_LIST", "TO_BOOL_NONE", "TO_BOOL_STR", "UNPACK_SEQUENCE_LIST", "UNPACK_SEQUENCE_TUPLE", "UNPACK_SEQUENCE_TWO_TUPLE", "<219>", "<220>", "<221>", "<222>", "<223>", "<224>", "<225>", "<226>", "<227>", "<228>", "<229>", "<230>", "<231>", "<232>", "INSTRUMENTED_END_FOR", "INSTRUMENTED_POP_ITER", "INSTRUMENTED_END_SEND", "INSTRUMENTED_FOR_ITER", "INSTRUMENTED_INSTRUCTION", "INSTRUMENTED_JUMP_FORWARD", "INSTRUMENTED_NOT_TAKEN", "INSTRUMENTED_POP_JUMP_IF_TRUE", "INSTRUMENTED_POP_JUMP_IF_FALSE", "INSTRUMENTED_POP_JUMP_IF_NONE", "INSTRUMENTED_POP_JUMP_IF_NOT_NONE", "INSTRUMENTED_RESUME", "INSTRUMENTED_RETURN_VALUE", "INSTRUMENTED_YIELD_VALUE", "INSTRUMENTED_END_ASYNC_FOR", "INSTRUMENTED_LOAD_SUPER_ATTR", "INSTRUMENTED_CALL", "INSTRUMENTED_CALL_KW", "INSTRUMENTED_CALL_FUNCTION_EX", "INSTRUMENTED_JUMP_BACKWARD", "INSTRUMENTED_LINE", "ENTER_EXECUTOR", "TRACE_RECORD", "ANNOTATIONS_PLACEHOLDER", "JUMP", "JUMP_IF_FALSE", "JUMP_IF_TRUE", "JUMP_NO_INTERRUPT", "LOAD_CLOSURE", "POP_BLOCK", "SETUP_CLEANUP", "SETUP_FINALLY", "SETUP_WITH", "STORE_FAST_MAYBE_NULL"]
/-- `deoptmap`. -/
def deoptmap : List (Nat × Nat) := [(200, 128), (201, 128), (210, 37), (211, 37), (212, 37), (213, 37), (214, 37), (215, 37), (134, 42), (130, 42), (143, 42), (133, 42), (129, 42), (142, 42), (131, 42), (137, 42), (138, 42), (140, 42), (139, 42), (141, 42), (135, 42), (136, 42), (3, 42), (132, 42), (208, 36), (209, 36), (203, 105), (204, 105), (202, 105), (218, 118), (217, 118), (216, 118), (205, 109), (206, 109), (207, 109), (197, 91), (196, 91), (198, 95), (199, 95), (186, 79), (190, 79), (195, 79), (194, 79), (183, 79), (184, 79), (193, 79), (185, 79), (189, 79), (188, 79), (187, 79), (192, 79), (191, 79), (169, 54), (170, 54), (171, 54), (173, 55), (172, 55), (182, 74), (181, 74), (179, 70), (180, 70), (175, 68), (177, 68), (176, 68), (174, 68), (178, 68), (145, 50), (164, 50), (168, 50), (166, 50), (167, 50), (147, 50), (150, 50), (148, 50), (149, 50), (157, 50), (153, 50), (158, 50), (162, 50), (160, 50), (161, 50), (159, 50), (144, 50), (165, 50), (146, 50), (163, 50), (154, 53), (156, 53), (155, 53), (152, 4), (151, 4)]
/-- `_inline_cache_entries`. -/
def cacheEntries : List (Nat × Nat) := [(91, 4), (42, 5), (118, 1), (54, 1), (55, 1), (68, 1), (70, 1), (95, 1), (79, 9), (109, 4), (50, 3), (53, 3), (4, 1), (36, 1), (105, 1), (74, 1), (37, 3), (102, 1), (99, 1), (100, 1), (101, 1), (128, 1)]
/-- `_cache_format`. -/
def cacheFormat : List (Nat × List (String × Nat)) := [(91, [("counter", 1), ("index", 1), ("module_keys_version", 1), ("builtin_keys_version", 1)]), (42, [("counter", 1), ("descr", 4)]), (118, [("counter", 1)]), (54, [("counter", 1)]), (55, [("counter", 1)]), (68, [("counter", 1)]), (70, [("counter", 1)]), (95, [("counter", 1)]), (79, [("counter", 1), ("version", 2), ("keys_version", 2), ("descr", 4)]), (109, [("counter", 1), ("version", 2), ("index", 1)]), (50, [("counter", 1), ("func_version", 2)]), (53, [("counter", 1), ("func_version", 2)]), (4, [("counter", 1)]), (36, [("counter", 1)]), (105, [("counter", 1)]), (74, [("counter", 1)]), (37, [("counter", 1), ("version", 2)]), (102, [("counter", 1)]), (99, [("counter", 1)]), (100, [("counter", 1)]), (101, [("counter", 1)]), (128, [("counter", 1)])]
/-- `hasarg`. -/
def hasarg : List Nat := [128, 254, 255, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 236, 238, 240, 241, 242, 243, 244, 246, 247, 248, 249, 250, 252, 257, 258, 259, 260, 261, 263, 264, 265, 266]
/-- `hasconst`. -/
def hasconst : List Nat := [81]
/-- `hasname`. -/
def hasname : List Nat := [59, 62, 63, 71, 72, 79, 90, 91, 92, 95, 109, 114, 115, 248]
/-- `hasjrel`. -/
def hasjrel : List Nat := [66, 68, 74, 75, 76, 99, 100, 101, 102, 105, 236, 247, 257, 258, 259, 260]
/-- `hasjabs`. -/
def hasjabs : List Nat := []
/-- `hasjump`. -/
def hasjump : List Nat := [66, 68, 74, 75, 76, 99, 100, 101, 102, 105, 236, 247, 257, 258, 259, 260]
/-- `hasexc`. -/
def hasexc : List Nat := [263, 264, 265]
/-- `haslocal`. -/
def haslocal : List Nat := [61, 82, 83, 84, 85, 86, 87, 88, 111, 112, 113, 261, 266]
/-- `hasfree`. -/
def hasfree : List Nat := [60, 89, 96, 110]
/-- `hascompare`. -/
def hascompare : List Nat := [54]
/-- `cmp_op`. -/
def cmpOp : List String := ["<", "<=", "==", "!=", ">", ">="]
/-- The second parts of `_nb_ops`. -/
def nbOps : List String := ["+", "&", "//", "<<", "@", "*", "%", "|", "**", ">>", "-", "/", "^", "+=", "&=", "//=", "<<=", "@=", "*=", "%=", "|=", "**=", ">>=", "-=", "/=", "^=", "[]"]
/-- `_intrinsic_1_descs`. -/
def intrinsic1 : List String := ["INTRINSIC_1_INVALID", "INTRINSIC_PRINT", "INTRINSIC_IMPORT_STAR", "INTRINSIC_STOPITERATION_ERROR", "INTRINSIC_ASYNC_GEN_WRAP", "INTRINSIC_UNARY_POSITIVE", "INTRINSIC_LIST_TO_TUPLE", "INTRINSIC_TYPEVAR", "INTRINSIC_PARAMSPEC", "INTRINSIC_TYPEVARTUPLE", "INTRINSIC_SUBSCRIPT_GENERIC", "INTRINSIC_TYPEALIAS"]
/-- `_intrinsic_2_descs`. -/
def intrinsic2 : List String := ["INTRINSIC_2_INVALID", "INTRINSIC_PREP_RERAISE_STAR", "INTRINSIC_TYPEVAR_WITH_BOUND", "INTRINSIC_TYPEVAR_WITH_CONSTRAINTS", "INTRINSIC_SET_FUNCTION_TYPE_PARAMS", "INTRINSIC_SET_TYPEPARAM_DEFAULT"]
/-- `_special_method_names`. -/
def specialMethods : List String := ["__enter__", "__exit__", "__aenter__", "__aexit__"]
/-- `_common_constants`: whether it is a class, and its `__name__` or repr. -/
def common : List (Bool × String) := [(true, "AssertionError"), (true, "NotImplementedError"), (true, "tuple"), (false, "<built-in function all>"), (false, "<built-in function any>"), (true, "list"), (true, "set"), (false, "None"), (false, "''"), (false, "True"), (false, "False"), (false, "-1")]
/-- `opmap['CONVERT_VALUE']`. -/
def CONVERT_VALUE : Nat := 56
/-- `opmap['SET_FUNCTION_ATTRIBUTE']`. -/
def SET_FUNCTION_ATTRIBUTE : Nat := 107
/-- `opmap['ENTER_EXECUTOR']`. -/
def ENTER_EXECUTOR : Nat := 254
/-- `opmap['IMPORT_NAME']`. -/
def IMPORT_NAME : Nat := 72
/-- `opmap['LOAD_GLOBAL']`. -/
def LOAD_GLOBAL : Nat := 91
/-- `opmap['LOAD_SMALL_INT']`. -/
def LOAD_SMALL_INT : Nat := 93
/-- `opmap['BINARY_OP']`. -/
def BINARY_OP : Nat := 42
/-- `opmap['LOAD_ATTR']`. -/
def LOAD_ATTR : Nat := 79
/-- `opmap['LOAD_SUPER_ATTR']`. -/
def LOAD_SUPER_ATTR : Nat := 95
/-- `opmap['CALL_INTRINSIC_1']`. -/
def CALL_INTRINSIC_1 : Nat := 51
/-- `opmap['CALL_INTRINSIC_2']`. -/
def CALL_INTRINSIC_2 : Nat := 52
/-- `opmap['LOAD_COMMON_CONSTANT']`. -/
def LOAD_COMMON_CONSTANT : Nat := 80
/-- `opmap['LOAD_SPECIAL']`. -/
def LOAD_SPECIAL : Nat := 94
/-- `opmap['LOAD_FAST_LOAD_FAST']`. -/
def LOAD_FAST_LOAD_FAST : Nat := 88
/-- `opmap['LOAD_FAST_BORROW_LOAD_FAST_BORROW']`. -/
def LOAD_FAST_BORROW_LOAD_FAST_BORROW : Nat := 86
/-- `opmap['STORE_FAST_LOAD_FAST']`. -/
def STORE_FAST_LOAD_FAST : Nat := 112
/-- `opmap['STORE_FAST_STORE_FAST']`. -/
def STORE_FAST_STORE_FAST : Nat := 113
/-- `opmap['IS_OP']`. -/
def IS_OP : Nat := 73
/-- `opmap['CONTAINS_OP']`. -/
def CONTAINS_OP : Nat := 55
/-- `opmap['END_ASYNC_FOR']`. -/
def END_ASYNC_FOR : Nat := 66
/-- `opmap['JUMP_BACKWARD']`. -/
def JUMP_BACKWARD : Nat := 74
/-- `opmap['JUMP_BACKWARD_NO_INTERRUPT']`. -/
def JUMP_BACKWARD_NO_INTERRUPT : Nat := 75
/-- `opmap['CACHE']`. -/
def CACHE : Nat := 0
/-- `opmap['EXTENDED_ARG']`. -/
def EXTENDED_ARG : Nat := 67
/-- `opmap['STORE_NAME']`. -/
def STORE_NAME : Nat := 115
/-- `opmap['STORE_GLOBAL']`. -/
def STORE_GLOBAL : Nat := 114
/-- `opmap['LOAD_CONST']`. -/
def LOAD_CONST : Nat := 81

end PyLean.CoreLibs.DisMod.Tab
