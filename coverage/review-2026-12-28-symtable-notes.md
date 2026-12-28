# Lib/symtable.py, 51 rows: 49 FAITHFUL, 2 HOLLOW

## Limits that the English lacks
- symtable-function: "The answer is a tuple; here its names in order (the test asserts the type of the kept one)." A list in its place passes the statement, and a caller could change a kept list.
- symtable-methods: the same sentence.
- symtable-symbol: "_flags_str is a generator; here all that it gives." and "module_scope is a bool."
- symtable-memo: "Later calls give the same objects: for a memo that only __call__ has filled (each entry leads to the object of its table and file), and one identity is one table." This is the hypothesis Sound C h and C r.key = r of ChildrenAre.
- symtable-memo: "File names that are equal count as one name" (F has DecidableEq; the object keeps the first of them).
- symtable-lookup: "The type in the TypeError is its full name, with the module outside builtins and __main__" (%T).
- symtable-main: "args is a list of texts; open is open(name, 'rb')." The mode is in the meaning of Prog.openF, not an argument, so text mode cannot be told apart. Better: give openF the mode, as csym has 'exec'.

## Registry
- symtable-top-name also concerns SymbolTable.__repr__ and Symbol.is_local, symtable-private-method also __check_children, is_namespace and get_namespace: the yaml files list them, pyFns do not.

## Run on 3.15.2
Constants, order of _flags, both recorded bugs, unhashable file name and lookup name, a hash that raises KeyError, the same child object while it lives and a new one after it dies, both get_methods warnings, get_type for 10**4300 and -7. All as the model says.

## Not checked line by line
- Proofs were skimmed only; not built (a gate is using the tree). The proofs of Main.lean :136-292 were not read closely.
- UnicodeObj.unicodeRepr (its own rows).
- The difftest was read, not run; the helpers of corelibs_trace_files.py and corelibs_pstats.py were not read.

## Patterns
- The specifications are bit numbers and scope numbers, not the constants of the body: good.
- What a constructor chooses (weak or strong) and defaults of keywords get lost when the model takes the value as an explicit argument.
