# Review CO: Lib/asyncio small modules and graph.py, 44 rows, 44 FAITHFUL, 0 HOLLOW

## To mend, not HOLLOW
- aiofh-source, `source`: DEBUG_STACK_DEPTH is Lib/asyncio/constants.py:16, not :13 (13-15 are its comment).
- aioco-is: the warning text holds the value of warnings._DEPRECATED_MSG; cite Lib/_py_warnings.py:873. The model has the text fixed, the body reads the attribute.
- aiogr-show: say that with the default depth print_call_graph() lists its own frame ("File .../graph.py, line 279, in print_call_graph()", seen on 3.15.2). The law is right (depth unchanged to format_call_graph()).
- aiogr-build: say that a native async generator has no cr_frame, so the ag_await branch would be an AttributeError for it. The law mirrors the body. By reading, a native coroutine's cr_await gives an asend object, which has no ag_await, so ordinary code does not get there.

## Least sure
- _task_repr_info: the list is an object of the outside; `info[0] = ...` and insert() are logged calls. Places and texts are fixed, but no conjunct gives the final list, and a list by value is NOT THE SHAPE when it becomes 'cancelling'. The frame names it. A conjunct for a plain list of texts would settle it.
- _build_graph_for_future: one level for each call; the inner graphs are answers of the same function, which has the same law. Accepted as recursion by contract.
- _feed_data_to_buffered_proto: a bytearray or memoryview as buffer is an object; what `buf[:n] = x` does to its bytes is not computed. Order, slices and sizes are fixed.
- _future_repr, _task_repr: the guard of recursive_repr() is a Bool argument. That the key is (id, thread) and is taken away after an exception is the affair of Lib/reprlib.py.

## Missing limits (exotic)
- A Future-like object with a _state text of its own is NOT THE SHAPE (named in the notes of aiobf-repr, not in the statement).
- `python -O` drops the assert of _format_coroutine; not said.
- A co_filename that is an object: its hash() and == in the set `checked` are not in the log (the general frame covers hash()).

## CPython behaviour that main has changed already (no new bug found)
main read with gh api: graph, base_futures, base_tasks, coroutines, format_helpers, protocols.
- graph.py:66 cr_frame of an async generator: ag_frame on main.
- graph.py:155 depth: on main frames are skipped after the task boundary is found (gh-161124).
- graph.py:279 own frame in print_call_graph(): depth + 1 on main (gh-156327).
- base_tasks.py:73 line numbers of a traceback come from f_lineno: tb_lineno on main.

## Checks run on 3.15.2 (one small script)
_format_callbacks with 0 to 4; partial of a partial; StopIteration of iter(args) and of iter(items()) goes on as it is; pickling of both exceptions; feed with a buffer of 2 and a memoryview; capture limits 0.0, nan, 1.5, True, 'a', (1,); format with limits None, 1, -1, 0; repr and stacks of tasks that are cancelling, finished or failed; __getattr__ on Linux; the deprecation text. All as the entries say.

## Easy bodies
18: the 14 empty methods (each has its own row of the table and is quantified over it; the 3 wrong functions are for data_received only), iscoroutinefunction, _iscoroutinefunction, LimitOverrunError.__init__, print_call_graph.

## Not checked
- No build, audit or difftest was run; the proofs were read, not checked, and the difftest percentages are the author's.
- The shared base (Cp/Base, Sk/Plus, Wh, Ut, Sl) was read in part only: loops, try, with, for, join, repr, comparison.
- The win32 branches of __getattr__ against a real Windows.
- main's __init__, exceptions, mixins and threads. No other row that already counts was reviewed.
