import PyLean.Registry
import PyLean.CoreLibs.SelectMod.MapLaw
import PyLean.CoreLibs.SelectMod.SetLaw
import PyLean.CoreLibs.SelectMod.ReadyLaw

/-! Laws of Lib/selectors.py -/

namespace PyLean.CoreLibs.SelectMod
open PyLean.Registry
def lawWorld : String := "The mirrored bodies, the same as those of the rows, run in a world whose steps answer as Python does; that they do is an assumption, tested on CPython by difftest/corelibs_selectors_laws.py. The methods run each other's bodies: `_fileobj_to_fd`, `_fileobj_lookup` and the methods of the base class. A loop has more passes than it needs. "

def lawEntries : List Entry := [
  { id := "selectors-map-law", pyFile := "Lib/selectors.py", pyFns := ["_fileobj_to_fd", "_BaseSelectorImpl._fileobj_lookup", "_BaseSelectorImpl.register", "_BaseSelectorImpl.unregister", "_PollLikeSelector.register", "_PollLikeSelector.unregister", "_PollLikeSelector.modify"]
    statement := "A new selector over `poll`, `epoll` or `devpoll` and any calls of `register`, `unregister` and `modify`, one after the other and also after exceptions, with ints and objects as files, whose `fileno()` can give another number at each call or raise a ValueError, with any ints as events and any data, and with a lower selector that can refuse each call with any exception: the value or the class of the exception of each call and the map after it, in its order, are those of a finite map from numbers to keys (`Op.spec` in MapLaw.lean); and after each call the lower selector has exactly the numbers of the map, each with the events of its key, 1 for the bit 1 and 4 for the bit 2. An unknown file object is a ValueError or a KeyError, a number that is there a KeyError in `register`; a refused `register` changes nothing, a refused `modify` takes the key out, and an OSError in `unregister` is ignored."
    source := "Lib/selectors.py:21-43, 219-256, 340-383", status := .proven, prop := ``SelectorMap, thm := some ``selectorMap_proven
    notes := lawWorld ++ "Hypotheses: the comparison of the data in `modify` does not raise (without this it is false: selectors-modify-sync); events are ints; a call of the lower selector that raises leaves it without this number, as poll and epoll do; `fileno()` gives an int or raises a ValueError, and gives the same number during one call. `modify` does not check the events, and the finite map of this law does not either: selectors-modify-mask. Texts of the exceptions are in the rows. `selectorMap_wrong1` and `_wrong2` refute it for a `register` that leaves the key after an error and for an `unregister` that does not tell the lower selector. Not covered: `KqueueSelector`, where the read filter stays in the queue if adding the write filter fails (see the row of its `register`), and `BaseSelector.modify`, which no class of the module uses. Direct test: selectors-map-law." },
  { id := "selectors-sets-law", pyFile := "Lib/selectors.py", pyFns := ["_BaseSelectorImpl.modify", "SelectSelector.register", "SelectSelector.unregister"]
    statement := "A new `SelectSelector` and any calls of `register`, `unregister` and `modify`, as in selectors-map-law: the outcomes and the map are those of a finite map, where `modify` with other events is `unregister` and then `register`, so that events that are not valid take the key out and raise a ValueError; and after each call a number is in `_readers` if and only if its key has the bit 1 in its events, and in `_writers` if and only if it has the bit 2."
    source := "Lib/selectors.py:238-270, 284-301", status := .proven, prop := ``SelectorSets, thm := some ``selectorSets_proven
    notes := lawWorld ++ "Hypotheses: as in selectors-map-law, but there is no lower selector that refuses. The two sets are one function from numbers to two bits. `selectorSets_wrong` refutes it for an `unregister` that leaves the number in `_writers`. Direct test: selectors-sets-law." },
  { id := "selectors-select-law", pyFile := "Lib/selectors.py", pyFns := ["_PollLikeSelector.select", "EpollSelector.select"]
    statement := "For every map, every timeout and every answer of the lower selector: `select` gives for each number with events in the answer, in order, that is in the map, the pair of its key and the events `(2 if there is a bit other than 1, 1 if there is one other than 4) & key.events`, and nothing for a number that is not in the map; an InterruptedError gives an empty list, and any other exception goes on. So each pair has a registered key, and events that are among those of the key if these are 1, 2 or 3."
    source := "Lib/selectors.py:385-409, 435-463", status := .proven, prop := ``SelectGives, thm := some ``selectGives_proven
    notes := lawWorld ++ "Hypotheses: the lower selector gives a list of pairs of ints, or raises; comparing and rounding the timeout does not raise; the numbers of `_EVENT_READ` and `_EVENT_WRITE` are 1 and 4, as on Linux. How long the lower selector is told to wait is in the rows. The events can be 0, for a key that `modify` has given other events than 1, 2 and 3. `selectGives_wrong1` and `_wrong2` refute it for a function that asks twice for the bits other than 1, and for one that exchanges reading and writing. Not covered: `SelectSelector.select` and `KqueueSelector.select`, which are in their rows only. Direct test: selectors-select-law." },
  { id := "selectors-modify-mask", pyFile := "Lib/selectors.py", pyFns := ["_PollLikeSelector.modify"]
    statement := "`modify` of the poll-like selectors raises for events that are 0 or have another bit than 1 and 2."
    source := "Lib/selectors.py:361-383; Doc/library/selectors.rst:141-143", status := .refuted, prop := ``ModifyRejects, thm := some ``modifyRejects_refuted
    bug := some "corelibs-selectors-modify-mask"
    notes := "False: after `register(3, EVENT_READ)`, `modify(3, 0)` gives a key with the events 0. Known: python/cpython#160431, open." },
  { id := "selectors-modify-sync", pyFile := "Lib/selectors.py", pyFns := ["_PollLikeSelector.modify"]
    statement := "The lower selector always has the events of the keys, also if comparing the data of a key raises."
    source := "Lib/selectors.py:361-383", status := .refuted, prop := ``SelectorSync, thm := some ``selectorSync_refuted
    bug := some "corelibs-selectors-modify-sync"
    notes := "False: `modify` gives the new events to the lower selector before it compares the data; if that raises, the key keeps the old events." }]
end PyLean.CoreLibs.SelectMod
