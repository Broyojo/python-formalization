import PyLean.Registry
import PyLean.TextLibs.Mgr.BaseWrong

/-! The registry entries of Lib/multiprocessing/managers.py -/

namespace PyLean.TextLibs

open PyLean.Registry

private def mpMgrFrame : String := " Each call of the outside is in a log with its arguments, and may give or raise anything and change the attributes of self, as another thread can (Pdb/Out.lean). An attribute that is looked up is the call \".name\", a method the call \"name\". The outside is: the connection, the objects of the user, dir(), getattr(), and callable() and type() of an object, and for the function that calls them convert_to_error and all_methods, each of which has its own law in one of these entries. Limits that these entries of the module share: str(), repr() and format() of an object give a text; callable() gives a bool; an exception as a value has a mark of its own with its text and the names of its classes, and where it is iterated, compared or asked for an attribute this is a call of the outside; an object that is iterated has no __len__ and no __length_hint__ that is written in Python, which list() would ask; a class is known by its name. An __eq__ or __hash__ of a key of its own is left out, by the hypothesis Usual (Sx/Usual.lean) of each law. Exceptions are known by the names of their classes and their text. A loop has a limit n of turns, and where a law has one it says that more turns do not change a result that is not the limit."

def mpMgrEntries : List Entry := [
  { id := "mpmanagers-pickle", pyFile := "Lib/multiprocessing/managers.py", pyFns := ["reduce_array", "rebuild_as_list", "Token.__init__", "Token.__getstate__", "Token.__setstate__", "Token.__repr__"]
    statement := "reduce_array(a) is the new pair (array.array, (a.typecode, a.tobytes())), where array.array is not called. rebuild_as_list(obj) is the new pair (list, (l,)) with a new list l of the members of obj, in one step: an obj with a __len__() of its own, which list() asks behind iter(obj), is left out, and the views of a dict, for which the function is registered, are not asked; what is not iterable is a TypeError, and an exception of the iterable goes out. Token(typeid, address, id) keeps the three in their order. __getstate__() is a new triple of them. __setstate__(state) takes state apart into exactly three, by iter() for an object, and only then keeps them, so that an error leaves the three as they were. __repr__() is \"<name>(typeid=<r>, address=<r>, id=<r>)\" with the name of the class of self and repr() of the three; each one is made a text before the next is read. A slot that is not set is an AttributeError with the full name of the class of self, its module too, and the name of the slot."
    source := "Lib/multiprocessing/managers.py:48-82", status := .proven
    prop := ``Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Mp.Mgr.MgrPickleHere, thm := some ``Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Mp.Mgr.mgrPickleHere
    notes := "6 conjuncts of MgrPickleHere (Mgr/BaseWrong.lean, laws in Mgr/Base.lean), each with an iff that the law leaves one result. Wrong functions refuted: 4, 4, 3, 4, 4, 4, in the order of pyFns." ++ mpMgrFrame },
  { id := "mpmanagers-messages", pyFile := "Lib/multiprocessing/managers.py", pyFns := ["dispatch", "convert_to_error", "RemoteError.__str__"]
    statement := "dispatch(c, id, methodname, args=(), kwds={}) sends (id, methodname, args, kwds) once by c.send, and then takes the answer of c.recv() apart into kind and result. When kind equals '#RETURN' it gives result; else it raises what convert_to_error(kind, result) gives, a TypeError when this is no exception. convert_to_error(kind, result) is result for '#ERROR'. For '#TRACEBACK' and '#UNSERIALIZABLE' a result that is no text is a TypeError with its repr, the kind and its type; else it is a new RemoteError(result), or RemoteError('Unserializable message: ' + result + a line feed). Any other kind is a new ValueError with the repr of kind, which is given and not raised. RemoteError.__str__() is a line feed, 75 dashes, a line feed, str(args[0]) and 75 dashes, and an IndexError without arguments."
    source := "Lib/multiprocessing/managers.py:86-116", status := .proven
    prop := ``Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Mp.Mgr.MgrMessageHere, thm := some ``Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Mp.Mgr.mgrMessageHere
    notes := "3 conjuncts of MgrMessageHere (Mgr/BaseWrong.lean, laws in Mgr/Base.lean), each with an iff that the law leaves one result. Wrong functions refuted: 5, 5, 4, in the order of pyFns. Limits: a kind is no exception, and the result of a '#TRACEBACK' or '#UNSERIALIZABLE' message, which the server makes a text, is no exception either. The text of a new RemoteError as a value is what its __str__ gives." ++ mpMgrFrame },
  { id := "mpmanagers-methods", pyFile := "Lib/multiprocessing/managers.py", pyFns := ["all_methods", "public_methods"]
    statement := "all_methods(obj) is a new list of those names of dir(obj), in their order, for which getattr(obj, name) can be called; each attribute is read once, and its exception goes out. public_methods(obj) is a new list of those names of all_methods(obj), in their order, whose first character is not _; an empty name is an IndexError."
    source := "Lib/multiprocessing/managers.py:122-137", status := .proven
    prop := ``Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Mp.Mgr.MgrMethodsHere, thm := some ``Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Mp.Mgr.mgrMethodsHere
    notes := "2 conjuncts of MgrMethodsHere (Mgr/BaseWrong.lean, laws in Mgr/Base.lean), each with an iff that the law leaves one result. Wrong functions refuted: 4, 4, in the order of pyFns. What dir() gives is a list of texts, as Python itself makes sure." ++ mpMgrFrame }]

end PyLean.TextLibs
