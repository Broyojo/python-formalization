import PyLean.TextLibs.Esf.WrongEsf
import PyLean.TextLibs.Cp.Entries
import PyLean.TextLibs.Esf.WrongEsf1
import PyLean.TextLibs.Esf.WrongEsf2

/-! Lib/encodings/__init__.py: the entry of search_function() -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli
def EncodingsSearchFunction : Prop := Law EsfSearch esfSearch
theorem encodingsSearchFunction : EncodingsSearchFunction := law esfSearch_iff

def esfFrame : String := " Limits of this entry: the dicts _cache and _aliases of the module, the module that is imported, its functions and what they give are objects of the outside. What the body looks up, sets or calls is asked, in this order, with its arguments, and the answers may be anything and may be exceptions of any kind. So the law says what is done with the two dicts, and not that a dict gives back what was put into it. normalize_encoding(), which has an entry of its own, __import__(), isinstance(entry, codecs.CodecInfo), callable() of an object and codecs.CodecInfo() are such calls too. An exception of any step goes on, and what would come after it is not done, unless the entry says otherwise. An exception is known by its class names and its text. Two equal texts are one object here: _unknown is told by its text '--unknown--', which the module never puts into _cache as a value. A list that getregentry() gives is changed in place by the += of the body, so that the list of the module is longer afterwards; the law gives the arguments of CodecInfo() and not this. "
def esfTried : String := " Difftest: difftest/textlibs_encsearch.py: the real function runs with the dicts, the import, the module and its functions as stand-ins that write down each question and give or raise something made at random. The model gets the same answers and must make the same calls and give the same outcome."
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
namespace PyLean.TextLibs
open PyLean.Registry Pdb.Out.Dt.Ut Pdb.Out.Dt.Ut.Sl.Sk Pdb.Out.Dt.Ut.Sl.Sk.Wh Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

def esfEntries : List Entry := [
  { id := "encodings-search-function", pyFile := "Lib/encodings/__init__.py", pyFns := ["search_function"]
    statement := "search_function(encoding): what _cache.get(encoding, '--unknown--') gives, when it is not this text; that is None for a name that was looked for in vain. Else, with norm = normalize_encoding(encoding) and a = _aliases.get(norm) or, when this is not true, _aliases.get(norm with '_' for each '.'), the names a and norm are tried in this order, or norm alone when a is None. A name that is empty or has a '.' is passed over; for each other one __import__('encodings.' + name, fromlist=['*'], level=0) is called, and an ImportError of it lets the next name be tried. The first module that is imported is mod, and its name, as it was tried, is modname. When there is none, or mod has no getregentry (an AttributeError when it is read; the next name is not tried then), _cache[encoding] = None and the answer is None. Else entry = mod.getregentry(), whose own exceptions go on, also an ImportError or an AttributeError. An entry for which isinstance(entry, codecs.CodecInfo) is true is taken as it is. Of another one the length is asked: when it is not from 4 to 7, a CodecRegistryError 'module \"NAME\" (FILE) failed to register', where NAME is str(mod.__name__) and FILE is str(mod.__file__). A CodecRegistryError 'incompatible codecs in module \"NAME\" (FILE)' when entry[0] or entry[1] cannot be called, or when one of entry[2] to entry[5] that is there is not None and cannot be called. CodecRegistryError is a LookupError and a SystemError. Then, when the entry has less than seven members or entry[6] is None, None is put behind it until it has six and then what stands behind the first dot of mod.__name__, an IndexError \"list index out of range\" when it has no dot; and entry = codecs.CodecInfo(*entry). So an entry of seven members with None as the last gives CodecInfo() eight arguments, which the real class refuses with a TypeError. Then _cache[encoding] = entry, and each time before something is put into _cache it is emptied when it has 500 names or more. Then mod.getaliases(), and for each alias in it that is not in _aliases, _aliases[alias] = modname; an AttributeError of reading or calling getaliases is no matter. An exception in this last part comes out, but entry is in the cache then. The answer is entry."
    source := "Lib/encodings/__init__.py:68-154", status := .proven, prop := ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.EncodingsSearchFunction, thm := some ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.encodingsSearchFunction
    notes := "Esf/Model.lean. Wrong functions refuted (Esf/WrongEsf1.lean, Esf/WrongEsf2.lean): esfSearch_wrong1 to 15, esfAlias_wrong1 to 2, esfFind_wrong1 to 3, esfTurn_wrong1 to 3, esfMade_wrong1 to 10, esfNamed_wrong1 to 3, esfStore_wrong1 to 3, esfMore_wrong1 to 4." ++ utFrame ++ whFrame ++ esfFrame ++ esfTried }
]
end PyLean.TextLibs
