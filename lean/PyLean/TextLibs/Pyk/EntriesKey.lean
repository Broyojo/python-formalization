import PyLean.TextLibs.Pyk.WrongPyk
import PyLean.TextLibs.Cii.Entries
import PyLean.TextLibs.Pyk.WrongPyk1
import PyLean.TextLibs.Pyk.WrongPyk2
import PyLean.TextLibs.Pyk.WrongPyk3
import PyLean.TextLibs.Pyk.WrongPyk4
import PyLean.TextLibs.Pyk.WrongPyk5

/-! Lib/_pyrepl/keymap.py: the entry -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli
def PyreplKeys : Prop := Law (fun p : TextLibs.Bd.T × Int => PkOne p.1 p.2) (fun p => pkOne p.1 p.2) ∧ Law PkKeys pkKeys
theorem pyreplKeys : PyreplKeys := ⟨law pkOne_iff, law pkKeys_iff⟩

def pkKeyFrame : String := " Limits: key is a text and s an int; keys is a text or something without a length, and a list, a tuple or a bytes that is not empty is not covered. The character tables of lower(), isdigit() and int() are those of the Unicode version of 3.15.2. An exception is known by its class names and its text. "
def pkKeyTried : String := " Difftest: difftest/textlibs_pyreplsmall.py: the real functions run on texts and places made at random, and the model must give the same outcome."
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
namespace PyLean.TextLibs
open PyLean.Registry Pdb.Out.Dt.Ut Pdb.Out.Dt.Ut.Sl.Sk Pdb.Out.Dt.Ut.Sl.Sk.Wh Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

def pkKeyEntries : List Entry := [
  { id := "pyrepl-keys", pyFile := "Lib/_pyrepl/keymap.py", pyFns := ["_parse_single_key_sequence", "parse_keys"]
    statement := "_parse_single_key_sequence(key, s): a tuple of a new list of texts and the place after them. From the place s on, \\C- and \\M- are taken first, each at most once and in any order, and then one key: a character that is no backslash as it is; after a backslash, where the letter may be small or great, \\ ' \" a b e f n r t v as in _escapes; a digit begins key[s+1:s+4], which int(.., 8) reads; x, and then int(key[s+2:s+4], 16); <name>, where the name in small letters is looked up in _keynames. So for the number three characters are taken with \\1 and two with \\x, and an int that no character has, or a text that int() refuses, is the ValueError of chr() or int(). With \\C- a key of one character becomes chr(ord(key) & 31), 'left' and 'right' become 'ctrl left' and 'ctrl right', and another name is the KeySpecError '\\C- followed by invalid key'; so is a \\C- at the end of the text. With \\M- the list is the escape character and then the key; at the end of the text the key is then the empty text. A KeySpecError with the place and the repr() of the whole text comes for a \\C or \\M without a '-', for a second one, for a \\< without a '>', for a name that is not known and for another character after the backslash. Where the text ends too early to look at a character, an IndexError 'string index out of range' comes: after a single backslash, and for \\C and \\M. For s at the end or after it the list has one empty text and the place is s; a negative s counts from the end, as in key[s]. parse_keys(keys): a new list of all keys of the text, one sequence after the other from the place 0 on; the empty list for an empty text, tuple, list or bytes; a TypeError for None, a number and the like, which have no len()."
    source := "Lib/_pyrepl/keymap.py:108-194", status := .proven, prop := ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.PyreplKeys, thm := some ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.pyreplKeys
    notes := "Pyk/Model.lean. Wrong functions refuted (Pyk/WrongPyk1.lean): pkOne_wrong1 to 14, pkKeys_wrong1 to 6." ++ utFrame ++ whFrame ++ pkKeyFrame ++ pkKeyTried }
]
end PyLean.TextLibs
