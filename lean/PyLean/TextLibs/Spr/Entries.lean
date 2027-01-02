import PyLean.TextLibs.Spr.Wrong
import PyLean.TextLibs.Pun.Entries

/-! Lib/stringprep.py: the entries -/

namespace PyLean.TextLibs.Spr

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Pun (Law)
open PyLean.TextLibs.Spr (Ucd)

def SprByNumber : Prop := Law (ByOrd fun c => c ∈ [173, 847, 6150, 6155, 6156, 6157, 8203, 8204, 8205, 8288, 65279] ∨ within c 65024 65039) inB1 ∧ Law (ByOrd Never) inC4 ∧ Law (ByOrd fun c => within c 65529 65533) inC6 ∧ Law (ByOrd fun c => within c 12272 12283) inC7 ∧ Law (ByOrd fun c => c ∈ [832, 833, 8206, 8207] ∨ within c 8234 8238 ∨ within c 8298 8303) inC8 ∧ Law (ByOrd fun c => c = 917505 ∨ within c 917536 917631) inC9
theorem sprByNumber : SprByNumber := ⟨inB1_law, inC4_law, inC6_law, inC7_law, inC8_law, inC9_law⟩
def SprByCategory : Prop := (∀ u : Ucd, Law (ByChar (cs "category") fun c => u.cat c = cs "Cn" ∧ ¬within c 0xFDD0 0xFDEF ∧ c % 65536 ≠ 0xFFFE ∧ c % 65536 ≠ 0xFFFF) (inA1 u)) ∧ (∀ u : Ucd, Law (ByChar (cs "category") fun c => u.cat c = cs "Zs") (inC11C12 u)) ∧ (∀ u : Ucd, Law (ByChar (cs "category") fun c => u.cat c = cs "Zs" ∧ c ≠ 32) (inC12 u)) ∧ (∀ u : Ucd, Law (ByChar (cs "category") fun c => u.cat c = cs "Cc" ∨ Specials c) (inC21C22 u)) ∧ (∀ u : Ucd, Law (ByChar (cs "category") fun c => u.cat c = cs "Co") (inC3 u)) ∧ (∀ u : Ucd, Law (ByChar (cs "category") fun c => u.cat c = cs "Cs") (inC5 u)) ∧ (∀ u : Ucd, Law (ByChar (cs "bidirectional") fun c => u.bidi c = cs "R" ∨ u.bidi c = cs "AL") (inD1 u)) ∧ (∀ u : Ucd, Law (ByChar (cs "bidirectional") fun c => u.bidi c = cs "L") (inD2 u))
theorem sprByCategory : SprByCategory := ⟨inA1_law, inC11C12_law, inC12_law, inC21C22_law, inC3_law, inC5_law, inD1_law, inD2_law⟩
def SprControls : Prop := Law C11At inC11 ∧ (∀ u : Ucd, Law (C21At u) (inC21 u)) ∧ (∀ u : Ucd, Law (C22At u) (inC22 u))
theorem sprControls : SprControls := ⟨inC11_law, inC21_law, inC22_law⟩
def SprMapping : Prop := Law B3At mapB3 ∧ (∀ u : Ucd, Law (B2At u) (mapB2 u))
theorem sprMapping : SprMapping := ⟨mapB3_law, mapB2_law⟩

def sprFrame : String := " Limits that all entries of this file share: unicodedata.ucd_3_2_0 is a parameter: the laws hold for every database, whose category(c) and bidirectional(c) of a character and whose NFKC of a text may be anything; the real one is one of them. str.lower() is that of the database of Python itself. code is a text, bytes or a bytearray, or an object of another class that has no == of its own; an instance of a subclass of these three counts as one of its base class. No state is read or changed. Where a function asks ord(code) first: a text of one character and bytes or a bytearray of one byte have a number; of another length N they are a TypeError \"ord() expected a character, but string of length N found\", and an object of another class K is a TypeError \"ord() expected string of length 1, but K found\", with the name cut to 200 bytes of UTF-8. Where it asks category(code) first: only a text of one character has an answer; another text is a TypeError \"category(): argument must be a unicode character, not a string of length N\", and every other object, bytes too, a TypeError \"category() argument must be a unicode character, not K\", with the name cut to 50 bytes and None for NoneType; with bidirectional() the texts have this name instead. "
def sprTried : String := " Difftest: difftest/textlibs_idna.py: each function runs with characters and labels made for it, and with the real database 3.2.0 or with one whose answers are made at random."
end PyLean.TextLibs.Spr
namespace PyLean.TextLibs
open PyLean.Registry Spr

def sprEntries : List Entry := [
  { id := "stringprep-by-number", pyFile := "Lib/stringprep.py", pyFns := ["in_table_b1", "in_table_c4", "in_table_c6", "in_table_c7", "in_table_c8", "in_table_c9"]
    statement := "These functions ask ord(code) first, whose TypeError goes on, and answer True or False by the number c alone, of a byte too. in_table_b1: c is 173, 847, 6150, 6155, 6156, 6157, 8203, 8204, 8205, 8288 or 65279, or 65024 <= c <= 65039. in_table_c4: 0xFDD0 <= c <= 0xFDEF, or c > 0xFDEF and c modulo 65536 is 0xFFFE or 0xFFFF. in_table_c6: 65529 <= c <= 65533. in_table_c7: 12272 <= c <= 12283. in_table_c8: c is 832, 833, 8206 or 8207, or 8234 <= c <= 8238, or 8298 <= c <= 8303. in_table_c9: c is 917505, or 917536 <= c <= 917631."
    source := "Lib/stringprep.py:25-27, 427-431 and 438-455", status := .proven, prop := ``Spr.SprByNumber, thm := some ``Spr.sprByNumber
    notes := "Spr/Model.lean, Spr/Laws.lean. Wrong functions refuted (Spr/Wrong.lean): inB1_wrong1 to 4, inC4_wrong1 to 4, inC6_wrong1 to 4, inC7_wrong1 to 4, inC8_wrong1 to 4, inC9_wrong1 to 4." ++ sprFrame ++ sprTried },
  { id := "stringprep-by-category", pyFile := "Lib/stringprep.py", pyFns := ["in_table_a1", "in_table_c11_c12", "in_table_c12", "in_table_c21_c22", "in_table_c3", "in_table_c5", "in_table_d1", "in_table_d2"]
    statement := "These functions ask category(code) first, and the last two bidirectional(code), whose TypeError goes on, and answer True or False for the character c. in_table_a1: the category is 'Cn', and c is not one of 0xFDD0 to 0xFDEF and not 0xFFFE or 0xFFFF modulo 65536. in_table_c11_c12: it is 'Zs'. in_table_c12: it is 'Zs', and c is not the space. in_table_c21_c22: it is 'Cc', or c is one of the special characters 1757, 1807, 6158, 8204, 8205, 8232, 8233, 65279, 8288 to 8291, 8298 to 8303, 65529 to 65532 and 119155 to 119162. in_table_c3: it is 'Co'. in_table_c5: it is 'Cs'. in_table_d1: the direction is 'R' or 'AL'. in_table_d2: it is 'L'."
    source := "Lib/stringprep.py:18-22, 401-405, 411, 418-424, 434-435 and 458-463", status := .proven, prop := ``Spr.SprByCategory, thm := some ``Spr.sprByCategory
    notes := "Spr/Model.lean, Spr/Laws.lean. Wrong functions refuted (Spr/Wrong.lean): inA1_wrong1 to 4, inC11C12_wrong1 to 4, inC12_wrong1 to 4, inC21C22_wrong1 to 4, inC3_wrong1 to 4, inC5_wrong1 to 4, inD1_wrong1 to 4, inD2_wrong1 to 3." ++ sprFrame ++ sprTried },
  { id := "stringprep-controls", pyFile := "Lib/stringprep.py", pyFns := ["in_table_c11", "in_table_c21", "in_table_c22"]
    statement := "in_table_c11(code): True for the text ' ' and False for every other argument, of any class; nothing is an exception. in_table_c21(code): ord(code) is asked first. From 128 on the answer is False, and below the category is asked, and the answer is whether it is 'Cc'. in_table_c22(code): ord(code) is asked first. Below 128 the answer is False, and from there on it is True when the category is 'Cc' or c is one of the special characters of in_table_c21_c22, and else False. So for one byte b: in_table_c21 is False from 128 on and in_table_c22 is False below 128, and for the other bytes they raise the TypeError of category()."
    source := "Lib/stringprep.py:397-398 and 408-416", status := .proven, prop := ``Spr.SprControls, thm := some ``Spr.sprControls
    notes := "Spr/Model.lean, Spr/Laws.lean. Wrong functions refuted (Spr/Wrong.lean): inC11_wrong1 to 4, inC21_wrong1 to 3, inC22_wrong1 to 4." ++ sprFrame ++ sprTried },
  { id := "stringprep-mapping", pyFile := "Lib/stringprep.py", pyFns := ["map_table_b3", "map_table_b2"]
    statement := "map_table_b3(code): c = ord(code), whose TypeError goes on. When c is a key of b3_exceptions the answer is the text that stands there, for a byte too; else it is code.lower(): for a character the text of its small letters, and for bytes or a bytearray of one byte a new object of the same class, with A to Z made small. map_table_b2(a): al = map_table_b3(a), whose exception goes on. For bytes or a bytearray it is a TypeError \"normalize() argument 2 must be str, not bytes\" or \"... not bytearray\". b = NFKC(al), l is map_table_b3(ch) for each character ch of b, one behind the other, and c = NFKC(l). When b != c the answer is c, and else al, which is not normalized itself."
    source := "Lib/stringprep.py:30-394", status := .proven, prop := ``Spr.SprMapping, thm := some ``Spr.sprMapping
    notes := "Spr/Model.lean, Spr/Laws.lean. The table of 1388 exceptions stands in Spr/Table.lean. Wrong functions refuted (Spr/Wrong.lean): mapB3_wrong1 to 4, mapB2_wrong1 to 4." ++ sprFrame ++ sprTried }]
end PyLean.TextLibs
