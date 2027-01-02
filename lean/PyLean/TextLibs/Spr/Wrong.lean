import PyLean.TextLibs.Spr.Laws

/-! Lib/stringprep.py: wrong functions that the laws refuse -/

namespace PyLean.TextLibs.Spr

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)
open PyLean.TextLibs.Pun (Ex Res typeE cut Law)

/-- p obeys the law for each database, and q is another function. -/
theorem wrongU {α β : Type} {At : Ucd → α → β → Prop} {p q : Ucd → α → β} (h : ∀ u, Law (At u) (p u)) (u : Ucd) (a : α) (d : q u a ≠ p u a) : ¬∀ u, Law (At u) (q u) := fun k => Pun.wrong (h u) a d (k u)
/-- An exception becomes False. -/
def calm (r : Res Bool) : Res Bool := match r with | .error _ => .ok false | r => r
/-- No character is in the table. -/
def nobody (r : Res Bool) : Res Bool := r.map fun _ => false
/-- A database in which a character has the category and the direction that the tests need -/
def uW : Ucd := ⟨fun c => cs (if c = 32 ∨ c = 160 then "Zs" else if c = 10 ∨ c = 133 then "Cc" else if c = 0xE000 then "Co" else if c = 0xD800 then "Cs" else if c = 97 then "Ll" else "Cn"),
  fun c => cs (if c = 0x5D0 then "R" else if c = 0x627 then "AL" else if c = 97 then "L" else "ON"), fun t => if t = [0x2126] then [0x3A9] else t⟩

/-- The last character of a range is left out. -/
theorem inB1_wrong1 : ¬Law (ByOrd (fun c => c ∈ [173, 847, 6150, 6155, 6156, 6157, 8203, 8204, 8205, 8288, 65279] ∨ within c 65024 65039)) (fun a => if a = .chr 65039 then .ok false else inB1 a) := Pun.wrong inB1_law (.chr 65039) (by decide)
/-- The range goes on for one character. -/
theorem inB1_wrong2 : ¬Law (ByOrd (fun c => c ∈ [173, 847, 6150, 6155, 6156, 6157, 8203, 8204, 8205, 8288, 65279] ∨ within c 65024 65039)) (fun a => if a = .chr 65040 then .ok true else inB1 a) := Pun.wrong inB1_law (.chr 65040) (by decide)
/-- What ord() refuses is not in the table. -/
theorem inB1_wrong3 : ¬Law (ByOrd (fun c => c ∈ [173, 847, 6150, 6155, 6156, 6157, 8203, 8204, 8205, 8288, 65279] ∨ within c 65024 65039)) (fun a => calm (inB1 a)) := Pun.wrong inB1_law (.text 2) (by decide)
theorem inB1_wrong4 : ¬Law (ByOrd (fun c => c ∈ [173, 847, 6150, 6155, 6156, 6157, 8203, 8204, 8205, 8288, 65279] ∨ within c 65024 65039)) (fun a => nobody (inB1 a)) := Pun.wrong inB1_law (.chr 173) (by decide)
/-- The last character of a range is left out. -/
theorem inC4_wrong1 : ¬Law (ByOrd Never) (fun a => if a = .chr 65007 then .ok false else inC4 a) := Pun.wrong inC4_law (.chr 65007) (by decide)
/-- The range goes on for one character. -/
theorem inC4_wrong2 : ¬Law (ByOrd Never) (fun a => if a = .chr 65008 then .ok true else inC4 a) := Pun.wrong inC4_law (.chr 65008) (by decide)
/-- What ord() refuses is not in the table. -/
theorem inC4_wrong3 : ¬Law (ByOrd Never) (fun a => calm (inC4 a)) := Pun.wrong inC4_law (.text 2) (by decide)
theorem inC4_wrong4 : ¬Law (ByOrd Never) (fun a => nobody (inC4 a)) := Pun.wrong inC4_law (.chr 65534) (by decide)
/-- The last character of a range is left out. -/
theorem inC6_wrong1 : ¬Law (ByOrd (fun c => within c 65529 65533)) (fun a => if a = .chr 65533 then .ok false else inC6 a) := Pun.wrong inC6_law (.chr 65533) (by decide)
/-- The range goes on for one character. -/
theorem inC6_wrong2 : ¬Law (ByOrd (fun c => within c 65529 65533)) (fun a => if a = .chr 65534 then .ok true else inC6 a) := Pun.wrong inC6_law (.chr 65534) (by decide)
/-- What ord() refuses is not in the table. -/
theorem inC6_wrong3 : ¬Law (ByOrd (fun c => within c 65529 65533)) (fun a => calm (inC6 a)) := Pun.wrong inC6_law (.text 2) (by decide)
theorem inC6_wrong4 : ¬Law (ByOrd (fun c => within c 65529 65533)) (fun a => nobody (inC6 a)) := Pun.wrong inC6_law (.chr 65529) (by decide)
/-- The last character of a range is left out. -/
theorem inC7_wrong1 : ¬Law (ByOrd (fun c => within c 12272 12283)) (fun a => if a = .chr 12283 then .ok false else inC7 a) := Pun.wrong inC7_law (.chr 12283) (by decide)
/-- The range goes on for one character. -/
theorem inC7_wrong2 : ¬Law (ByOrd (fun c => within c 12272 12283)) (fun a => if a = .chr 12284 then .ok true else inC7 a) := Pun.wrong inC7_law (.chr 12284) (by decide)
/-- What ord() refuses is not in the table. -/
theorem inC7_wrong3 : ¬Law (ByOrd (fun c => within c 12272 12283)) (fun a => calm (inC7 a)) := Pun.wrong inC7_law (.text 2) (by decide)
theorem inC7_wrong4 : ¬Law (ByOrd (fun c => within c 12272 12283)) (fun a => nobody (inC7 a)) := Pun.wrong inC7_law (.chr 12272) (by decide)
/-- The last character of a range is left out. -/
theorem inC8_wrong1 : ¬Law (ByOrd (fun c => c ∈ [832, 833, 8206, 8207] ∨ within c 8234 8238 ∨ within c 8298 8303)) (fun a => if a = .chr 8303 then .ok false else inC8 a) := Pun.wrong inC8_law (.chr 8303) (by decide)
/-- The range goes on for one character. -/
theorem inC8_wrong2 : ¬Law (ByOrd (fun c => c ∈ [832, 833, 8206, 8207] ∨ within c 8234 8238 ∨ within c 8298 8303)) (fun a => if a = .chr 8304 then .ok true else inC8 a) := Pun.wrong inC8_law (.chr 8304) (by decide)
/-- What ord() refuses is not in the table. -/
theorem inC8_wrong3 : ¬Law (ByOrd (fun c => c ∈ [832, 833, 8206, 8207] ∨ within c 8234 8238 ∨ within c 8298 8303)) (fun a => calm (inC8 a)) := Pun.wrong inC8_law (.text 2) (by decide)
theorem inC8_wrong4 : ¬Law (ByOrd (fun c => c ∈ [832, 833, 8206, 8207] ∨ within c 8234 8238 ∨ within c 8298 8303)) (fun a => nobody (inC8 a)) := Pun.wrong inC8_law (.chr 832) (by decide)
/-- The last character of a range is left out. -/
theorem inC9_wrong1 : ¬Law (ByOrd (fun c => c = 917505 ∨ within c 917536 917631)) (fun a => if a = .chr 917631 then .ok false else inC9 a) := Pun.wrong inC9_law (.chr 917631) (by decide)
/-- The range goes on for one character. -/
theorem inC9_wrong2 : ¬Law (ByOrd (fun c => c = 917505 ∨ within c 917536 917631)) (fun a => if a = .chr 917632 then .ok true else inC9 a) := Pun.wrong inC9_law (.chr 917632) (by decide)
/-- What ord() refuses is not in the table. -/
theorem inC9_wrong3 : ¬Law (ByOrd (fun c => c = 917505 ∨ within c 917536 917631)) (fun a => calm (inC9 a)) := Pun.wrong inC9_law (.text 2) (by decide)
theorem inC9_wrong4 : ¬Law (ByOrd (fun c => c = 917505 ∨ within c 917536 917631)) (fun a => nobody (inC9 a)) := Pun.wrong inC9_law (.chr 917505) (by decide)
/-- The table C.5 -/
theorem inC3_wrong1 : ¬∀ u, Law (ByChar (cs "category") fun c => u.cat c = cs "Co") (inC5 u) := wrongU inC3_law uW (.chr 57344) (by decide)
/-- An argument that is no character is not in the table. -/
theorem inC3_wrong2 : ¬∀ u, Law (ByChar (cs "category") fun c => u.cat c = cs "Co") (fun a => calm (inC3 u a)) := wrongU (q := fun u a => calm (inC3 u a)) inC3_law uW (.other (cs "int")) (by decide)
theorem inC3_wrong3 : ¬∀ u, Law (ByChar (cs "category") fun c => u.cat c = cs "Co") (fun a => nobody (inC3 u a)) := wrongU (q := fun u a => nobody (inC3 u a)) inC3_law uW (.chr 57344) (by decide)
/-- The table C.3 -/
theorem inC5_wrong1 : ¬∀ u, Law (ByChar (cs "category") fun c => u.cat c = cs "Cs") (inC3 u) := wrongU inC5_law uW (.chr 55296) (by decide)
/-- An argument that is no character is not in the table. -/
theorem inC5_wrong2 : ¬∀ u, Law (ByChar (cs "category") fun c => u.cat c = cs "Cs") (fun a => calm (inC5 u a)) := wrongU (q := fun u a => calm (inC5 u a)) inC5_law uW (.other (cs "int")) (by decide)
theorem inC5_wrong3 : ¬∀ u, Law (ByChar (cs "category") fun c => u.cat c = cs "Cs") (fun a => nobody (inC5 u a)) := wrongU (q := fun u a => nobody (inC5 u a)) inC5_law uW (.chr 55296) (by decide)
/-- The table without the space -/
theorem inC11C12_wrong1 : ¬∀ u, Law (ByChar (cs "category") fun c => u.cat c = cs "Zs") (inC12 u) := wrongU inC11C12_law uW (.chr 32) (by decide)
/-- An argument that is no character is not in the table. -/
theorem inC11C12_wrong2 : ¬∀ u, Law (ByChar (cs "category") fun c => u.cat c = cs "Zs") (fun a => calm (inC11C12 u a)) := wrongU (q := fun u a => calm (inC11C12 u a)) inC11C12_law uW (.other (cs "int")) (by decide)
theorem inC11C12_wrong3 : ¬∀ u, Law (ByChar (cs "category") fun c => u.cat c = cs "Zs") (fun a => nobody (inC11C12 u a)) := wrongU (q := fun u a => nobody (inC11C12 u a)) inC11C12_law uW (.chr 32) (by decide)
/-- The table with the space -/
theorem inC12_wrong1 : ¬∀ u, Law (ByChar (cs "category") fun c => u.cat c = cs "Zs" ∧ c ≠ 32) (inC11C12 u) := wrongU inC12_law uW (.chr 32) (by decide)
/-- An argument that is no character is not in the table. -/
theorem inC12_wrong2 : ¬∀ u, Law (ByChar (cs "category") fun c => u.cat c = cs "Zs" ∧ c ≠ 32) (fun a => calm (inC12 u a)) := wrongU (q := fun u a => calm (inC12 u a)) inC12_law uW (.other (cs "int")) (by decide)
theorem inC12_wrong3 : ¬∀ u, Law (ByChar (cs "category") fun c => u.cat c = cs "Zs" ∧ c ≠ 32) (fun a => nobody (inC12 u a)) := wrongU (q := fun u a => nobody (inC12 u a)) inC12_law uW (.chr 160) (by decide)
/-- None is called NoneType. -/
theorem inC3_wrong4 : ¬∀ u, Law (ByChar (cs "category") fun c => u.cat c = cs "Co") (fun a => if a = .other noneT then .error (typeE (cs "category() argument must be a unicode character, not NoneType")) else inC3 u a) := wrongU (q := fun u a => if a = .other noneT then .error (typeE (cs "category() argument must be a unicode character, not NoneType")) else inC3 u a) inC3_law uW (.other noneT) (by decide)
/-- None is called NoneType. -/
theorem inC5_wrong4 : ¬∀ u, Law (ByChar (cs "category") fun c => u.cat c = cs "Cs") (fun a => if a = .other noneT then .error (typeE (cs "category() argument must be a unicode character, not NoneType")) else inC5 u a) := wrongU (q := fun u a => if a = .other noneT then .error (typeE (cs "category() argument must be a unicode character, not NoneType")) else inC5 u a) inC5_law uW (.other noneT) (by decide)
/-- None is called NoneType. -/
theorem inC11C12_wrong4 : ¬∀ u, Law (ByChar (cs "category") fun c => u.cat c = cs "Zs") (fun a => if a = .other noneT then .error (typeE (cs "category() argument must be a unicode character, not NoneType")) else inC11C12 u a) := wrongU (q := fun u a => if a = .other noneT then .error (typeE (cs "category() argument must be a unicode character, not NoneType")) else inC11C12 u a) inC11C12_law uW (.other noneT) (by decide)
/-- None is called NoneType. -/
theorem inC12_wrong4 : ¬∀ u, Law (ByChar (cs "category") fun c => u.cat c = cs "Zs" ∧ c ≠ 32) (fun a => if a = .other noneT then .error (typeE (cs "category() argument must be a unicode character, not NoneType")) else inC12 u a) := wrongU (q := fun u a => if a = .other noneT then .error (typeE (cs "category() argument must be a unicode character, not NoneType")) else inC12 u a) inC12_law uW (.other noneT) (by decide)
/-- The table D.2 -/
theorem inD1_wrong1 : ¬∀ u, Law (ByChar (cs "bidirectional") fun c => u.bidi c = cs "R" ∨ u.bidi c = cs "AL") (inD2 u) := wrongU inD1_law uW (.chr 97) (by decide)
/-- An argument that is no character is not in the table. -/
theorem inD1_wrong2 : ¬∀ u, Law (ByChar (cs "bidirectional") fun c => u.bidi c = cs "R" ∨ u.bidi c = cs "AL") (fun a => calm (inD1 u a)) := wrongU (q := fun u a => calm (inD1 u a)) inD1_law uW (.other (cs "int")) (by decide)
theorem inD1_wrong3 : ¬∀ u, Law (ByChar (cs "bidirectional") fun c => u.bidi c = cs "R" ∨ u.bidi c = cs "AL") (fun a => nobody (inD1 u a)) := wrongU (q := fun u a => nobody (inD1 u a)) inD1_law uW (.chr 1488) (by decide)
/-- Only R is asked for. -/
theorem inD1_wrong4 : ¬∀ u, Law (ByChar (cs "bidirectional") fun c => u.bidi c = cs "R" ∨ u.bidi c = cs "AL") (fun a => if a = .chr 0x627 then .ok false else inD1 u a) := wrongU (q := fun u a => if a = .chr 0x627 then .ok false else inD1 u a) inD1_law uW (.chr 0x627) (by decide)
/-- The table D.1 -/
theorem inD2_wrong1 : ¬∀ u, Law (ByChar (cs "bidirectional") fun c => u.bidi c = cs "L") (inD1 u) := wrongU inD2_law uW (.chr 97) (by decide)
/-- An argument that is no character is not in the table. -/
theorem inD2_wrong2 : ¬∀ u, Law (ByChar (cs "bidirectional") fun c => u.bidi c = cs "L") (fun a => calm (inD2 u a)) := wrongU (q := fun u a => calm (inD2 u a)) inD2_law uW (.other (cs "int")) (by decide)
theorem inD2_wrong3 : ¬∀ u, Law (ByChar (cs "bidirectional") fun c => u.bidi c = cs "L") (fun a => nobody (inD2 u a)) := wrongU (q := fun u a => nobody (inD2 u a)) inD2_law uW (.chr 97) (by decide)
/-- Without the characters of ASCII -/
theorem inC21C22_wrong1 : ¬∀ u, Law (ByChar (cs "category") fun c => u.cat c = cs "Cc" ∨ Specials c) (inC22 u) := wrongU inC21C22_law uW (.chr 10) (by decide)
/-- An argument that is no character is not in the table. -/
theorem inC21C22_wrong2 : ¬∀ u, Law (ByChar (cs "category") fun c => u.cat c = cs "Cc" ∨ Specials c) (fun a => calm (inC21C22 u a)) := wrongU (q := fun u a => calm (inC21C22 u a)) inC21C22_law uW (.other (cs "int")) (by decide)
theorem inC21C22_wrong3 : ¬∀ u, Law (ByChar (cs "category") fun c => u.cat c = cs "Cc" ∨ Specials c) (fun a => nobody (inC21C22 u a)) := wrongU (q := fun u a => nobody (inC21C22 u a)) inC21C22_law uW (.chr 10) (by decide)
/-- The category alone counts. -/
theorem inC21C22_wrong4 : ¬∀ u, Law (ByChar (cs "category") fun c => u.cat c = cs "Cc" ∨ Specials c) (fun a => do return (← category u a) = cs "Cc") := wrongU (q := fun u a => do return (← category u a) = cs "Cc") inC21C22_law uW (.chr 0x6DD) (by decide)
/-- The category alone counts. -/
theorem inA1_wrong1 : ¬∀ u, Law (ByChar (cs "category") fun c => u.cat c = cs "Cn" ∧ ¬within c 0xFDD0 0xFDEF ∧ c % 65536 ≠ 0xFFFE ∧ c % 65536 ≠ 0xFFFF) (fun a => do return (← category u a) = cs "Cn") := wrongU (q := fun u a => do return (← category u a) = cs "Cn") inA1_law uW (.chr 0xFDD0) (by decide)
/-- Only U+FFFE and U+FFFF are left out, and not those of the other planes. -/
theorem inA1_wrong2 : ¬∀ u, Law (ByChar (cs "category") fun c => u.cat c = cs "Cn" ∧ ¬within c 0xFDD0 0xFDEF ∧ c % 65536 ≠ 0xFFFE ∧ c % 65536 ≠ 0xFFFF) (fun a => if a = .chr 0x1FFFE then .ok true else inA1 u a) := wrongU (q := fun u a => if a = .chr 0x1FFFE then .ok true else inA1 u a) inA1_law uW (.chr 0x1FFFE) (by decide)
/-- ord() is asked first, whose TypeError has another text. -/
theorem inA1_wrong3 : ¬∀ u, Law (ByChar (cs "category") fun c => u.cat c = cs "Cn" ∧ ¬within c 0xFDD0 0xFDEF ∧ c % 65536 ≠ 0xFFFE ∧ c % 65536 ≠ 0xFFFF) (fun a => do let _ ← ord a; inA1 u a) := wrongU (q := fun u a => do let _ ← ord a; inA1 u a) inA1_law uW (.text 2) (by decide)
theorem inA1_wrong4 : ¬∀ u, Law (ByChar (cs "category") fun c => u.cat c = cs "Cn" ∧ ¬within c 0xFDD0 0xFDEF ∧ c % 65536 ≠ 0xFFFE ∧ c % 65536 ≠ 0xFFFF) (fun a => nobody (inA1 u a)) := wrongU (q := fun u a => nobody (inA1 u a)) inA1_law uW (.chr 0x378) (by decide)
theorem inC11_wrong1 : ¬Law C11At (fun a => nobody (inC11 a)) := Pun.wrong inC11_law (.chr 32) (by decide)
/-- An argument that is no character is an exception. -/
theorem inC11_wrong2 : ¬Law C11At (fun a => do return (← ord a) = 32) := Pun.wrong inC11_law (.text 2) (by decide)
/-- b" " is equal to " ". -/
theorem inC11_wrong3 : ¬Law C11At (fun a => .ok (a = .chr 32 ∨ a = .bytes false [32])) := Pun.wrong inC11_law (.bytes false [32]) (by decide)
/-- The no-break space is a space. -/
theorem inC11_wrong4 : ¬Law C11At (fun a => .ok (a = .chr 32 ∨ a = .chr 160)) := Pun.wrong inC11_law (.chr 160) (by decide)
/-- category() is asked first. -/
theorem inC21_wrong1 : ¬∀ u, Law (C21At u) (fun a => do let _ ← category u a; inC21 u a) := wrongU (q := fun u a => do let _ ← category u a; inC21 u a) inC21_law uW (.bytes false [200]) (by decide)
/-- The two tables together -/
theorem inC21_wrong2 : ¬∀ u, Law (C21At u) (inC21C22 u) := wrongU inC21_law uW (.chr 133) (by decide)
theorem inC21_wrong3 : ¬∀ u, Law (C21At u) (fun a => nobody (inC21 u a)) := wrongU (q := fun u a => nobody (inC21 u a)) inC21_law uW (.chr 10) (by decide)
/-- category() is asked first. -/
theorem inC22_wrong1 : ¬∀ u, Law (C22At u) (fun a => do let _ ← category u a; inC22 u a) := wrongU (q := fun u a => do let _ ← category u a; inC22 u a) inC22_law uW (.bytes false [32]) (by decide)
/-- The two tables together -/
theorem inC22_wrong2 : ¬∀ u, Law (C22At u) (inC21C22 u) := wrongU inC22_law uW (.chr 10) (by decide)
theorem inC22_wrong3 : ¬∀ u, Law (C22At u) (fun a => nobody (inC22 u a)) := wrongU (q := fun u a => nobody (inC22 u a)) inC22_law uW (.chr 133) (by decide)
/-- The special characters are left out. -/
theorem inC22_wrong4 : ¬∀ u, Law (C22At u) (fun a => if a = .chr 0x6DD then .ok false else inC22 u a) := wrongU (q := fun u a => if a = .chr 0x6DD then .ok false else inC22 u a) inC22_law uW (.chr 0x6DD) (by decide)
/-- The table is not asked. -/
theorem mapB3_wrong1 : ¬Law B3At (fun a => do let _ ← ord a; return lower a) := Pun.wrong mapB3_law (.chr 0xDF) (by decide)
/-- Only the table is asked. -/
theorem mapB3_wrong2 : ¬Law B3At (fun a => match a with | .chr 65 => .ok (.text [65]) | a => mapB3 a) := Pun.wrong mapB3_law (.chr 65) (by decide +kernel)
/-- A byte gives a text. -/
theorem mapB3_wrong3 : ¬Law B3At (fun a => do return .text (b3 (← ord a))) := Pun.wrong mapB3_law (.bytes false [65]) (by decide +kernel)
/-- A byte is not looked up in the table. -/
theorem mapB3_wrong4 : ¬Law B3At (fun a => match a with | .bytes arr [b] => .ok (.bytes arr (lowerB [b])) | a => mapB3 a) := Pun.wrong mapB3_law (.bytes false [0xB5]) (by decide)
/-- The normal form of the small letters, without the second pass -/
theorem mapB2_wrong1 : ¬∀ u, Law (B2At u) (fun a => do match ← mapB3 a with | .text al => return .text (u.nfkc al) | r => return r) := wrongU (q := fun u a => do match ← mapB3 a with | .text al => return .text (u.nfkc al) | r => return r) mapB2_law ⟨fun _ => [], fun _ => [], fun t => if t = [0x1D2C] then [65] else t⟩ (.chr 0x1D2C) (by decide +kernel)
/-- map_table_b3() alone -/
theorem mapB2_wrong2 : ¬∀ u, Law (B2At u) mapB3 := wrongU (q := fun _ => mapB3) mapB2_law ⟨fun _ => [], fun _ => [], fun t => if t = [0x1D2C] then [65] else t⟩ (.chr 0x1D2C) (by decide +kernel)
/-- The answer is always normalized: here NFKC makes b of a and c, and the second pass changes nothing. -/
theorem mapB2_wrong3 : ¬∀ u, Law (B2At u) (fun a => do match ← mapB3 a with | .text al => return .text (u.nfkc ((u.nfkc al).map b3).flatten) | r => return r) := wrongU (q := fun u a => do match ← mapB3 a with | .text al => return .text (u.nfkc ((u.nfkc al).map b3).flatten) | r => return r) mapB2_law ⟨fun _ => [], fun _ => [], fun t => if t = [97] then [98] else t⟩ (.chr 97) (by decide +kernel)
/-- Bytes are taken. -/
theorem mapB2_wrong4 : ¬∀ u, Law (B2At u) (fun a => match a with | .bytes arr b => .ok (.bytes arr (lowerB b)) | a => mapB2 u a) := wrongU (q := fun u a => match a with | .bytes arr b => .ok (.bytes arr (lowerB b)) | a => mapB2 u a) mapB2_law uW (.bytes false [65]) (by decide +kernel)

end PyLean.TextLibs.Spr
