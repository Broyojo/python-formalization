import PyLean.CoreLibs.Smb.Proofs
import PyLean.CoreLibs.Smb.Real

/-! Functions that the laws of Smb refuse, each with one change -/

namespace PyLean.CoreLibs.Smb.Wrong

open PyLean.CoreLibs.Gta PyLean.CoreLibs.Gta.Real

/-- The object n is the int n - 1000 and, for the member of type 7, a text of n letters. -/
def W0 : World Nat Out := { Smb.Real.world {} [[97], [255]] with
  asLong := fun o s => if o = 7 then (.error (.out 1), s) else (.ok ((o : Int) - 1000), s)
  index := fun o s => (.ok o, s)
  negative := fun o _ => o < 1000
  asULong := fun o s => (.ok ((o : Int) - 1000), s)
  asDouble := fun o s => (.ok (Binary64.F64.ofBits o), s)
  asUtf8 := fun o s => (.ok (List.replicate o 97), s) }
theorem lg (o : Nat) (s : R) (h : o ≠ 7) : W0.asLong o s = (.ok ((o : Int) - 1000), s) := if_neg h
def ob0 : Ob Nat := ⟨0, 0, 0⟩
def M (t : Nat) (flags : Nat := 0) : Member := ⟨cs "x", t, 8, flags⟩
def mem (l : B) : R := { cur := none, mem := [(0, .room (List.replicate 8 9 ++ l ++ List.replicate (16 - l.length) 0))], out := {} }
def log (y : Bool × R) : List String := y.2.out.log
def num (y : Option (Val Nat) × R) : Int := match y.1 with | some (.int n) => n | _ => -99

abbrev Set := ∀ {O S : Type}, World O S → Ob O → Member → Option O → St O S → Bool × St O S
abbrev Get := ∀ {O S : Type}, World O S → Ob O → Member → St O S → Option (Val O) × St O S
theorem at_ {F : Fns} (q : Law F) (m : Member) (v : Option Nat) (s : R) : SetAt W0 m (getOffset_ ob0 m) v s (F.set W0 ob0 m v s) := q.set _ _ _ _ _ _ (place_eq ..)
theorem get_ {F : Fns} (q : Law F) (m : Member) (s : R) (h : (m.flags.testBit 3 = false → getOffset_ ob0 m + reads m.type ≤ (raw s).length) ∧ ∀ b ∈ raw s, b < 256) : GetAt W0 ob0 m (getOffset_ ob0 m) s (F.get W0 ob0 m s) := q.get _ _ _ _ _ (place_eq ..) h
theorem wr {p k : Nat} {n : Int} {s : R} {K : R → Prop} (h : Write p k n s K) (l : p + k ≤ (raw s).length) : K (store s p (bytes k n)) :=
  h l _ _ ((is_iff ..).2 rfl) (store_poke p _ s (by rw [bytes_len]; exact l))
theorem nm {r : Except (Exc Nat) Int × R} {E : R → Prop} {K : Int → R → Prop} {v : Int} {s : R} (h : Num r E K) (e : r = (.ok v, s)) (c : ¬(v = -1 ∧ s.cur ≠ none)) : K v s := (h.2 v s e).2 c
/-- The number of an int member -/
theorem int_ {p k : Nat} {s : R} {lo hi : Int} {y : Option (Val Nat) × R} (h : ∃ n, lo ≤ n ∧ n ≤ hi ∧ Is (field p k s) k n ∧ y = (some (.int n), s)) : lo ≤ num y ∧ num y ≤ hi ∧ field p k s = bytes k (num y) := by
  obtain ⟨n, h1, h2, h3, rfl⟩ := h; exact ⟨h1, h2, (is_iff ..).1 h3⟩

/-! ### _PyMember_GetOffset(): the flag is not looked at; the size is not rounded; it is rounded down -/
theorem offset_wrong1 : ¬Law { fns with offset := fun _ m => m.offset } := fun q => absurd ((q.offset (⟨0, 1, 8⟩ : Ob Nat) (M 1 16)).2 (by decide)) (by decide)
theorem offset_wrong2 : ¬Law { fns with offset := fun ob m => if m.flags &&& 16 ≠ 0 then m.offset + ob.size * ob.item else m.offset } := fun q => absurd ((q.offset (⟨0, 1, 3⟩ : Ob Nat) (M 1 16)).2 (by decide)) (by decide)
theorem offset_wrong3 : ¬Law { fns with offset := fun ob m => if m.flags &&& 16 ≠ 0 then m.offset + ob.size * ob.item / 8 * 8 else m.offset } := fun q => absurd ((q.offset (⟨0, 1, 3⟩ : Ob Nat) (M 1 16)).2 (by decide)) (by decide)
theorem offset_wrong4 : ¬Law { fns with offset := fun ob m => m.offset + (ob.size * ob.item + 7) / 8 * 8 } := fun q => absurd ((q.offset (⟨0, 1, 3⟩ : Ob Nat) (M 1)).1 (by decide)) (by decide)

/-! ### member_get_object(): NULL gives None; the name of the attribute is left out; another class of exception; an object gives NULL -/
def exc_ (y : Option Nat × R) := y.2.cur
theorem object_wrong1 : ¬Law { fns with object := fun W _ _ p s => (some (if pointer p s = 0 then W.none else W.obj (pointer p s)), s) } := fun q =>
  absurd (congrArg Prod.fst ((q.object W0 ob0 (M 16) 8 (mem [])).1 (by decide))) (by decide)
theorem object_wrong2 : ¬Law { fns with object := fun W ob m p s => memberGetObject_ W ob { m with name := [] } p s } := fun q =>
  absurd (congrArg exc_ ((q.object W0 ob0 (M 16) 8 (mem [])).1 (by decide))) (by decide +kernel)
theorem object_wrong3 : ¬Law { fns with object := fun W ob m p s => if pointer p s = 0 then (none, s.format "TypeError" (cs "'" ++ W.fullName ob.self s ++ cs "' object has no attribute '" ++ m.name ++ cs "'")) else memberGetObject_ W ob m p s } := fun q =>
  absurd (congrArg exc_ ((q.object W0 ob0 (M 16) 8 (mem [])).1 (by decide))) (by decide +kernel)
theorem object_wrong4 : ¬Law { fns with object := fun _ _ _ _ s => (none, s) } := fun q =>
  absurd (congrArg Prod.fst ((q.object W0 ob0 (M 16) 8 (mem [1])).2 (by decide))) (by decide)

/-! ### PyMember_GetOne() -/
/-- Another answer for the type t -/
def get' (t : Nat) (G : Get) : Get := fun W ob m s => if m.type = t then G W ob m s else getOne_ W ob m s
def as (t : Nat) : Get := fun W ob m s => getOne_ W ob { m with type := t } s
/-- Py_RELATIVE_OFFSET is not looked at -/
theorem get_wrong1 : ¬Law { fns with get := fun W ob m s => getOne_ W ob { m with flags := m.flags &&& 16 } s } := fun q =>
  absurd (congrArg (·.1) ((get_ q (M 1 8) (mem [1]) (by decide)).relative (by decide))) (by decide +kernel)
/-- `_Py_AFTER_ITEMS` is not looked at -/
theorem get_wrong2 : ¬Law { fns with get := fun W _ m s => getOne_ W ⟨W.none, 0, 0⟩ m s } := fun q =>
  absurd (int_ ((q.get W0 ⟨0, 1, 3⟩ (M 8 16) (mem [1, 0, 0, 0, 0, 0, 0, 0, 5]) 16 (by unfold Place; decide) (by unfold Inside; decide)).int (by decide) (8, 1, -128, 127) (by decide) rfl)) (by decide +kernel)
/-- a byte without its sign, an unsigned byte with one, a short of one byte, an int of two, an unsigned int with a sign, a long of four bytes, an unsigned long with a sign, a Py_ssize_t without one -/
theorem get_wrong3 : ¬Law { fns with get := get' 8 (as 9) } := fun q => absurd (int_ ((get_ q (M 8) (mem [255]) (by decide)).int (by decide) (8, 1, -128, 127) (by decide) rfl)) (by decide +kernel)
theorem get_wrong4 : ¬Law { fns with get := get' 9 (as 8) } := fun q => absurd (int_ ((get_ q (M 9) (mem [255]) (by decide)).int (by decide) (9, 1, 0, 255) (by decide) rfl)) (by decide +kernel)
theorem get_wrong5 : ¬Law { fns with get := get' 0 (as 8) } := fun q => absurd (int_ ((get_ q (M 0) (mem [1, 1]) (by decide)).int (by decide) (0, 2, -32768, 32767) (by decide) rfl)) (by decide +kernel)
theorem get_wrong6 : ¬Law { fns with get := get' 1 (as 0) } := fun q => absurd (int_ ((get_ q (M 1) (mem [1, 1, 1]) (by decide)).int (by decide) (1, 4, -2147483648, 2147483647) (by decide) rfl)) (by decide +kernel)
theorem get_wrong7 : ¬Law { fns with get := get' 11 (as 1) } := fun q => absurd (int_ ((get_ q (M 11) (mem [0, 0, 0, 128]) (by decide)).int (by decide) (11, 4, 0, 4294967295) (by decide) rfl)) (by decide +kernel)
theorem get_wrong8 : ¬Law { fns with get := get' 2 (as 1) } := fun q => absurd (int_ ((get_ q (M 2) (mem [1, 1, 1, 1, 1]) (by decide)).int (by decide) (2, 8, -9223372036854775808, 9223372036854775807) (by decide) rfl)) (by decide +kernel)
theorem get_wrong9 : ¬Law { fns with get := get' 12 (as 2) } := fun q => absurd (int_ ((get_ q (M 12) (mem (List.replicate 8 255)) (by decide)).int (by decide) (12, 8, 0, 18446744073709551615) (by decide) rfl)) (by decide +kernel)
theorem get_wrong10 : ¬Law { fns with get := get' 19 (as 12) } := fun q => absurd (int_ ((get_ q (M 19) (mem (List.replicate 8 255)) (by decide)).int (by decide) (19, 8, -9223372036854775808, 9223372036854775807) (by decide) rfl)) (by decide +kernel)
theorem get_wrong11 : ¬Law { fns with get := get' 10 (as 0) } := fun q => absurd (int_ ((get_ q (M 10) (mem [0, 128]) (by decide)).int (by decide) (10, 2, 0, 65535) (by decide) rfl)) (by decide +kernel)
theorem get_wrong12 : ¬Law { fns with get := get' 17 (as 18) } := fun q => absurd (int_ ((get_ q (M 17) (mem (List.replicate 8 255)) (by decide)).int (by decide) (17, 8, -9223372036854775808, 9223372036854775807) (by decide) rfl)) (by decide +kernel)
theorem get_wrong13 : ¬Law { fns with get := get' 18 (as 17) } := fun q => absurd (int_ ((get_ q (M 18) (mem (List.replicate 8 255)) (by decide)).int (by decide) (18, 8, 0, 18446744073709551615) (by decide) rfl)) (by decide +kernel)
/-- a bool is the int; a float is read as a double, a double as a float -/
theorem get_wrong14 : ¬Law { fns with get := get' 14 (as 8) } := fun q => absurd (congrArg (·.1) ((get_ q (M 14) (mem [1]) (by decide)).bool (by decide) rfl)) (by decide +kernel)
theorem get_wrong15 : ¬Law { fns with get := get' 3 (as 4) } := fun q => absurd (congrArg (·.1) ((get_ q (M 3) (mem [1]) (by decide)).float (by decide) rfl)) (by decide +kernel)
theorem get_wrong16 : ¬Law { fns with get := get' 4 (as 3) } := fun q => absurd (congrArg (·.1) ((get_ q (M 4) (mem [1]) (by decide)).double (by decide) rfl)) (by decide +kernel)
/-- a char * that is NULL gives an empty text; the text of a char array ends the array only at 8 bytes; a char above 127 is taken as Latin-1 -/
theorem get_wrong17 : ¬Law { fns with get := get' 5 fun W ob m s => if pointer (getOffset_ ob m) s = 0 then (some (.str []), s) else getOne_ W ob m s } := fun q =>
  absurd (congrArg (·.1) (((get_ q (M 5) (mem []) (by decide)).string (by decide) rfl).1 (by decide))) (by decide +kernel)
theorem get_wrong18 : ¬Law { fns with get := get' 13 fun _ ob m s => fromString (field (getOffset_ ob m) 8 s) s } := fun q =>
  absurd (congrArg (·.1) (((get_ q (M 13) (mem [97]) (by decide)).inplace (by decide) rfl [97] (List.replicate 14 0) (by decide) (by decide)).1 [Char.ofNat 97] (by decide +kernel))) (by decide +kernel)
theorem get_wrong19 : ¬Law { fns with get := get' 7 fun _ ob m s => (some (.str ((field (getOffset_ ob m) 1 s).map Char.ofNat)), s) } := fun q =>
  absurd (congrArg (·.1) (((get_ q (M 7) (mem [200]) (by decide)).char (by decide) rfl 200 (by decide)).2 (by decide))) (by decide +kernel)
/-- the two types of an object are exchanged; no type is wrong -/
theorem get_wrong20 : ¬Law { fns with get := get' 6 (as 16) } := fun q => absurd (congrArg (·.1) (((get_ q (M 6) (mem []) (by decide)).object (by decide) rfl).1 (by decide))) (by decide +kernel)
theorem get_wrong21 : ¬Law { fns with get := get' 16 (as 6) } := fun q => absurd (congrArg (·.1) (((get_ q (M 16) (mem []) (by decide)).objectEx (by decide) rfl).1 (by decide))) (by decide +kernel)
theorem get_wrong22 : ¬Law { fns with get := get' 15 (as 20) } := fun q => absurd (congrArg (·.1) ((get_ q (M 15) (mem []) (by decide)).other (by decide) (.inl rfl))) (by decide +kernel)
theorem get_wrong23 : ¬Law { fns with get := get' 20 (as 15) } := fun q => absurd (congrArg (·.1) ((get_ q (M 20) (mem []) (by decide)).none_ (by decide) rfl)) (by decide +kernel)

/-- a small member is read only when 8 bytes follow it: the last char of an object, the last C int -/
def roomy : Get := fun W ob m s => if getOffset_ ob m + 8 ≤ (raw s).length then getOne_ W ob m s else (none, s)
def short (l : B) : R := { cur := none, mem := [(0, .room (List.replicate 8 9 ++ l))], out := {} }
theorem get_wrong24 : ¬Law { fns with get := get' 14 roomy } := fun q => absurd (congrArg (·.1) ((get_ q (M 14) (short [1]) (by decide)).bool (by decide) rfl)) (by decide +kernel)
theorem get_wrong25 : ¬Law { fns with get := get' 1 roomy } := fun q => absurd (int_ ((get_ q (M 1) (short [5, 0, 0, 0]) (by decide)).int (by decide) (1, 4, -2147483648, 2147483647) (by decide) rfl)) (by decide +kernel)

/-! ### PyMember_SetOne() -/
def set' (t : Nat) (G : Set) : Set := fun W ob m v s => if m.type = t then G W ob m v s else setOne_ W ob m v s
/-- No warning is given; the answer is 0. -/
def mute : Set := fun W ob m v s => setOne_ { W with warn := fun _ _ _ s => (.ok (), s) } ob m v s
/-- Py_RELATIVE_OFFSET, Py_READONLY and the deletion are not looked at. -/
theorem set_wrong1 : ¬Law { fns with set := fun W ob m v s => setOne_ W ob { m with flags := m.flags &&& 17 } v s } := fun q => absurd (congrArg (·.1) ((at_ q (M 2 8) (some 1005) (mem [])).relative (by decide))) (by decide +kernel)
theorem set_wrong2 : ¬Law { fns with set := fun W ob m v s => setOne_ W ob { m with flags := m.flags &&& 24 } v s } := fun q => absurd (congrArg (·.1) ((at_ q (M 2 1) (some 1005) (mem [])).readonly (by decide) (by decide))) (by decide +kernel)
theorem set_wrong3 : ¬Law { fns with set := fun W ob m v s => setOne_ W ob m (some (v.getD W.none)) s } := fun q => absurd (congrArg (·.2.cur) ((at_ q (M 14) none (mem [])).delete (by decide) (by decide) rfl (by decide) (by decide))) (by decide +kernel)
/-- the type is looked at before Py_READONLY: another exception -/
theorem set_wrong4 : ¬Law { fns with set := fun W ob m v s => if m.type = 15 then setOne_ W ob { m with flags := 0 } v s else setOne_ W ob m v s } := fun q => absurd (congrArg (·.2.cur) ((at_ q (M 15 1) (some 1005) (mem [])).readonly (by decide) (by decide))) (by decide +kernel)
/-- a bool takes each object; True is stored as 255 -/
theorem set_wrong5 : ¬Law { fns with set := set' 14 fun _ ob m _ s => (true, store s (getOffset_ ob m) [0]) } := fun q => absurd (congrArg (·.1) (((at_ q (M 14) (some 1005) (mem [])).bool (by decide) (by decide) rfl 1005 rfl).1 (by decide))) (by decide +kernel)
/-- no warning for a byte, a short, an int, an unsigned byte, an unsigned short -/
theorem small_ {F : Fns} (q : Law F) (o : Nat) (ho : o ≠ 7) (t : Nat × String) (ht : t ∈ small) (u : Nat × Nat × Int × Int) (hu : u ∈ ints) (e : u.1 = t.1) (l : 8 + u.2.1 ≤ 24) (r : ¬(u.2.2.1 ≤ (o : Int) - 1000 ∧ (o : Int) - 1000 ≤ u.2.2.2)) :
    log (F.set W0 ob0 (M t.1) (some o) (mem [])) = [s!"RuntimeWarning: {String.ofList (cs ("Truncation of value to " ++ t.2))}"] := by
  have a := nm ((at_ q (M t.1) (some o) (mem [])).small (by simp [M]) (by simp [M]) t ht u hu rfl e o rfl) (lg o _ ho) (by simp [mem])
  exact congrArg log ((wr a (by rw [show getOffset_ ob0 (M t.1) = 8 by simp [getOffset_, M], show (raw (mem [])).length = 24 by decide]; exact l)).2 r |>.2 () _ rfl)
theorem set_wrong6 : ¬Law { fns with set := set' 8 mute } := fun q => absurd (small_ q 1128 (by decide) (8, "char") (by decide) (8, 1, -128, 127) (by decide) rfl (by decide) (by decide)) (by decide +kernel)
theorem set_wrong7 : ¬Law { fns with set := set' 0 mute } := fun q => absurd (small_ q 33768 (by decide) (0, "short") (by decide) (0, 2, -32768, 32767) (by decide) rfl (by decide) (by decide)) (by decide +kernel)
theorem set_wrong8 : ¬Law { fns with set := set' 1 mute } := fun q => absurd (small_ q 2147484648 (by decide) (1, "int") (by decide) (1, 4, -2147483648, 2147483647) (by decide) rfl (by decide) (by decide)) (by decide +kernel)
theorem set_wrong9 : ¬Law { fns with set := set' 9 mute } := fun q => absurd (small_ q 995 (by decide) (9, "unsigned char") (by decide) (9, 1, 0, 255) (by decide) rfl (by decide) (by decide)) (by decide +kernel)
theorem set_wrong10 : ¬Law { fns with set := set' 10 mute } := fun q => absurd (small_ q 995 (by decide) (10, "unsigned short") (by decide) (10, 2, 0, 65535) (by decide) rfl (by decide) (by decide)) (by decide +kernel)
/-- the value is not stored when it is cut; a failure of PyLong_AsLong() is dropped; -1 is always a failure -/
theorem set_wrong11 : ¬Law { fns with set := set' 8 fun W ob m v s => ((setOne_ W ob m v s).1, { (setOne_ W ob m v s).2 with mem := s.mem }) } := fun q => by
  have a := nm ((at_ q (M 8) (some 1300) (mem [])).small (by decide) (by decide) (8, "char") (by decide) (8, 1, -128, 127) (by decide) rfl rfl 1300 rfl) (lg 1300 _ (by decide)) (by decide)
  exact absurd (congrArg (fun y => raw y.2) ((wr a (by decide)).2 (by decide) |>.2 () _ rfl)) (by decide +kernel)
theorem set_wrong12 : ¬Law { fns with set := set' 2 fun W ob m v s => (true, (setOne_ W ob m v s).2) } := fun q => by
  have a := ((at_ q (M 2) (some 7) (mem [])).wide (by decide) (by decide) (2, W0.asLong) (.head _) rfl 7 rfl).1 (.out 1) (mem []) rfl
  exact absurd (congrArg (·.1) a) (by decide +kernel)
theorem set_wrong13 : ¬Law { fns with set := set' 2 fun W ob m v s => if (v.map W.addr) = some (2 ^ 40 + 16 * 999) then (false, s) else setOne_ W ob m v s } := fun q => by
  have a := nm ((at_ q (M 2) (some 999) (mem [])).wide (by decide) (by decide) (2, W0.asLong) (.head _) rfl 999 rfl) (lg 999 _ (by decide)) (by decide)
  exact absurd (congrArg (·.1) (wr (K := fun s => _ = (true, s)) a (by decide))) (by decide +kernel)
/-- an unsigned int without its two warnings; an unsigned long of four bytes; an unsigned long that warns about its size -/
theorem set_wrong14 : ¬Law { fns with set := set' 11 mute } := fun q => by
  have a := ((at_ q (M 11) (some 995) (mem [])).big (by decide) (by decide) (11, W0.asULong) (.head _) (11, 4, 0, 4294967295) (by decide) rfl rfl 995 rfl).2 995 (mem []) rfl
  exact absurd (congrArg log ((wr (nm (a.1 (by decide)) (lg 995 _ (by decide)) (by decide)) (by decide)).2 () _ rfl)) (by decide +kernel)
theorem set_wrong15 : ¬Law { fns with set := set' 11 mute } := fun q => by
  have a := ((at_ q (M 11) (some 4294968296) (mem [])).big (by decide) (by decide) (11, W0.asULong) (.head _) (11, 4, 0, 4294967295) (by decide) rfl rfl 4294968296 rfl).2 4294968296 (mem []) rfl
  have b := ((a.2 (by decide)).2 _ _ rfl).2 (by decide)
  exact absurd (congrArg log (((wr b (by decide)).1 (by decide)).2 () _ rfl)) (by decide +kernel)
theorem set_wrong16 : ¬Law { fns with set := set' 12 fun W ob m v s => setOne_ W ob { m with type := 11 } v s } := fun q => by
  have a := ((at_ q (M 12) (some 4294968296) (mem [])).big (by decide) (by decide) (12, W0.asULong) (.tail _ (.head _)) (12, 8, 0, 18446744073709551615) (by decide) rfl rfl 4294968296 rfl).2 4294968296 (mem []) rfl
  have b := ((a.2 (by decide)).2 _ _ rfl).2 (by decide)
  exact absurd (congrArg log ((wr b (by decide)).2 (by decide))) (by decide +kernel)
/-- Py_T_OBJECT_EX is deleted without an exception when nothing is there; `_Py_T_OBJECT` with one -/
theorem set_wrong17 : ¬Law { fns with set := set' 16 fun W ob m v s => setOne_ W ob { m with type := 6 } v s } := fun q =>
  absurd (congrArg (·.1) ((wr ((at_ q (M 16) none (mem [])).object (by decide) (by decide) (.inr rfl)) (by decide)).1 (by decide))) (by decide +kernel)
theorem set_wrong18 : ¬Law { fns with set := set' 6 fun W ob m v s => setOne_ W ob { m with type := 16 } v s } := fun q =>
  absurd (congrArg (·.1) ((wr ((at_ q (M 6) none (mem [])).object (by decide) (by decide) (.inl rfl)) (by decide)).2 (by decide))) (by decide +kernel)
/-- a char takes the first of two characters; a text is an AttributeError; an unknown type is no error; the name is not in the text -/
theorem set_wrong19 : ¬Law { fns with set := set' 7 fun _ ob m _ s => (true, store s (getOffset_ ob m) [97]) } := fun q =>
  absurd (congrArg (·.1) ((((at_ q (M 7) (some 2) (mem [])).char (by decide) (by decide) rfl 2 rfl).2 [97, 97] (mem []) rfl).1 (by decide))) (by decide +kernel)
theorem set_wrong20 : ¬Law { fns with set := set' 5 fun _ _ _ _ s => (false, s.setString "AttributeError" (b8 "readonly attribute")) } := fun q =>
  absurd (congrArg (·.2.cur) ((at_ q (M 5) (some 2) (mem [])).string (by decide) (by decide) (.inl rfl) 2 rfl)) (by decide +kernel)
theorem set_wrong21 : ¬Law { fns with set := set' 20 fun _ _ _ _ s => (true, s) } := fun q => absurd (congrArg (·.1) ((at_ q (M 20) (some 2) (mem [])).other (by decide) (by decide) (.inr (by decide)) 2 rfl)) (by decide +kernel)
theorem set_wrong22 : ¬Law { fns with set := set' 20 fun W ob m v s => setOne_ W ob { m with name := [] } v s } := fun q => absurd (congrArg (·.2.cur) ((at_ q (M 20) (some 2) (mem [])).other (by decide) (by decide) (.inr (by decide)) 2 rfl)) (by decide +kernel)
/-- a Py_ssize_t and a long long are read with PyLong_AsLong(), an unsigned long long with PyLong_AsUnsignedLong(); a float is stored as a double, a double as a float; the exception of a char array is another one -/
theorem set_wrong23 : ¬Law { fns with set := set' 19 fun W ob m v s => setOne_ W ob { m with type := 2 } v s } := fun q =>
  absurd (congrArg (·.1) (((at_ q (M 19) (some 5) (mem [])).wide (by decide) (by decide) (19, W0.asSsize) (.tail _ (.head _)) rfl 5 rfl).1 _ _ rfl)) (by decide +kernel)
theorem set_wrong24 : ¬Law { fns with set := set' 17 fun W ob m v s => setOne_ W ob { m with type := 2 } v s } := fun q =>
  absurd (congrArg (·.1) (((at_ q (M 17) (some 5) (mem [])).wide (by decide) (by decide) (17, W0.asLongLong) (.tail _ (.tail _ (.head _))) rfl 5 rfl).1 _ _ rfl)) (by decide +kernel)
theorem set_wrong25 : ¬Law { fns with set := set' 18 fun W ob m v s => setOne_ W ob { m with type := 12 } v s } := fun q => by
  have a := ((at_ q (M 18) (some 1005) (mem [])).big (by decide) (by decide) (18, W0.asULongLong) (.tail _ (.tail _ (.head _))) (18, 8, 0, 18446744073709551615) (by decide) rfl rfl 1005 rfl).2 1005 (mem []) rfl
  have b := ((a.2 (by decide)).2 0 (mem []) rfl).2 (by decide)
  exact absurd (congrArg (fun y => raw y.2) ((wr b (by decide)).2 (by decide))) (by decide +kernel)
theorem set_wrong26 : ¬Law { fns with set := set' 3 fun W ob m v s => setOne_ W ob { m with type := 4 } v s } := fun q => by
  have a := (((at_ q (M 3) (some 5) (mem [])).float (by decide) (by decide) (.inl rfl) 5 rfl).2 _ _ rfl).2 (by decide)
  exact absurd (congrArg (fun y => raw y.2) (wr (K := fun s => _ = (true, s)) (a.1 rfl) (by decide))) (by decide +kernel)
theorem set_wrong27 : ¬Law { fns with set := set' 4 fun W ob m v s => setOne_ W ob { m with type := 3 } v s } := fun q => by
  have a := (((at_ q (M 4) (some 5) (mem [])).float (by decide) (by decide) (.inr rfl) 5 rfl).2 _ _ rfl).2 (by decide)
  exact absurd (congrArg (fun y => raw y.2) (wr (K := fun s => _ = (true, s)) (a.2 rfl) (by decide))) (by decide +kernel)
theorem set_wrong28 : ¬Law { fns with set := set' 13 fun _ _ _ _ s => (false, s.setString "AttributeError" (b8 "readonly attribute")) } := fun q =>
  absurd (congrArg (·.2.cur) ((at_ q (M 13) (some 2) (mem [])).string (by decide) (by decide) (.inr rfl) 2 rfl)) (by decide +kernel)

/-! ### PyOS_mystrnicmp() and PyOS_mystricmp(): the answer is the difference at the first place that counts -/
theorem cmp_eq {a b : B} {n : Option Nat} {y : Int} (h : CmpAt a b n y) (z : Int) (w : CmpAt a b n z) : y = z := by
  obtain ⟨i, h1, h2, h3, h4⟩ := h
  obtain ⟨j, w1, w2, w3, w4⟩ := w
  have : i = j := by
    rcases Nat.lt_trichotomy i j with c | c | c
    · have r := w1 i c
      rcases h3 with q | q | q | q
      · have := w2 _ q; omega
      · omega
      · omega
      · exact absurd r.2.2 q
    · exact c
    · have r := h1 j c
      rcases w3 with q | q | q | q
      · have := h2 _ q; omega
      · omega
      · omega
      · exact absurd r.2.2 q
  subst this; rw [h4, w4]
theorem icmp_ne {f : B → B → Int} (a b : B) (ha : 0 ∉ a) (hb : 0 ∉ b) (h : f a b ≠ mystricmp_ a b) : ¬Law { fns with icmp := f } := fun q => h (cmp_eq (q.icmp a b ha hb) _ (icmp_law a b ha hb))
theorem ncmp_ne {f : B → B → Int → Int} (a b : B) (n : Int) (ha : 0 ∉ a) (hb : 0 ∉ b) (h0 : n ≠ 0) (h : f a b n ≠ mystrnicmp_ a b n) : ¬Law { fns with ncmp := f } := fun q => h (cmp_eq ((q.ncmp a b n ha hb).2 h0) _ ((law.ncmp a b n ha hb).2 h0))
/-- upper case is lower case for nobody; the sign alone; the size is not looked at; two strings are the same when one begins with the other -/
def exact : B → B → Int | x :: a, y :: b => if x = y then exact a b else (x : Int) - y | a, b => (a.headD 0 : Int) - b.headD 0
theorem icmp_wrong1 : ¬Law { fns with icmp := exact } := icmp_ne [65] [97] (by decide) (by decide) (by decide)
theorem icmp_wrong2 : ¬Law { fns with icmp := fun a b => (mystricmp_ a b).sign } := icmp_ne [97] [99] (by decide) (by decide) (by decide)
theorem icmp_wrong3 : ¬Law { fns with icmp := fun a b => mystricmp_ (a.take b.length) (b.take a.length) } := icmp_ne [97, 98] [97] (by decide) (by decide) (by decide)
theorem ncmp_wrong1 : ¬Law { fns with ncmp := fun a b _ => mystricmp_ a b } := ncmp_ne [97, 98] [97, 99] 1 (by decide) (by decide) (by decide) (by decide)
theorem ncmp_wrong2 : ¬Law { fns with ncmp := fun a b n => if n ≤ 0 then 0 else mystrnicmp_ a b n } := ncmp_ne [97] [98] (-1) (by decide) (by decide) (by decide) (by decide)
theorem ncmp_wrong3 : ¬Law { fns with ncmp := fun a b n => mystrnicmp_ a b (n + 1) } := ncmp_ne [97, 98] [97, 99] 1 (by decide) (by decide) (by decide) (by decide)
def noZero (a b : B) (n : Int) : Int := nloop_ n a b
theorem ncmp_wrong4 : ¬Law { fns with ncmp := noZero } := fun q => absurd ((q.ncmp [97] [98] 0 (by decide) (by decide)).1 rfl) (by decide)
end PyLean.CoreLibs.Smb.Wrong
