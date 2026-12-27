import PyLean.TextLibs.Zf.ZipInfoSpec

/-! Functions that the statements about the extra fields and ZipInfo refute. -/

set_option linter.deprecated false
namespace PyLean.TextLibs.Zf

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Tb
open PyLean.TextLibs.Wv (B le unle low self_ set_ num)

local macro "no" h:term : term => `(absurd $h (by decide +kernel))
local macro "bad" h:term "," a:term "," s:term : term => `(Only.wrong $h $a $s (by decide +kernel))
instance (p : Nat × B) : Decidable (Field p) := inferInstanceAs (Decidable (_ ∧ _))
/-- Fields of the kinds that are used below -/
theorem fields (l : List (Nat × B)) (h : (l.all fun p => decide (p.1 < 65536 ∧ p.2.length < 65536)) = true) : ∀ p ∈ l, Field p := fun p hp => of_decide_eq_true (List.all_eq_true.1 h p hp)

/-- The id is lost; the bytes of the item are cut to the data; a second `__init__` does nothing, or takes the new bytes. -/
theorem extra_wrong : ¬ExtraSpec (fun v _ => ⟨v, none⟩) extraInit ∧ ¬ExtraSpec (fun v i => ⟨v.drop 4, i⟩) extraInit ∧ ¬ExtraSpec mkExtra (fun x _ _ => x) ∧ ¬ExtraSpec mkExtra (fun _ v i => ⟨v, i⟩) :=
  ⟨fun h => no h.1 [] (some 1), fun h => no h.1 [1] none, fun h => no h.2 ⟨[], none⟩ [] (some 1), fun h => no h.2 ⟨[], none⟩ [1] none⟩
/-- The highest byte first; the rest starts after the header; a short header is given back as the rest; the length counts the header. -/
theorem readOne_wrong : ¬ReadOneSpec (fun raw => match raw with | a :: b :: c :: d :: r => (⟨a :: b :: c :: d :: r.take (d + 256 * c), some ((b + 256 * a : Nat) : Int)⟩, r.drop (d + 256 * c)) | _ => (⟨raw, none⟩, [])) ∧
    ¬ReadOneSpec (fun raw => ((readOne raw).1, raw.drop 4)) ∧ ¬ReadOneSpec (fun raw => if raw.length < 4 then (⟨[], none⟩, raw) else readOne raw) ∧
    ¬ReadOneSpec (fun raw => if raw.length < 4 then readOne raw else (⟨raw.take (num raw 2 2), some (num raw 0 2 : Nat)⟩, raw.drop (num raw 2 2))) :=
  ⟨fun h => no h.2 1 0 1 0 [5], fun h => no h.2 1 0 1 0 [5], fun h => no h.1 [1] (by decide), fun h => no h.2 1 0 1 0 [5]⟩
/-- Only the first field; the end is dropped; a field that is cut short is dropped; the order is turned round. -/
theorem split_wrong : ¬SplitSpec (fun d => (split d).take 1) ∧ ¬SplitSpec (fun d => (split d).filter fun x => x.id.isSome) ∧ ¬SplitSpec (fun d => (split d).filter fun x => decide (x.val.length < 4) || decide (x.val.length = 4 + num x.val 2 2)) ∧
    ¬SplitSpec (fun d => (split d).reverse) :=
  ⟨fun h => no (h [(1, []), (2, [])] (fields _ (by decide))).1 [] (by decide), fun h => no (h [] (fields _ (by decide))).1 [7] (by decide), fun h => no (h [] (fields _ (by decide))).2 1 2 [7] (by decide) (by decide) (by decide),
    fun h => no (h [(1, []), (2, [])] (fields _ (by decide))).1 [] (by decide)⟩
/-- Only the first of them; the ones that should stay; the end goes too; nothing after the first that goes. -/
theorem strip_wrong : ¬StripSpec (fun d xs => strip d (xs.take 1)) ∧ ¬StripSpec (fun d xs => (((split d).filter fun e => !keep xs e).map (·.val)).flatten) ∧ ¬StripSpec (fun d xs => (((split d).filter fun e => e.id.isSome && keep xs e).map (·.val)).flatten) ∧
    ¬StripSpec (fun d xs => (((split d).takeWhile (keep xs)).map (·.val)).flatten) :=
  ⟨fun h => no (h [(1, []), (2, [])] [1, 2] (fields _ (by decide))).1 [] (by decide), fun h => no (h [(1, [])] [1] (fields _ (by decide))).1 [] (by decide), fun h => no (h [] [1] (fields _ (by decide))).1 [7] (by decide),
    fun h => no (h [(1, []), (2, [])] [1] (fields _ (by decide))).1 [] (by decide)⟩
/-- NUL stays; the text after NUL; backslashes also on Linux; only one separator; drive letters go. -/
theorem sanitize_wrong : ¬SanitizeSpec (fun o s => s.map fun c => if c = o.sep ∨ some c = o.alt then 47 else c) ∧ ¬SanitizeSpec (fun o s => ((s.dropWhile (· ≠ 0)).drop 1).map fun c => if c = o.sep ∨ some c = o.alt then 47 else c) ∧
    ¬SanitizeSpec (fun _ s => (s.takeWhile (· ≠ 0)).map fun c => if c = 92 then 47 else c) ∧ ¬SanitizeSpec (fun o s => (s.takeWhile (· ≠ 0)).map fun c => if some c = o.alt then 47 else c) ∧
    ¬SanitizeSpec (fun o s => sanitize o (if s.drop 1 |>.head? |> (· = some 58) then s.drop 2 else s)) :=
  ⟨fun h => no h posix [1, 0, 2], fun h => no h posix [1, 0, 2], fun h => no h posix [92], fun h => no h windows [92], fun h => no h posix (cs "c:x")⟩
/-- Always; only a slash; the backslash on every platform; a name that has a slash anywhere. -/
theorem isDir_wrong : ¬IsDirSpec (fun _ _ => true) ∧ ¬IsDirSpec (fun _ z => endsWith z.name 47) ∧ ¬IsDirSpec (fun _ z => endsWith z.name 47 || endsWith z.name 92) ∧ ¬IsDirSpec (fun _ z => z.name.contains 47) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · obtain ⟨p, c, e, _⟩ := (h posix {}).1 rfl
    cases p <;> cases e
  · have := (h windows { name := [92] }).2 ⟨[], 92, rfl, .inr ⟨by decide, .inl rfl⟩⟩
    exact absurd this (by decide)
  · obtain ⟨p, c, e, h'⟩ := (h posix { name := [92] }).1 (by decide)
    cases p with
    | nil => injection e with e; subst e; exact absurd h' (by decide)
    | cons a p => injection e with _ e; cases p <;> cases e
  · obtain ⟨p, c, e, h'⟩ := (h posix { name := [47, 97] }).1 (by decide)
    have : c = 97 := by have := congrArg List.getLast? e; simpa using this.symm
    subst this; exact absurd h' (by decide)

/-! ### ZipInfo -/

def z0 : Info := { name := [97], date := [1980, 1, 2, 3, 4, 7], crc := some 9, headerOffset := some 5 }
def D : List Int := [1980, 1, 2, 3, 4, 7]
abbrev I := Info × Unit
/-- The name is kept as it was given; 1980 is refused; the crc is set; the system is always Unix; an old comment stays. -/
theorem init_wrong : ¬InitSpec (U := Unit) (fun o n d => do initInfo o n d; set_ fun z => { z with name := n }) ∧ ¬InitSpec (U := Unit) (fun o n d => if d.head?.getD 1981 ≤ 1980 then do set_ (fun z => { z with orig := n, name := sanitize o n, date := d }); raise before1980 else initInfo o n d) ∧
    ¬InitSpec (U := Unit) (fun o n d => do initInfo o n d; set_ fun z => { z with crc := some 0 }) ∧ ¬InitSpec (U := Unit) (fun o n d => do initInfo o n d; set_ fun z => { z with csys := 3 }) ∧
    ¬InitSpec (U := Unit) (fun o n d => do let z ← self_; initInfo o n d; set_ fun y => { y with comment := z.comment }) :=
  ⟨fun h => no (h posix [97, 0] D {} ()).2.2 _ _ rfl (by decide), fun h => no (h posix [97] D {} ()).2.2 _ _ rfl (by decide), fun h => no (h posix [97] D {} ()).2.2 _ _ rfl (by decide), fun h => no (h windows [97] D {} ()).2.2 _ _ rfl (by decide),
    fun h => no (h posix [97] D { comment := [1] } ()).2.2 _ _ rfl (by decide)⟩
/-- None is read as -1; the setter changes the method; it does nothing. -/
theorem level_wrong : ¬LevelSpec (U := Unit) (do return some ((← self_).level.getD (-1))) setLevel ∧ ¬LevelSpec (U := Unit) getLevel (fun v => set_ fun z => { z with ctype := v.getD 0 }) ∧ ¬LevelSpec (U := Unit) getLevel (fun _ => pure ()) :=
  ⟨fun h => no (h {} ()).1, fun h => no (h {} ()).2 (some 3), fun h => no (h {} ()).2 (some 3)⟩
/-- Always deflate; the class is always ZipInfo; a directory is not seen; never the mode; the end is missing. -/
theorem repr_wrong : ¬ReprSpec (fun o c m z => reprInfo o c m { z with ctype := 8 }) ∧ ¬ReprSpec (fun o _ m z => reprInfo o (cs "ZipInfo") m z) ∧ ¬ReprSpec (fun _ c m z => reprInfo posix c m { z with name := z.name ++ [97] }) ∧
    ¬ReprSpec (fun o c m z => reprInfo o c m { z with eattr := z.eattr % 65536 }) ∧ ¬ReprSpec (fun o c m z => (reprInfo o c m z).dropLast) :=
  ⟨fun h => no h posix [] (fun _ => []) z0, fun h => no h posix [] (fun _ => []) z0, fun h => no h posix [] (fun _ => []) { z0 with name := [47] }, fun h => no h posix [] (fun _ => []) { z0 with eattr := 65536 }, fun h => no h posix [] (fun _ => []) z0⟩
/-- Always UTF-8; the flag stays although the name is in ASCII; cp437 also with the flag; the flag is not set for UTF-8. -/
theorem encode_wrong : ¬EncodeSpec (fun z => (encUtf8 z.name).map fun b => (b, orI z.flags 0x800)) ∧ ¬EncodeSpec (fun z => (encodeName z).map fun p => (p.1, z.flags)) ∧ ¬EncodeSpec (fun z => encodeName { z with flags := andI z.flags (-0x801) }) ∧
    ¬EncodeSpec (fun z => (encodeName z).map fun p => (p.1, andI p.2 (-0x801))) :=
  ⟨fun h => no ((h z0).2 (by decide)).1 [97] (by decide), fun h => no (h { z0 with flags := 0x800 }).1 (by decide), fun h => no (h { z0 with name := [233], flags := 0x800 }).1 (by decide), fun h => no (h { z0 with name := [233], flags := 0x800 }).1 (by decide)⟩
/-- The law of names refutes a writer that forgets the flag, and one that writes cp437 with the flag. -/
theorem name_wrong : ¬NameLaw (fun z => (encUtf8 z.name).map fun b => (b, z.flags)) ∧ ¬NameLaw (fun z => (encodeName z).map fun p => (p.1, orI p.2 0x800)) := by
  constructor
  · intro h
    obtain ⟨b, fl, e, _, h2⟩ := h { z0 with name := [233] } (by decide) (by decide)
    have e' : (Except.ok ([195, 169], 0) : Py (B × Int)) = .ok (b, fl) := (by decide +kernel : (Except.ok ([195, 169], 0) : Py (B × Int)) = (encUtf8 [233]).map fun b => (b, (0 : Int))).trans e
    injection e' with e'; injection e' with e1 e2; subst e1; subst e2
    exact absurd (h2 (by decide)) (by decide +kernel)
  · intro h
    obtain ⟨b, fl, e, h1, _⟩ := h { z0 with name := [233] } (by decide) (by decide)
    have e' : (Except.ok ([130], 0x800) : Py (B × Int)) = .ok (b, fl) := (by decide +kernel : (Except.ok ([130], 0x800) : Py (B × Int)) = (encodeName { z0 with name := [233] }).map fun p => (p.1, orI p.2 0x800)).trans e
    injection e' with e'; injection e' with e1 e2; subst e1; subst e2
    exact absurd (h1 (by decide)) (by decide +kernel)
theorem header_case {f : Option Bool → M I B} (h : HeaderSpec f) (a : Option Bool) (z : Info) (r) (hz : z.date = D) (hr : fileHeader a (z, ()) = r) (hn : f a (z, ()) ≠ r) (hd : bit z.flags 3 = true ∨ z.crc = some 9) (hs : ∃ n g, encodeName z = .ok (n, g)) (hq : F.q.fits z.fsize ∧ F.q.fits z.csize) : False := by
  obtain ⟨n, g, hs⟩ := hs
  have x := fun {f : Option Bool → M I B} (h : HeaderSpec f) => (((h a z ()).2 _ _ _ _ _ _ _ hz).2 9 hd (written z 9).1 (written z 9).2.1 (written z 9).2.2 rfl _ rfl).2 (fun _ => by
    unfold written; split
    · exact ⟨by decide, by decide⟩
    · exact hq) |>.2 n g hs
  exact hn ((x h).trans ((x header_proven).symm.trans hr))
/-- The 64-bit fields only when they are asked for; the sizes are written also with the flag 8; the versions of the object stay; the last bytes are missing; the date is doubled. -/
theorem header_wrong : ¬HeaderSpec (U := Unit) (fun a => fileHeader (some (a.getD false))) ∧ ¬HeaderSpec (U := Unit) (fun a => do set_ (fun z => { z with flags := andI z.flags (-9) }); fileHeader a) ∧
    ¬HeaderSpec (U := Unit) (fun a => do let z ← self_; let b ← fileHeader a; set_ (fun _ => z); return b) ∧ ¬HeaderSpec (U := Unit) (fun a => do let z ← self_; let b ← fileHeader a; return b.take (b.length - z.extra.length)) ∧
    ¬HeaderSpec (U := Unit) (fun a => do let z ← self_; set_ (fun z => { z with date := z.date.map (· * 2) }); let b ← fileHeader a; set_ (fun y => { y with date := z.date }); return b) :=
  ⟨fun h => header_case h none { z0 with fsize := 2147483648 } _ rfl rfl (by decide +kernel) (.inr rfl) ⟨[97], 0, by decide +kernel⟩ (by decide),
    fun h => header_case h none { z0 with flags := 8 } _ rfl rfl (by decide +kernel) (.inr rfl) ⟨[97], 8, by decide +kernel⟩ (by decide),
    fun h => header_case h none { z0 with ctype := 14 } _ rfl rfl (by decide +kernel) (.inr rfl) ⟨[97], 0, by decide +kernel⟩ (by decide),
    fun h => header_case h none { z0 with extra := [1] } _ rfl rfl (by decide +kernel) (.inr rfl) ⟨[97], 0, by decide +kernel⟩ (by decide),
    fun h => header_case h none z0 _ rfl rfl (by decide +kernel) (.inr rfl) ⟨[97], 0, by decide +kernel⟩ (by decide)⟩
/-- `_decodeExtra` does nothing; it stops after the first field; it takes the size also if the header has it; a name whose crc is wrong is taken; a broken end is passed over. -/
def dx (f : Os → (T → M Unit Unit) → Int → M I Unit) (z : Info) (crc : Int := 5) : Except PyExc Unit × I := f posix (fun _ => pure ()) crc (z, ())
theorem decode_wrong : ¬DecodeSpec (U := Unit) (fun _ _ _ => pure ()) ∧ ¬DecodeSpec (U := Unit) (fun o w c => do let z ← self_; decodeLoop o w c 2 (z.extra.take (4 + num z.extra 2 2))) ∧
    ¬DecodeSpec (U := Unit) (fun o w c => do let z ← self_; if z.extra ≠ [] then set_ (fun z => { z with fsize := 0xffffffff }); decodeExtra o w c) ∧ ¬DecodeSpec (U := Unit) (fun o w _ => decodeExtra o w 5) ∧
    ¬DecodeSpec (U := Unit) (fun o w c => tryX (decodeExtra o w c) fun _ => some (pure ())) :=
  ⟨fun h => no (h posix (fun _ => pure ()) 5 [(1, [1, 0, 0, 0, 0, 0, 0, 0])] { z0 with fsize := 0xffffffff, extra := [1, 0, 8, 0, 1, 0, 0, 0, 0, 0, 0, 0] } () (fields _ (by decide))).1 [] (by decide) (by decide),
    fun h => no (h posix (fun _ => pure ()) 5 [(2, []), (1, [1, 0, 0, 0, 0, 0, 0, 0])] { z0 with fsize := 0xffffffff, extra := [2, 0, 0, 0, 1, 0, 8, 0, 1, 0, 0, 0, 0, 0, 0, 0] } () (fields _ (by decide))).1 [] (by decide) (by decide),
    fun h => no (h posix (fun _ => pure ()) 5 [(1, [1, 0, 0, 0, 0, 0, 0, 0])] { z0 with extra := [1, 0, 8, 0, 1, 0, 0, 0, 0, 0, 0, 0] } () (fields _ (by decide))).1 [] (by decide) (by decide),
    fun h => no (h posix (fun _ => pure ()) 6 [(0x7075, [1, 5, 0, 0, 0, 98])] { z0 with extra := [0x75, 0x70, 6, 0, 1, 5, 0, 0, 0, 98] } () (fields _ (by decide))).1 [] (by decide) (by decide),
    fun h => no (h posix (fun _ => pure ()) 5 [] { z0 with extra := [1, 0, 1, 0] } () (fields _ (by decide))).2 1 1 [] (by decide) (by decide) (by decide) (by decide)⟩

/-! ### `from_file`, `_for_archive` -/

abbrev Lg := List (String × T)
def stp {α : Type} (fail : List String) (n : String) (x : T) (a : α) : M Lg α := fun s => ((if fail.contains n = true then .error (.named "OSError" n) else .ok a), s ++ [(n, x)])
def w (mode : Nat := 0o100644) (year : Int := 1990) (fail : List String := []) : FromW Lg T Nat where
  isPathLike p := p.head? = some 33
  fspath p := stp fail "fspath" p (p.drop 1)
  stat p := stp fail "stat" p (mode, 7, 12)
  localtime t := stp fail "localtime" [t] [year, 1, 2, 3, 4, 5, 6, 7, 0]
  text p := p
  dropDrive t := stp fail "splitdrive" t t
  normpath t := stp fail "normpath" t t
/-- A directory has a size; the name is always that of the file; the years are always clamped; a name of a directory has no slash; `orig_filename` is the name as it was given; an exception of os.stat is passed over. -/
theorem from_wrong : ¬Only (FromSteps posix (w 0o40755)) (fun a => do let z ← fromFile posix (w 0o40755) a.1 a.2.1 a.2.2; return { z with fsize := 12 }) ∧ ¬Only (FromSteps posix w) (fun a => fromFile posix w a.1 none a.2.2) ∧
    ¬Only (FromSteps posix (w (year := 1970))) (fun a => fromFile posix (w (year := 1970)) a.1 a.2.1 false) ∧ ¬Only (FromSteps posix (w 0o40755)) (fun a => do let z ← fromFile posix (w 0o40755) a.1 a.2.1 a.2.2; return { z with name := z.name.dropLast }) ∧
    ¬Only (FromSteps posix w) (fun a => do let z ← fromFile posix w a.1 a.2.1 a.2.2; return { z with orig := a.2.1.getD a.1 }) ∧ ¬Only (FromSteps posix (w (fail := ["stat"]))) (fun a => fromFile posix { w with stat := fun p => stp [] "stat" p (0, 7, 0) } a.1 a.2.1 a.2.2) :=
  ⟨bad from_only posix (w 0o40755), ([97], none, true), [], bad from_only posix w, ([97], some [98], true), [], bad from_only posix (w (year := 1970)), ([97], none, true), [], bad from_only posix (w 0o40755), ([97], none, true), [],
    bad from_only posix w, ([97], some [47, 98], true), [], bad from_only posix (w (fail := ["stat"])), ([97], none, true), []⟩
theorem clamp_wrong : ¬ClampSpec (fun _ d => .ok d) ∧ ¬ClampSpec (fun _ => clampDate false) ∧ ¬ClampSpec (fun s d => if d = [2107] then .ok [2107, 12, 31, 23, 59, 59] else clampDate s d) :=
  ⟨fun h => no h.2.2 1979 [], fun h => no h.1 [1979], fun h => no h.2.2 2107 []⟩
theorem dropSeps_wrong : ¬DropSpec (fun _ p => .ok p) ∧ ¬DropSpec (fun o p => dropSeps o p |>.toOption.elim (.ok []) .ok) ∧ ¬DropSpec (fun _ p => dropSeps posix p) :=
  ⟨fun h => no (h posix [47] (by decide)).2 97 [] (by decide), fun h => no (h posix [47] (by decide)).1, fun h => no (h windows [92] (by decide)).2 97 [] (by decide)⟩
def dw (epoch : Option T) (fail : List String := []) : DateW Lg Nat where
  epoch := stp fail "epoch" [] epoch
  int t := stp fail "int" t 7
  gmtime n := stp fail "gmtime" [n.toNat] [1990, 1, 1, 0, 0, 0, 0, 1, 0]
  now := stp fail "now" [] 3
  localtime n := stp fail "localtime" [n] [2000, 1, 1, 0, 0, 0, 0, 1, 0]
/-- The variable is not looked at; an empty one is a number; the level is not set; all items of the time stay; a directory gets the attributes of a file. -/
theorem for_wrong : ¬Only (ForSteps (dw (some [55]))) (fun a => do let _ ← low (dw (some [55])).epoch; forArchive { dw none with epoch := fun s => (.ok none, s) } a.1 a.2) ∧
    ¬Only (ForSteps (dw (some []))) (fun a => forArchive (dw (some [55])) a.1 a.2) ∧ ¬Only (ForSteps (dw none)) (fun a => do let z ← self_; forArchive (dw none) a.1 a.2; set_ fun y => { y with level := z.level }) ∧
    ¬Only (ForSteps (dw none)) (fun a => do forArchive (dw none) a.1 a.2; set_ fun z => { z with date := z.date ++ [0] }) ∧ ¬Only (ForSteps (dw none)) (fun a => do forArchive (dw none) a.1 a.2; set_ fun z => { z with eattr := 0o600 * 65536 }) :=
  ⟨bad for_only (dw (some [55])), (8, some 3), (z0, []), bad for_only (dw (some [])), (8, some 3), (z0, []), bad for_only (dw none), (8, some 3), (z0, []), bad for_only (dw none), (8, some 3), (z0, []), bad for_only (dw none), (8, some 3), ({ z0 with name := [47] }, [])⟩

/-- For a directory that exists, whose name `normpath` and `splitdrive` leave as it is, there is no IndexError of a text. -/
def RootLaw (f : Os → FromW Lg T Nat → T → Option T → Bool → M Lg Info) : Prop := ∀ p : T, p ≠ [] → (f posix (w 0o40755) p none true []).1 ≠ .error (.indexError "string index out of range")
theorem root_refuted : ¬RootLaw fromFile := fun h => h [47] (by decide) (by decide +kernel)
end PyLean.TextLibs.Zf
