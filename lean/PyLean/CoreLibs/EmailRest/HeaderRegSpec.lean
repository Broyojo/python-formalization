import PyLean.CoreLibs.EmailRest.HeaderReg

/-! What the functions of Lib/email/headerregistry.py return, raise, change and call, for every outside -/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PyLean.CoreLibs.EmailRest

open PyLean
open PyLean.TextLibs.Sh
open PyLean.TextLibs.Lg (orV)
open PyLean.TextLibs.Op
open PyLean.CoreLibs.EmailMod
open PyLean.CoreLibs.Cli (raise tryX Tries tries_congr cs)

section
variable {U O : Type} (W : World U O)

/-! ### The properties that give one field -/

/-- The attribute `_display_name`, and nothing else is read or changed -/
def GetDisplayIs (self : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := Go h (W.attr "_display_name" self) s k
theorem getDisplay_only : Only (fun a s R => GetDisplayIs W a s (Ret R) (Err R)) (getDisplay W) := by same_e getDisplay GetDisplayIs [oneField]
/-- The attribute `_username`, and nothing else is read or changed -/
def GetUsernameIs (self : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := Go h (W.attr "_username" self) s k
theorem getUsername_only : Only (fun a s R => GetUsernameIs W a s (Ret R) (Err R)) (getUsername W) := by same_e getUsername GetUsernameIs [oneField]
/-- The attribute `_domain`, and nothing else is read or changed -/
def GetDomainIs (self : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := Go h (W.attr "_domain" self) s k
theorem getDomain_only : Only (fun a s R => GetDomainIs W a s (Ret R) (Err R)) (getDomain W) := by same_e getDomain GetDomainIs [oneField]
/-- The attribute `_name`, and nothing else is read or changed -/
def GetNameIs (self : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := Go h (W.attr "_name" self) s k
theorem getName_only : Only (fun a s R => GetNameIs W a s (Ret R) (Err R)) (getName W) := by same_e getName GetNameIs [oneField]
/-- The attribute `_datetime`, and nothing else is read or changed -/
def GetDatetimeIs (self : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := Go h (W.attr "_datetime" self) s k
theorem getDatetime_only : Only (fun a s R => GetDatetimeIs W a s (Ret R) (Err R)) (getDatetime W) := by same_e getDatetime GetDatetimeIs [oneField]
/-- The attribute `_groups`, and nothing else is read or changed -/
def GetGroupsIs (self : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := Go h (W.attr "_groups" self) s k
theorem getGroups_only : Only (fun a s R => GetGroupsIs W a s (Ret R) (Err R)) (getGroups W) := by same_e getGroups GetGroupsIs [oneField]
/-- The attribute `_major`, and nothing else is read or changed -/
def GetMajorIs (self : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := Go h (W.attr "_major" self) s k
theorem getMajor_only : Only (fun a s R => GetMajorIs W a s (Ret R) (Err R)) (getMajor W) := by same_e getMajor GetMajorIs [oneField]
/-- The attribute `_minor`, and nothing else is read or changed -/
def GetMinorIs (self : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := Go h (W.attr "_minor" self) s k
theorem getMinor_only : Only (fun a s R => GetMinorIs W a s (Ret R) (Err R)) (getMinor W) := by same_e getMinor GetMinorIs [oneField]
/-- The attribute `_version`, and nothing else is read or changed -/
def GetVersionIs (self : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := Go h (W.attr "_version" self) s k
theorem getVersion_only : Only (fun a s R => GetVersionIs W a s (Ret R) (Err R)) (getVersion W) := by same_e getVersion GetVersionIs [oneField]
/-- The attribute `_maintype`, and nothing else is read or changed -/
def GetMaintypeIs (self : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := Go h (W.attr "_maintype" self) s k
theorem getMaintype_only : Only (fun a s R => GetMaintypeIs W a s (Ret R) (Err R)) (getMaintype W) := by same_e getMaintype GetMaintypeIs [oneField]
/-- The attribute `_subtype`, and nothing else is read or changed -/
def GetSubtypeIs (self : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := Go h (W.attr "_subtype" self) s k
theorem getSubtype_only : Only (fun a s R => GetSubtypeIs W a s (Ret R) (Err R)) (getSubtype W) := by same_e getSubtype GetSubtypeIs [oneField]
/-- The attribute `_content_disposition`, and nothing else is read or changed -/
def GetDispositionIs (self : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := Go h (W.attr "_content_disposition" self) s k
theorem getDisposition_only : Only (fun a s R => GetDispositionIs W a s (Ret R) (Err R)) (getDisposition W) := by same_e getDisposition GetDispositionIs [oneField]
/-- The attribute `_cte`, and nothing else is read or changed -/
def GetCteIs (self : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := Go h (W.attr "_cte" self) s k
theorem getCte_only : Only (fun a s R => GetCteIs W a s (Ret R) (Err R)) (getCte W) := by same_e getCte GetCteIs [oneField]
/-- The attribute `_addresses`, and nothing else is read or changed -/
def GroupAddressesIs (self : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := Go h (W.attr "_addresses" self) s k
theorem groupAddresses_only : Only (fun a s R => GroupAddressesIs W a s (Ret R) (Err R)) (groupAddresses W) := by same_e groupAddresses GroupAddressesIs [oneField]

/-! ### Address and Group -/

/-- Username and domain as they are if there is no `addr_spec`. Else a TypeError if one of the two is true, and those of the parsed spec if it is good. -/
def AddrPartsIs (h : O → U → Prop) (u d spec : O) (s : U) (k : O × O → U → Prop) : Prop :=
  if W.isNone spec = true then gives (u, d) else
  let both (s : U) : Prop := raises "TypeError" (cs "addrspec specified when username and/or domain also specified")
  let go (s : U) : Prop :=
    after r := W.call "parser.get_addr_spec(_)" [spec]; after r := W.pair r; after b := W.truth r.2; if b = true then after t := W.call "_.format(_, _)" [W.s "Invalid addr_spec; only '{}' could be parsed from '{}'", r.1, spec]; h (W.exc "ValueError" [t]) s else
    after l := W.attr "all_defects" r.1; after b := W.truth l; if b = true then after l := W.attr "all_defects" r.1; after x := W.call "_[_]" [l, W.int 0]; h x s else
    after u := W.attr "local_part" r.1; after d := W.attr "domain" r.1; gives (u, d)
  after b := W.truth u; if b = true then both s else after b := W.truth d; if b = true then both s else go s
theorem addrParts_is {h : O → U → Prop} {u d p : O} {s : U} {k : O × O → U → Prop} : Tries (addrParts W u d p s) k h ↔ AddrPartsIs W h u d p s k := by
  part_e addrParts AddrPartsIs []
/-- A carriage return or a line feed in one of the four arguments, joined without those that are false, is a ValueError. If `addr_spec` is None the parts are the arguments, an empty text for each that is left out. Else username and domain must both be false, or a TypeError is raised; `get_addr_spec` parses it; a rest that is true is a ValueError with what was parsed; the first of its defects is raised; and username and domain are its `local_part` and `domain`. At the end `_display_name`, `_username` and `_domain` are set; nothing is set if anything is raised. -/
def AddressInitIs (a : O × Option O × Option O × Option O × Option O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let e := W.s ""
  let bad (s : U) : Prop := raises "ValueError" (cs "invalid arguments; address parts cannot contain CR or LF")
  after f := W.call "filter(_, _)" [W.none, W.tup [a.2.1.getD e, a.2.2.1.getD e, a.2.2.2.1.getD e, a.2.2.2.2.getD W.none]]; after i := W.call "_.join(_)" [e, f];
  after b := W.test "_ in _" [W.s "\r", i]; if b = true then bad s else after b := W.test "_ in _" [W.s "\n", i]; if b = true then bad s else
  AddrPartsIs W h (a.2.2.1.getD e) (a.2.2.2.1.getD e) (a.2.2.2.2.getD W.none) s fun p s => put "_display_name" a.1 (a.2.1.getD e); put "_username" a.1 p.1; put "_domain" a.1 p.2; gives ()
theorem addressInit_only : Only (fun a s R => AddressInitIs W a s (Ret R) (Err R)) (addressInit W) := by same_e addressInit AddressInitIs [addrParts_is]
/-- `x`, or `quote_string(x)` if the set of characters is not disjoint from it -/
def QuotedIs (h : O → U → Prop) (set : String) (x : O) (s : U) (k : O → U → Prop) : Prop := ask b := (set ++ ".isdisjoint(_)") [x]; if b = false then Go h (W.call "parser.quote_string(_)" [x]) s k else gives x
theorem quoted_is {h : O → U → Prop} {set : String} {x : O} {s : U} {k : O → U → Prop} : Tries (quoted W set x s) k h ↔ QuotedIs W h set x s k := by part_e quoted QuotedIs []
/-- What `==` of this attribute of both gives -/
def SameIs (h : O → U → Prop) (name : String) (x y : O) (s : U) (k : O → U → Prop) : Prop := after a := W.attr name x; after b := W.attr name y; Go h (W.call "_ == _" [a, b]) s k
theorem same_is {h : O → U → Prop} {n : String} {x y : O} {s : U} {k : O → U → Prop} : Tries (sameField W n x y s) k h ↔ SameIs W h n x y s k := by part_e sameField SameIs []
/-- The username, by `quote_string` if it has one of `DOT_ATOM_ENDS`; if the domain is true, then `@` and the domain. Without a domain it is `<>` if the username is false, and else the username. -/
def AddrSpecIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after u := W.attr "username" a; QuotedIs W h "parser.DOT_ATOM_ENDS" u s fun lp s => after d := W.attr "domain" a; after b := W.truth d;
  if b = true then after l := W.call "_ + _" [lp, W.s "@"]; after d := W.attr "domain" a; Go h (W.call "_ + _" [l, d]) s k else after b := W.truth lp; if b = false then gives (W.s "<>") else gives lp
theorem addrSpec_only : Only (fun a s R => AddrSpecIs W a s (Ret R) (Err R)) (addrSpec W) := by same_e addrSpec AddrSpecIs [quoted_is]
/-- The name of the class and the reprs of display_name, username and domain, in the format that is written there -/
def AddressReprIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after c := W.attr "__class__" a; after c := W.attr "__name__" c; after d := W.attr "display_name" a; after u := W.attr "username" a; after m := W.attr "domain" a; Go h (W.call "_.format(_, _, _, _)" [W.s "{}(display_name={!r}, username={!r}, domain={!r})", c, d, u, m]) s k
theorem addressRepr_only : Only (fun a s R => AddressReprIs W a s (Ret R) (Err R)) (addressRepr W) := by same_e addressRepr AddressReprIs []
/-- The display name, by `quote_string` if it has one of `SPECIALS`. If it is true, that, a blank and `addr_spec` in `<` and `>`, with nothing between these for the spec `<>`. Else `addr_spec`. -/
def AddressStrIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after d := W.attr "display_name" a; QuotedIs W h "parser.SPECIALS" d s fun d s => after b := W.truth d;
  if b = true then
    after x := W.attr "addr_spec" a; after b := W.test "_ == _" [x, W.s "<>"]; if b = true then Go h (W.call "_.format(_, _)" [W.s "{} <{}>", d, W.s ""]) s k else after x := W.attr "addr_spec" a; Go h (W.call "_.format(_, _)" [W.s "{} <{}>", d, x]) s k
  else Go h (W.attr "addr_spec" a) s k
theorem addressStr_only : Only (fun a s R => AddressStrIs W a s (Ret R) (Err R)) (addressStr W) := by same_e addressStr AddressStrIs [quoted_is]
/-- NotImplemented for another that is not an Address. Else display names, usernames and domains are compared in this order; the first comparison that gives something false is the result, and the last one if none does. -/
def AddressEqIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after b := W.test "isinstance(_, Address)" [a.2]; if b = false then gives (W.glob "NotImplemented") else
  SameIs W h "display_name" a.1 a.2 s fun x s => after b := W.truth x; if b = true then (SameIs W h "username" a.1 a.2 s fun x s => after b := W.truth x; if b = true then SameIs W h "domain" a.1 a.2 s k else gives x) else gives x
theorem addressEq_only : Only (fun a s R => AddressEqIs W a s (Ret R) (Err R)) (addressEq W) := by same_e addressEq AddressEqIs [same_is, andV]
/-- `_display_name` is the name, None if left out. `_addresses` is a tuple of the addresses, an empty one if they are false or left out. -/
def GroupInitIs (a : O × Option O × Option O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  put "_display_name" a.1 (a.2.1.getD W.none); after b := W.truth (a.2.2.getD W.none); if b = true then after t := W.call "tuple(_)" [a.2.2.getD W.none]; put "_addresses" a.1 t; gives () else after t := W.call "tuple()" []; put "_addresses" a.1 t; gives ()
theorem groupInit_only : Only (fun a s R => GroupInitIs W a s (Ret R) (Err R)) (groupInit W) := by same_e groupInit GroupInitIs []
/-- The name of the class and the reprs of display_name and addresses, in the format that is written there, which has no `)` at its end -/
def GroupReprIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after c := W.attr "__class__" a; after c := W.attr "__name__" c; after d := W.attr "display_name" a; after m := W.attr "addresses" a; Go h (W.call "_.format(_, _, _)" [W.s "{}(display_name={!r}, addresses={!r}", c, d, m]) s k
theorem groupRepr_only : Only (fun a s R => GroupReprIs W a s (Ret R) (Err R)) (groupRepr W) := by same_e groupRepr GroupReprIs []
/-- The name, by `quote_string` if it is not None and has one of `SPECIALS`; a colon; a blank and the texts of the addresses with a comma and a blank between, nothing if that is empty; a semicolon. -/
def GroupTextIs (n : Nat) (h : O → U → Prop) (self : O) (s : U) (k : O → U → Prop) : Prop :=
  let go (d : O) (s : U) : Prop :=
    after l := W.attr "addresses" self; Over W h n l [] (fun l x s k => after t := W.text x; gives (l ++ [W.str t])) s fun l s =>
    after j := W.call "_.join(_)" [W.s ", ", W.lst l]; after b := W.truth j; if b = true then after j := W.call "_ + _" [W.s " ", j]; Go h (W.call "_.format(_, _)" [W.s "{}:{};", d, j]) s k else Go h (W.call "_.format(_, _)" [W.s "{}:{};", d, j]) s k
  after d := W.attr "display_name" self; if W.isNone d = true then go d s else QuotedIs W h "parser.SPECIALS" d s go
theorem groupText_is {n : Nat} {h : O → U → Prop} {x : O} {s : U} {k : O → U → Prop} : Tries (groupText W n x s) k h ↔ GroupTextIs W n h x s k := by part_e groupText GroupTextIs [quoted_is]
/-- The text of the address if the display name is None and there is just one. Else the name, by `quote_string` if it is not None and has one of `SPECIALS`, a colon, a blank and the texts of the addresses with a comma and a blank between, nothing if that is empty, and a semicolon; a name that is None is formatted as it is, so that the text begins with `None:`. -/
def GroupStrIs (n : Nat) (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after d := W.attr "display_name" a; if W.isNone d = false then GroupTextIs W n h a s k else after l := W.attr "addresses" a; after m := W.num "len(_)" [l]; if m ≠ 1 then GroupTextIs W n h a s k else
  after l := W.attr "addresses" a; after x := W.call "_[_]" [l, W.int 0]; after t := W.text x; gives (W.str t)
theorem groupStr_only (n : Nat) : Only (fun a s R => GroupStrIs W n a s (Ret R) (Err R)) (groupStr W n) := by same_e groupStr GroupStrIs [groupText_is]
/-- NotImplemented for another that is not a Group. Else the comparison of the display names if that is false, and else that of the addresses. -/
def GroupEqIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after b := W.test "isinstance(_, Group)" [a.2]; if b = false then gives (W.glob "NotImplemented") else
  SameIs W h "display_name" a.1 a.2 s fun x s => after b := W.truth x; if b = true then SameIs W h "addresses" a.1 a.2 s k else gives x
theorem groupEq_only : Only (fun a s R => GroupEqIs W a s (Ret R) (Err R)) (groupEq W) := by same_e groupEq GroupEqIs [same_is, andV]

/-! ### BaseHeader -/

/-- A new dict with an empty list `defects` goes with the value to `parse` of the class. Then `decoded` of it, by `_sanitize` if it has surrogates, which is stored too, is the text of the new str of the class. `decoded` is taken out of the dict, and `init` gets the name and the rest as keywords. The new object is the result, whatever `init` gives. -/
def HeaderNewIs (a : O × O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after d := W.call "{_: _}" [W.s "defects", W.lst []]; then! W.call "_.parse(_, _)" [a.1, a.2.2, d]
  ; let make (s : U) : Prop := after x := W.call "_[_]" [d, W.s "decoded"]; after o := W.call "str.__new__(_, _)" [a.1, x]; then! W.call "del _[_]" [d, W.s "decoded"]; then! W.call "_.init(_, **_)" [o, a.2.1, d]; gives o
  after x := W.call "_[_]" [d, W.s "decoded"]; ask b := "utils._has_surrogates(_)" [x]; if b = true then after x := W.call "_[_]" [d, W.s "decoded"]; after y := W.call "utils._sanitize(_)" [x]; then! W.call "_[_] = _" [d, W.s "decoded", y]; make s else make s
theorem headerNew_only : Only (fun a s R => HeaderNewIs W a s (Ret R) (Err R)) (headerNew W) := by same_e headerNew HeaderNewIs []
/-- `_name`, `_parse_tree` and `_defects` are set, in this order. -/
def HdrInitIs (a : O × O × O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop := put "_name" a.1 a.2.1; put "_parse_tree" a.1 a.2.2.1; put "_defects" a.1 a.2.2.2; gives ()
theorem baseInit_only' : Only (fun a s R => HdrInitIs W a s (Ret R) (Err R)) (baseInit' W) := by same_e baseInit' HdrInitIs []
/-- A tuple of `_defects` -/
def GetDefectsIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after d := W.attr "_defects" a; Go h (W.call "tuple(_)" [d]) s k
theorem getDefects_only : Only (fun a s R => GetDefectsIs W a s (Ret R) (Err R)) (getDefects W) := by same_e getDefects GetDefectsIs []
/-- `_reconstruct_header`, the name of the class, its `__bases__` and the text for it, and `__getstate__()` -/
def ReduceIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after c := W.attr "__class__" a; after c := W.attr "__name__" c; after b := W.attr "__class__" a; after b := W.attr "__bases__" b; after t := W.text a; after g := W.call "_.__getstate__()" [a]; gives (W.tup [W.glob "_reconstruct_header", W.tup [c, b, W.str t], g])
theorem reduce_only : Only (fun a s R => ReduceIs W a s (Ret R) (Err R)) (reduce W) := by same_e reduce ReduceIs []
/-- `str.__new__` of the class with the value; neither `parse` nor `init` is called -/
def ReconstructIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  Go h (W.call "str.__new__(_, _)" [a.1, a.2]) s k
theorem reconstruct_only : Only (fun a s R => ReconstructIs W a s (Ret R) (Err R)) (reconstruct W) := by same_e reconstruct ReconstructIs []
/-- A parser.Header is made of a HeaderLabel with the name and `:`; then, if `_parse_tree` is true, a list with a blank as white space is appended; and in any case `_parse_tree`. The result is its `fold` with the policy. The object is not changed. -/
def FoldHeaderIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after x := W.attr "name" a.1; after x := W.call "parser.ValueTerminal(_, _)" [x, W.s "header-name"]; after y := W.call "parser.ValueTerminal(_, _)" [W.s ":", W.s "header-sep"]; after l := W.call "parser.HeaderLabel(_)" [W.lst [x, y]]; after m := W.call "parser.Header(_)" [W.lst [l]]
  ; let rest (s : U) : Prop := after t := W.attr "_parse_tree" a.1; then! W.call "_.append(_)" [m, t]; Go h (W.call "_.fold(policy=_)" [m, a.2]) s k
  after t := W.attr "_parse_tree" a.1; after b := W.truth t; if b = true then after w := W.call "parser.WhiteSpaceTerminal(_, _)" [W.s " ", W.s "fws"]; after c := W.call "parser.CFWSList(_)" [W.lst [w]]; then! W.call "_.append(_)" [m, c]; rest s else rest s
theorem foldHeader_only : Only (fun a s R => FoldHeaderIs W a s (Ret R) (Err R)) (foldHeader W) := by same_e foldHeader FoldHeaderIs []
/-- A new class with the name, the bases and a new empty dict, and its `_reconstruct` of the value -/
def ReconstructHeaderIs (a : O × O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after d := W.call "{}" []; after t := W.call "type(_, _, _)" [a.1, a.2.1, d]; Go h (W.call "_._reconstruct(_)" [t, a.2.2]) s k
theorem reconstructHeader_only : Only (fun a s R => ReconstructHeaderIs W a s (Ret R) (Err R)) (reconstructHeader W) := by same_e reconstructHeader ReconstructHeaderIs []

/-! ### parse and init of the classes -/

/-- `kw.pop(name)`: the first value with this name, and the other pairs in their order; without it a KeyError with the name -/
def PopIs (h : O → U → Prop) (name : String) (kw : List (String × O)) (s : U) (k : O × List (String × O) → U → Prop) : Prop :=
  match kw.find? (·.1 == name) with | some p => gives (p.2, kw.eraseP (·.1 == name)) | none => h (W.exc "KeyError" [W.s name]) s
theorem popKw_is {h : O → U → Prop} {n : String} {l : List (String × O)} {s : U} {k : O × List (String × O) → U → Prop} : Tries (popKw W n l s) k h ↔ PopIs W h n l s k := by
  unfold popKw PopIs; cases l.find? (·.1 == n) <;> push [failO]
/-- `init` of the next class with `*args` and the rest of `**kw`; its value is not used. -/
def SuperIs (h : O → U → Prop) (self args kw : O) (s : U) (k : Unit → U → Prop) : Prop := then! W.call "super().init(*_, **_)" [self, args, kw]; gives ()
/-- `parse_tree` is what `value_parser` of the class gives for the value, and `decoded` its text. -/
def ParseUnstructuredIs (a : O × O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  after t := W.call "_.value_parser(_)" [a.1, a.2.1]; then! W.call "_[_] = _" [a.2.2, W.s "parse_tree", t]; after t := W.call "_[_]" [a.2.2, W.s "parse_tree"]; after x := W.text t; then! W.call "_[_] = _" [a.2.2, W.s "decoded", W.str x]; gives ()
theorem parseUnstructured_only : Only (fun a s R => ParseUnstructuredIs W a s (Ret R) (Err R)) (parseUnstructured W) := by same_e parseUnstructured ParseUnstructuredIs []
/-- `datetime` is the value, `decoded` its `format_datetime`, and `parse_tree` what `value_parser` makes of that. -/
def DateOfIs (h : O → U → Prop) (cls d v : O) (s : U) (k : Unit → U → Prop) : Prop :=
  then! W.call "_[_] = _" [d, W.s "datetime", v]; after x := W.call "_[_]" [d, W.s "datetime"]; after x := W.call "utils.format_datetime(_)" [x]; then! W.call "_[_] = _" [d, W.s "decoded", x]; after x := W.call "_[_]" [d, W.s "decoded"]; after x := W.call "_.value_parser(_)" [cls, x]; then! W.call "_[_] = _" [d, W.s "parse_tree", x]; gives ()
theorem dateOf_is {h : O → U → Prop} {c d v : O} {s : U} {k : Unit → U → Prop} : Tries (dateOf W c d v s) k h ↔ DateOfIs W h c d v s k := by part_e dateOf DateOfIs []
/-- Nothing for a value that is false: a HeaderMissingRequiredValue goes to `defects`, `datetime` is None, `decoded` empty, `parse_tree` an empty TokenList. A text is `decoded` as it is and parsed by `parsedate_to_datetime`; for a ValueError an InvalidDateDefect goes to `defects`, `datetime` is None and `parse_tree` an empty TokenList, and `decoded` stays the text. A parsed date, and a value that is not a text, is `datetime`; `decoded` is then its `format_datetime`, and `parse_tree` what `value_parser` makes of that. -/
def ParseDateIs (a : O × O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let d := a.2.2
  after b := W.truth a.2.1; if b = false then
    after l := W.call "_[_]" [d, W.s "defects"]; after x := W.call "errors.HeaderMissingRequiredValue()" []; then! W.call "_.append(_)" [l, x]; then! W.call "_[_] = _" [d, W.s "datetime", W.none]; then! W.call "_[_] = _" [d, W.s "decoded", W.s ""]; after t := W.call "parser.TokenList()" []; then! W.call "_[_] = _" [d, W.s "parse_tree", t]; gives ()
  else after b := W.test "isinstance(_, str)" [a.2.1]; if b = false then DateOfIs W h a.1 d a.2.1 s k else
    then! W.call "_[_] = _" [d, W.s "decoded", a.2.1];
    after x := W.call "utils.parsedate_to_datetime(_)" [a.2.1] except "ValueError" as e =>
      (after l := W.call "_[_]" [d, W.s "defects"]; after x := W.call "errors.InvalidDateDefect(_)" [W.s "Invalid date value or format"]; then! W.call "_.append(_)" [l, x]; then! W.call "_[_] = _" [d, W.s "datetime", W.none]; after t := W.call "parser.TokenList()" []; then! W.call "_[_] = _" [d, W.s "parse_tree", t]; gives ());
    DateOfIs W h a.1 d x s k
theorem parseDate_only : Only (fun a s R => ParseDateIs W a s (Ret R) (Err R)) (parseDate W) := by same_e parseDate ParseDateIs [dateOf_is, addDefect]
/-- `_datetime` is the keyword `datetime`, a KeyError if it is not there; the other arguments go to `init` of the next class. -/
def InitDateIs (a : O × O × List (String × O)) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  PopIs W h "datetime" a.2.2 s fun p s => put "_datetime" a.1 p.1; SuperIs W h a.1 a.2.1 (namesOf W p.2) s k
theorem initDate_only : Only (fun a s R => InitDateIs W a s (Ret R) (Err R)) (initDate W) := by same_e initDate InitDateIs [popKw_is, superInit, SuperIs]
/-- The list that `get_address_list` gives; if the rest is true, an AssertionError -/
def AddressParserIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after r := W.call "parser.get_address_list(_)" [a]; after r := W.pair r; after b := W.truth r.2; if b = true then raises "AssertionError" (cs "this should not happen") else gives r.1
theorem addressParser_only : Only (fun a s R => AddressParserIs W a s (Ret R) (Err R)) (addressParser W) := by same_e addressParser AddressParserIs []
/-- An Address of display_name, local_part and domain, an empty text for each that is false -/
def MailboxIs (h : O → U → Prop) (m : O) (s : U) (k : O → U → Prop) : Prop :=
  let or' (name : String) (s : U) (k : O → U → Prop) : Prop := after x := W.attr name m; after b := W.truth x; if b = true then gives x else gives (W.s "")
  or' "display_name" s fun a s => or' "local_part" s fun b s => or' "domain" s fun c s => Go h (W.call "Address(_, _, _)" [a, b, c]) s k
theorem mailbox_is {h : O → U → Prop} {m : O} {s : U} {k : O → U → Prop} : Tries (mailbox W m s) k h ↔ MailboxIs W h m s k := by part_e mailbox MailboxIs []
/-- One more Group, of the display name of the address and the Addresses of `all_mailboxes` -/
def GroupOfIs (n : Nat) (h : O → U → Prop) (l : List O) (x : O) (s : U) (k : List O → U → Prop) : Prop :=
  after d := W.attr "display_name" x; after m := W.attr "all_mailboxes" x; Over W h n m [] (fun l m s k => MailboxIs W h m s fun y s => gives (l ++ [y])) s fun m s => after g := W.call "Group(_, _)" [d, W.lst m]; gives (l ++ [g])
theorem groupOf_is {n : Nat} {h : O → U → Prop} {l : List O} {x : O} {s : U} {k : List O → U → Prop} : Tries (groupOf W n l x s) k h ↔ GroupOfIs W n h l x s k := by part_e groupOf GroupOfIs [mailbox_is]
/-- One more: the item if it has `addresses`, else a Group with no name of it alone -/
def GroupItemIs (h : O → U → Prop) (l : List O) (x : O) (s : U) (k : List O → U → Prop) : Prop := after b := W.test "hasattr(_, 'addresses')" [x]; if b = false then after g := W.call "Group(_, _)" [W.none, W.lst [x]]; gives (l ++ [g]) else gives (l ++ [x])
theorem groupItem_is {h : O → U → Prop} {l : List O} {x : O} {s : U} {k : List O → U → Prop} : Tries (groupItem W l x s) k h ↔ GroupItemIs W h l x s k := by part_e groupItem GroupItemIs []
/-- The groups and the defects of a value: of a text those of its tree, which is stored; of anything else the items, or the value itself if it has no `__iter__`, and an empty list -/
def GroupsOfIs (n : Nat) (h : O → U → Prop) (cls v d : O) (s : U) (k : List O × O → U → Prop) : Prop :=
  after b := W.test "isinstance(_, str)" [v]; if b = true then
    after t := W.call "_.value_parser(_)" [cls, v]; then! W.call "_[_] = _" [d, W.s "parse_tree", t]; after l := W.attr "addresses" t; Over W h n l [] (GroupOfIs W n h) s fun g s => after x := W.attr "all_defects" t; after x := W.call "list(_)" [x]; gives (g, x)
  else after b := W.test "hasattr(_, '__iter__')" [v]; if b = false then GroupItemIs W h [] v s fun g s => gives (g, W.lst []) else Over W h n v [] (GroupItemIs W h) s fun g s => gives (g, W.lst [])
theorem groupsOf_is {n : Nat} {h : O → U → Prop} {c v d : O} {s : U} {k : List O × O → U → Prop} : Tries (groupsOf W n c v d s) k h ↔ GroupsOfIs W n h c v d s k := by part_e groupsOf GroupsOfIs [groupOf_is, groupItem_is]
/-- A text goes to `value_parser`, whose tree is `parse_tree`. Each of its `addresses` becomes a Group of the display name and of an Address for each of `all_mailboxes`, made of display_name, local_part and domain, an empty text for each that is false; the defects are a new list of `all_defects`. Any other value is one item if it has no `__iter__`, and else its items; an item without the attribute `addresses` becomes a Group with no name of it alone; the defects are an empty list. Then `groups`, `defects` and `decoded` are set, the last to the texts of the groups with a comma and a blank between; and if `parse_tree` is not there yet, it is what `value_parser` makes of `decoded`. -/
def ParseAddressIs (n : Nat) (a : O × O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let d := a.2.2
  GroupsOfIs W n h a.1 a.2.1 d s fun g s => then! W.call "_[_] = _" [d, W.s "groups", W.lst g.1]; then! W.call "_[_] = _" [d, W.s "defects", g.2];
  Each (fun l x s k => after t := W.text x; gives (l ++ [W.str t])) g.1 [] s fun l s => after t := W.call "_.join(_)" [W.s ", ", W.lst l]; then! W.call "_[_] = _" [d, W.s "decoded", t];
  after b := W.test "_ in _" [W.s "parse_tree", d]; if b = false then after x := W.call "_[_]" [d, W.s "decoded"]; after t := W.call "_.value_parser(_)" [a.1, x]; then! W.call "_[_] = _" [d, W.s "parse_tree", t]; gives () else gives ()
theorem parseAddress_only (n : Nat) : Only (fun a s R => ParseAddressIs W n a s (Ret R) (Err R)) (parseAddress W n) := by same_e parseAddress ParseAddressIs [groupsOf_is]
/-- `_groups` is a tuple of the keyword `groups`, a KeyError if it is not there; `_addresses` is None; the other arguments go to `init` of the next class. -/
def InitAddressIs (a : O × O × List (String × O)) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  PopIs W h "groups" a.2.2 s fun p s => after t := W.call "tuple(_)" [p.1]; put "_groups" a.1 t; put "_addresses" a.1 W.none; SuperIs W h a.1 a.2.1 (namesOf W p.2) s k
theorem initAddress_only : Only (fun a s R => InitAddressIs W a s (Ret R) (Err R)) (initAddress W) := by same_e initAddress InitAddressIs [popKw_is, superInit, SuperIs]
/-- `_addresses`; if that is None, it is first set to a tuple of the addresses of all groups in their order. -/
def GetAddressesIs (n : Nat) (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after x := W.attr "_addresses" a; if W.isNone x = true then
    after g := W.attr "_groups" a; Over W h n g [] (fun l g s k => after m := W.attr "addresses" g; Over W h n m l (fun l x s k => gives (l ++ [x])) s k) s fun l s => put "_addresses" a (W.tup l); Go h (W.attr "_addresses" a) s k
  else Go h (W.attr "_addresses" a) s k
theorem getAddresses_only (n : Nat) : Only (fun a s R => GetAddressesIs W n a s (Ret R) (Err R)) (getAddresses W n) := by same_e getAddresses GetAddressesIs []
/-- The first of `addresses` if there is just one, and else a ValueError with the name of the header -/
def GetAddressIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after l := W.attr "addresses" a; after m := W.num "len(_)" [l]; if m ≠ 1 then after x := W.attr "name" a; after t := W.call "_.format(_)" [W.s "value of single address header {} is not a single address", x]; h (W.exc "ValueError" [t]) s else after l := W.attr "addresses" a; Go h (W.call "_[_]" [l, W.int 0]) s k
theorem getAddress_only : Only (fun a s R => GetAddressIs W a s (Ret R) (Err R)) (getAddress W) := by same_e getAddress GetAddressIs []
/-- `parse_tree` is what `value_parser` gives for the value, `decoded` its text, and `defects` is extended by its `all_defects`. -/
def ParseTreeIs (h : O → U → Prop) (a : O × O × O) (s : U) (k : O → U → Prop) : Prop :=
  after t := W.call "_.value_parser(_)" [a.1, a.2.1]; then! W.call "_[_] = _" [a.2.2, W.s "parse_tree", t]; after x := W.text t; then! W.call "_[_] = _" [a.2.2, W.s "decoded", W.str x]; after l := W.call "_[_]" [a.2.2, W.s "defects"]; after x := W.attr "all_defects" t; then! W.call "_.extend(_)" [l, x]; gives t
theorem parseTree_is {h : O → U → Prop} {c v d : O} {s : U} {k : O → U → Prop} : Tries (parseTree W c v d s) k h ↔ ParseTreeIs W h (c, v, d) s k := by part_e parseTree ParseTreeIs []
/-- `parse_tree` is what `value_parser` gives, `decoded` its text, and `defects` is extended by its `all_defects`. `major` is that of the tree, None if `minor` of the tree is None; `minor` is that of the tree; `version` is the two with a dot between, None if `minor` is None. -/
def ParseVersionIs (a : O × O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  ParseTreeIs W h a s fun t s => after m := W.attr "minor" t
  ; let rest (s : U) : Prop :=
      after m := W.attr "minor" t; then! W.call "_[_] = _" [a.2.2, W.s "minor", m]; after m := W.attr "minor" t; if W.isNone m = false then
        after x := W.call "_[_]" [a.2.2, W.s "major"]; after y := W.call "_[_]" [a.2.2, W.s "minor"]; after v := W.call "_.format(_, _)" [W.s "{}.{}", x, y]; then! W.call "_[_] = _" [a.2.2, W.s "version", v]; gives ()
      else then! W.call "_[_] = _" [a.2.2, W.s "version", W.none]; gives ()
  if W.isNone m = true then then! W.call "_[_] = _" [a.2.2, W.s "major", W.none]; rest s else after x := W.attr "major" t; then! W.call "_[_] = _" [a.2.2, W.s "major", x]; rest s
theorem parseVersion_only : Only (fun a s R => ParseVersionIs W a s (Ret R) (Err R)) (parseVersion W) := by same_e parseVersion ParseVersionIs [parseTree_is]
/-- `_version`, `_major` and `_minor` are the keywords `version`, `major` and `minor`, in this order, a KeyError for the first that is not there; the other arguments go to `init` of the next class. -/
def InitVersionIs (a : O × O × List (String × O)) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  PopIs W h "version" a.2.2 s fun p s => put "_version" a.1 p.1; PopIs W h "major" p.2 s fun p s => put "_major" a.1 p.1; PopIs W h "minor" p.2 s fun p s => put "_minor" a.1 p.1; SuperIs W h a.1 a.2.1 (namesOf W p.2) s k
theorem initVersion_only : Only (fun a s R => InitVersionIs W a s (Ret R) (Err R)) (initVersion W) := by same_e initVersion InitVersionIs [popKw_is, superInit, SuperIs]
/-- `parse_tree` is what `value_parser` gives, `decoded` its text, and `defects` is extended by its `all_defects`. `params` is a new empty dict if the tree's `params` is None, and else a dict of its pairs in their order, each name by `_sanitize` and in lower case, each value by `_sanitize`. -/
def ParseParamsIs (n : Nat) (a : O × O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  ParseTreeIs W h a s fun t s => after p := W.attr "params" t; if W.isNone p = true then after d := W.call "{}" []; then! W.call "_[_] = _" [a.2.2, W.s "params", d]; gives () else
  after p := W.attr "params" t; OverP W h n p [] (fun l p s k => after x := W.call "utils._sanitize(_)" [p.1]; after x := W.call "_.lower()" [x]; after y := W.call "utils._sanitize(_)" [p.2]; gives (l ++ [W.tup [x, y]])) s fun l s => after d := W.call "dict(_)" [W.lst l]; then! W.call "_[_] = _" [a.2.2, W.s "params", d]; gives ()
theorem parseParams_only (n : Nat) : Only (fun a s R => ParseParamsIs W n a s (Ret R) (Err R)) (parseParams W n) := by same_e parseParams ParseParamsIs [parseTree_is]
/-- `_params` is the keyword `params`, a KeyError if it is not there; the other arguments go to `init` of the next class. -/
def InitParamsIs (a : O × O × List (String × O)) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  PopIs W h "params" a.2.2 s fun p s => put "_params" a.1 p.1; SuperIs W h a.1 a.2.1 (namesOf W p.2) s k
theorem initParams_only : Only (fun a s R => InitParamsIs W a s (Ret R) (Err R)) (initParams W) := by same_e initParams InitParamsIs [popKw_is, superInit, SuperIs]
/-- A frozendict of `_params` -/
def GetParamsIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after p := W.attr "_params" a; Go h (W.call "frozendict(_)" [p]) s k
theorem getParams_only : Only (fun a s R => GetParamsIs W a s (Ret R) (Err R)) (getParams W) := by same_e getParams GetParamsIs []
/-- `_sanitize` of an attribute of `_parse_tree` -/
def CleanIs (h : O → U → Prop) (name : String) (self : O) (s : U) (k : O → U → Prop) : Prop := after t := W.attr "_parse_tree" self; after x := W.attr name t; Go h (W.call "utils._sanitize(_)" [x]) s k
theorem clean_is {h : O → U → Prop} {n : String} {x : O} {s : U} {k : O → U → Prop} : Tries (cleanPart W n x s) k h ↔ CleanIs W h n x s k := by part_e cleanPart CleanIs []
/-- First `init` of the next class with all arguments; then `_maintype` and `_subtype` are those of `_parse_tree`, by `_sanitize`. -/
def InitTypeIs (a : O × O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  then! W.call "super().init(*_, **_)" [a.1, a.2.1, a.2.2]; CleanIs W h "maintype" a.1 s fun x s => put "_maintype" a.1 x; CleanIs W h "subtype" a.1 s fun x s => put "_subtype" a.1 x; gives ()
theorem initType_only : Only (fun a s R => InitTypeIs W a s (Ret R) (Err R)) (initType W) := by same_e initType InitTypeIs [clean_is]
/-- The main type, a slash and the subtype -/
def ContentTypeIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after m := W.attr "maintype" a; after x := W.call "_ + _" [m, W.s "/"]; after y := W.attr "subtype" a; Go h (W.call "_ + _" [x, y]) s k
theorem contentType_only : Only (fun a s R => ContentTypeIs W a s (Ret R) (Err R)) (contentType W) := by same_e contentType ContentTypeIs []
/-- First `init` of the next class with all arguments; then `_content_disposition` is that of `_parse_tree`, by `_sanitize` if it is not None. -/
def InitDispositionIs (a : O × O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  then! W.call "super().init(*_, **_)" [a.1, a.2.1, a.2.2]; after t := W.attr "_parse_tree" a.1; after x := W.attr "content_disposition" t; if W.isNone x = true then put "_content_disposition" a.1 x; gives () else after y := W.call "utils._sanitize(_)" [x]; put "_content_disposition" a.1 y; gives ()
theorem initDisposition_only : Only (fun a s R => InitDispositionIs W a s (Ret R) (Err R)) (initDisposition W) := by same_e initDisposition InitDispositionIs []
/-- First `init` of the next class with all arguments; then `_cte` is `cte` of `_parse_tree`, by `_sanitize`. -/
def InitCteIs (a : O × O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  then! W.call "super().init(*_, **_)" [a.1, a.2.1, a.2.2]; CleanIs W h "cte" a.1 s fun x s => put "_cte" a.1 x; gives ()
theorem initCte_only : Only (fun a s R => InitCteIs W a s (Ret R) (Err R)) (initCte W) := by same_e initCte InitCteIs [clean_is]
/-- `parse_tree` is what `value_parser` of the class gives for the value, `decoded` its text, and `defects` is extended by its `all_defects`. -/
def ParseCteIs (a : O × O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  ParseTreeIs W h a s fun t s => gives ()
theorem parseCte_only : Only (fun a s R => ParseCteIs W a s (Ret R) (Err R)) (parseCte W) := by same_e parseCte ParseCteIs [parseTree_is]
/-- `parse_tree` is what `value_parser` of the class gives for the value, `decoded` its text, and `defects` is extended by its `all_defects`. -/
def ParseMessageIdIs (a : O × O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  ParseTreeIs W h a s fun t s => gives ()
theorem parseMessageId_only : Only (fun a s R => ParseMessageIdIs W a s (Ret R) (Err R)) (parseMessageId W) := by same_e parseMessageId ParseMessageIdIs [parseTree_is]
/-- `parse_tree` is what `value_parser` of the class gives for the value, `decoded` its text, and `defects` is extended by its `all_defects`. -/
def ParseReferencesIs (a : O × O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  ParseTreeIs W h a s fun t s => gives ()
theorem parseReferences_only : Only (fun a s R => ParseReferencesIs W a s (Ret R) (Err R)) (parseReferences W) := by same_e parseReferences ParseReferencesIs [parseTree_is]

/-! ### HeaderRegistry -/

/-- `registry` is a new empty dict, `base_class` is BaseHeader if left out, `default_class` is UnstructuredHeader if left out. If `use_default_map` is true or left out, `registry` is updated by `_default_header_map`. -/
def RegistryInitIs (a : O × Option O × Option O × Option O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  after d := W.call "{}" []; put "registry" a.1 d; put "base_class" a.1 (a.2.1.getD (W.glob "BaseHeader")); put "default_class" a.1 (a.2.2.1.getD (W.glob "UnstructuredHeader")); after b := W.truth (a.2.2.2.getD (W.bool true)); if b = true then after r := W.attr "registry" a.1; then! W.call "_.update(_)" [r, W.glob "_default_header_map"]; gives () else gives ()
theorem registryInit_only : Only (fun a s R => RegistryInitIs W a s (Ret R) (Err R)) (registryInit W) := by same_e registryInit RegistryInitIs []
/-- The class is stored in `registry` under the name in lower case. -/
def MapToTypeIs (a : O × O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  after r := W.attr "registry" a.1; after l := W.call "_.lower()" [a.2.1]; then! W.call "_[_] = _" [r, l, a.2.2]; gives ()
theorem mapToType_only : Only (fun a s R => MapToTypeIs W a s (Ret R) (Err R)) (mapToType W) := by same_e mapToType MapToTypeIs []
/-- The class in `registry` under the name in lower case, `default_class` if there is none; the result is a new class with `_` and its name as name, it and `base_class` as bases, in this order, and a new empty dict as its attributes. -/
def GetClassIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after r := W.attr "registry" a.1; after l := W.call "_.lower()" [a.2]; after d := W.attr "default_class" a.1; after c := W.call "_.get(_, _)" [r, l, d]; after m := W.attr "__name__" c; after m := W.call "_ + _" [W.s "_", m]; after b := W.attr "base_class" a.1; after d := W.call "{}" []; Go h (W.call "type(_, _, _)" [m, W.tup [c, b], d]) s k
theorem getClass_only : Only (fun a s R => GetClassIs W a s (Ret R) (Err R)) (getClass W) := by same_e getClass GetClassIs []
/-- `self[name]` is called with the name, as it is given, and the value. -/
def MakeHeaderObjIs (a : O × O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after c := W.call "_[_]" [a.1, a.2.1]; Go h (W.call "_(_, _)" [c, a.2.1, a.2.2]) s k
theorem makeHeaderObj_only : Only (fun a s R => MakeHeaderObjIs W a s (Ret R) (Err R)) (makeHeaderObj W) := by same_e makeHeaderObj MakeHeaderObjIs []
end
end PyLean.CoreLibs.EmailRest
