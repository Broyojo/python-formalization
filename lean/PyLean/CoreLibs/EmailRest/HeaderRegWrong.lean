import PyLean.TextLibs.Sh.Mutant
import PyLean.CoreLibs.EmailRest.RTape
import PyLean.CoreLibs.EmailRest.HeaderRegWrongDefs
import PyLean.CoreLibs.EmailRest.HeaderRegSpec

/-! Wrong functions: none of them fulfils the statement of the function that it is named after. -/

namespace PyLean.CoreLibs.EmailRest
open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.EmailMod
open PyLean.TextLibs.Op (none_)

/-- A `Address.__init__` that takes `addr_spec` also where a username is given, and forgets that one -/
theorem Address___init___wrong1 : Refuted (addressInit_only rW) (aiSpec rW) :=
  bad (addressInit_only rW), (ob 0, some (tx ""), some (tx "\r"), some (tx ""), some (ob 2)), { tape := [] }
/-- A `Address.__init__` that stores the display name before the arguments are tested -/
theorem Address___init___wrong2 : Refuted (addressInit_only rW) (aiLate rW) :=
  bad (addressInit_only rW), (ob 3, some (ob 1), some (none_), some (tx "\r"), some (none_)), { tape := [] }
/-- A `Address.__init__` that does not look at what is left of `addr_spec` after the address -/
theorem Address___init___wrong3 : Refuted (addressInit_only rW) (aiRest rW) :=
  bad (addressInit_only rW), (ob 1, none, none, some (tx ""), some (ob 5)), { tape := [ok (ob 1), ok (ob 2), no, no, ok (ob 5), ok (tupV [ob 3, ob 5])] }
/-- A `Address.__init__` that does not have the step `filter(_, _)`, as if it gave None, no or 0 -/
theorem Address___init___wrong4 : Refuted (addressInit_only rW) (addressInit (skip "filter(_, _)" rW)) :=
  bad (addressInit_only rW), (ob 3, some (ob 1), some (none_), some (tx "\r"), some (none_)), { tape := [] }
/-- A `Address.display_name` that gives the attribute `_username` -/
theorem Address_display_name_wrong1 : Refuted (getDisplay_only rW) (wrongDisplay rW) :=
  bad (getDisplay_only rW), (ob 2), { tape := [] }
/-- A `Address.username` that gives the attribute `_display_name` -/
theorem Address_username_wrong1 : Refuted (getUsername_only rW) (wrongUsername rW) :=
  bad (getUsername_only rW), (ob 4), { tape := [] }
/-- A `Address.domain` that gives the attribute `_username` -/
theorem Address_domain_wrong1 : Refuted (getDomain_only rW) (wrongDomain rW) :=
  bad (getDomain_only rW), (ob 4), { tape := [] }
/-- A `Address.addr_spec` that does not put a username in quotes -/
theorem Address_addr_spec_wrong1 : Refuted (addrSpec_only rW) (asNoQuote rW) :=
  bad (addrSpec_only rW), (ob 5), { tape := [] }
/-- A `Address.addr_spec` that gives an empty text for an empty address -/
theorem Address_addr_spec_wrong2 : Refuted (addrSpec_only rW) (asAt rW) :=
  bad (addrSpec_only rW), (ob 5), { tape := [] }
/-- A `Address.addr_spec` that does not have the step `_ + _`, as if it gave None, no or 0 -/
theorem Address_addr_spec_wrong3 : Refuted (addrSpec_only rW) (addrSpec (skip "_ + _" rW)) :=
  bad (addrSpec_only rW), (ob 5), { tape := [ok (ob 4), ok (ob 1), yes, ok (ob 2), yes] }
/-- A `Address.__repr__` that shows `addr_spec` in place of username and domain -/
theorem Address___repr___wrong1 : Refuted (addressRepr_only rW) (arSpec rW) :=
  bad (addressRepr_only rW), (ob 3), { tape := [ok (ob 0)] }
/-- A `Address.__repr__` that shows the fields without quotes -/
theorem Address___repr___wrong2 : Refuted (addressRepr_only rW) (arPlain rW) :=
  bad (addressRepr_only rW), (ob 3), { tape := [ok (ob 0)] }
/-- A `Address.__repr__` that does not have the step `_.format(_, _, _, _)`, as if it gave None, no or 0 -/
theorem Address___repr___wrong3 : Refuted (addressRepr_only rW) (addressRepr (skip "_.format(_, _, _, _)" rW)) :=
  bad (addressRepr_only rW), (ob 3), { tape := [ok (ob 0)] }
/-- A `Address.__str__` that writes `<<>>` for a name with an empty address -/
theorem Address___str___wrong1 : Refuted (addressStr_only rW) (asEmpty rW) :=
  bad (addressStr_only rW), (ob 1), { tape := [ok (ob 0), ok (ob 1), yes, yes] }
/-- A `Address.__str__` that puts an address without a name in `<` and `>` too -/
theorem Address___str___wrong2 : Refuted (addressStr_only rW) (asBare rW) :=
  bad (addressStr_only rW), (ob 5), { tape := [] }
/-- A `Address.__str__` that takes the opposite of `_ == _` -/
theorem Address___str___wrong3 : Refuted (addressStr_only rW) (addressStr (deny "_ == _" rW)) :=
  bad (addressStr_only rW), (ob 1), { tape := [ok (ob 0), ok (ob 1), yes, yes] }
/-- A `Address.__eq__` that gives False for an object of another class, so that the other is not asked -/
theorem Address___eq___wrong1 : Refuted (addressEq_only rW) (aeFalse rW) :=
  bad (addressEq_only rW), (ob 2, ob 2), { tape := [] }
/-- A `Address.__eq__` that does not compare the display names -/
theorem Address___eq___wrong2 : Refuted (addressEq_only rW) (aeNoName rW) :=
  bad (addressEq_only rW), (ob 2, ob 2), { tape := [yes] }
/-- A `Address.__eq__` that does not have the step `isinstance(_, Address)`, as if it gave None, no or 0 -/
theorem Address___eq___wrong3 : Refuted (addressEq_only rW) (addressEq (skip "isinstance(_, Address)" rW)) :=
  bad (addressEq_only rW), (ob 2, ob 2), { tape := [] }
/-- A `Group.__init__` that keeps the list that is given, which can change later -/
theorem Group___init___wrong1 : Refuted (groupInit_only rW) (giList rW) :=
  bad (groupInit_only rW), (ob 5, none, some (none_)), { tape := [] }
/-- A `Group.__init__` that takes an empty text for a name that is left out -/
theorem Group___init___wrong2 : Refuted (groupInit_only rW) (giEmpty rW) :=
  bad (groupInit_only rW), (ob 5, none, some (none_)), { tape := [] }
/-- A `Group.__init__` that does not have the step `_addresses`, as if it gave None, no or 0 -/
theorem Group___init___wrong3 : Refuted (groupInit_only rW) (groupInit (skip "_addresses" rW)) :=
  bad (groupInit_only rW), (ob 5, none, some (none_)), { tape := [] }
/-- A `Group.display_name` that gives the attribute `_username` -/
theorem Group_display_name_wrong1 : Refuted (getDisplay_only rW) (wrongDisplay rW) :=
  bad (getDisplay_only rW), (ob 1), { tape := [] }
/-- A `Group.addresses` that gives the attribute `_display_name` -/
theorem Group_addresses_wrong1 : Refuted (groupAddresses_only rW) (wrongAddresses rW) :=
  bad (groupAddresses_only rW), (ob 5), { tape := [] }
/-- A `Group.__repr__` that closes the parenthesis, as the source does not -/
theorem Group___repr___wrong1 : Refuted (groupRepr_only rW) (grClosed rW) :=
  bad (groupRepr_only rW), (ob 4), { tape := [ok (ob 4)] }
/-- A `Group.__repr__` that gives the text of the group -/
theorem Group___repr___wrong2 : Refuted (groupRepr_only rW) (grStr rW) :=
  bad (groupRepr_only rW), (ob 4), { tape := [] }
/-- A `Group.__repr__` that takes the object itself for its `__name__` -/
theorem Group___repr___wrong3 : Refuted (groupRepr_only rW) (groupRepr (skip1 "__name__" rW)) :=
  bad (groupRepr_only rW), (ob 4), { tape := [] }
/-- A `Group.__str__` that writes the form of a group for one address without a name too -/
theorem Group___str___wrong1 : Refuted (groupStr_only rW EmailMod.fuel) (gsAlways rW EmailMod.fuel) :=
  bad (groupStr_only rW EmailMod.fuel), (ob 4), { tape := [] }
/-- A `Group.__str__` that has no blank after the colon -/
theorem Group___str___wrong2 : Refuted (groupStr_only rW EmailMod.fuel) (gsNoBlank rW EmailMod.fuel) :=
  bad (groupStr_only rW EmailMod.fuel), (ob 4), { tape := [] }
/-- A `Group.__str__` that does not have the step `len(_)`, as if it gave None, no or 0 -/
theorem Group___str___wrong3 : Refuted (groupStr_only rW EmailMod.fuel) (groupStr (skip "len(_)" rW) EmailMod.fuel) :=
  bad (groupStr_only rW EmailMod.fuel), (ob 4), { tape := [] }
/-- A `Group.__eq__` that gives False for an object of another class -/
theorem Group___eq___wrong1 : Refuted (groupEq_only rW) (geFalse rW) :=
  bad (groupEq_only rW), (ob 2, ob 4), { tape := [] }
/-- A `Group.__eq__` that compares only the names -/
theorem Group___eq___wrong2 : Refuted (groupEq_only rW) (geName rW) :=
  bad (groupEq_only rW), (ob 2, ob 0), { tape := [yes, ok (ob 1), ok (ob 0), ok (.at 1 [1])] }
/-- A `Group.__eq__` that takes the opposite of `isinstance(_, Group)` -/
theorem Group___eq___wrong3 : Refuted (groupEq_only rW) (groupEq (deny "isinstance(_, Group)" rW)) :=
  bad (groupEq_only rW), (ob 2, ob 4), { tape := [] }
/-- A `BaseHeader.__new__` that leaves `decoded` among the keywords of `init` -/
theorem BaseHeader___new___wrong1 : Refuted (headerNew_only rW) (hnKeeps rW) :=
  bad (headerNew_only rW), (ob 2, ob 3, ob 2), { tape := [] }
/-- A `BaseHeader.__new__` that keeps surrogates in the text -/
theorem BaseHeader___new___wrong2 : Refuted (headerNew_only rW) (hnRaw rW) :=
  bad (headerNew_only rW), (ob 2, ob 3, ob 2), { tape := [] }
/-- A `BaseHeader.__new__` that takes the opposite of each truth of an object -/
theorem BaseHeader___new___wrong3 : Refuted (headerNew_only rW) (headerNew (denyAll rW)) :=
  bad (headerNew_only rW), (ob 2, ob 3, ob 2), { tape := [] }
/-- A `BaseHeader.init` that stores a tuple of the defects -/
theorem BaseHeader_init_wrong1 : Refuted (baseInit_only' rW) (biTuple rW) :=
  bad (baseInit_only' rW), (ob 4, ob 0, ob 1, ob 3), { tape := [] }
/-- A `BaseHeader.init` that stores the defects as the tree and the tree as the defects -/
theorem BaseHeader_init_wrong2 : Refuted (baseInit_only' rW) (biTurned rW) :=
  bad (baseInit_only' rW), (ob 4, ob 0, ob 1, ob 3), { tape := [] }
/-- A `BaseHeader.init` that does not have the step `_name`, as if it gave None, no or 0 -/
theorem BaseHeader_init_wrong3 : Refuted (baseInit_only' rW) (baseInit' (skip "_name" rW)) :=
  bad (baseInit_only' rW), (ob 4, ob 0, ob 1, ob 3), { tape := [] }
/-- A `BaseHeader.name` that gives the attribute `_defects` -/
theorem BaseHeader_name_wrong1 : Refuted (getName_only rW) (wrongName rW) :=
  bad (getName_only rW), (ob 1), { tape := [] }
/-- A `BaseHeader.defects` that gives the list itself, which the caller can change -/
theorem BaseHeader_defects_wrong1 : Refuted (getDefects_only rW) (gdList rW) :=
  bad (getDefects_only rW), (ob 3), { tape := [] }
/-- A `BaseHeader.defects` that gives the defects of the tree -/
theorem BaseHeader_defects_wrong2 : Refuted (getDefects_only rW) (gdTree rW) :=
  bad (getDefects_only rW), (ob 3), { tape := [] }
/-- A `BaseHeader.defects` that does not have the step `tuple(_)`, as if it gave None, no or 0 -/
theorem BaseHeader_defects_wrong3 : Refuted (getDefects_only rW) (getDefects (skip "tuple(_)" rW)) :=
  bad (getDefects_only rW), (ob 3), { tape := [] }
/-- A `BaseHeader.__reduce__` that leaves the state out, so that the copy has no name -/
theorem BaseHeader___reduce___wrong1 : Refuted (reduce_only rW) (rdNoState rW) :=
  bad (reduce_only rW), (ob 1), { tape := [ok (ob 4), ok (ob 0), ok (ob 1)] }
/-- A `BaseHeader.__reduce__` that gives the bases before the name -/
theorem BaseHeader___reduce___wrong2 : Refuted (reduce_only rW) (rdSwap rW) :=
  bad (reduce_only rW), (ob 1), { tape := [ok (ob 4), ok (ob 0), ok (ob 1)] }
/-- A `BaseHeader.__reduce__` that takes the object itself for its `__bases__` -/
theorem BaseHeader___reduce___wrong3 : Refuted (reduce_only rW) (reduce (skip1 "__bases__" rW)) :=
  bad (reduce_only rW), (ob 1), { tape := [ok (ob 4)] }
/-- A `BaseHeader._reconstruct` that calls the class, which parses the value again -/
theorem BaseHeader__reconstruct_wrong1 : Refuted (reconstruct_only rW) (rcCall rW) :=
  bad (reconstruct_only rW), (ob 2, ob 5), { tape := [] }
/-- A `BaseHeader._reconstruct` that takes the value for the class -/
theorem BaseHeader__reconstruct_wrong2 : Refuted (reconstruct_only rW) (rcTurned rW) :=
  bad (reconstruct_only rW), (ob 2, ob 5), { tape := [] }
/-- A `BaseHeader._reconstruct` that does not have the step `str.__new__(_, _)`, as if it gave None, no or 0 -/
theorem BaseHeader__reconstruct_wrong3 : Refuted (reconstruct_only rW) (reconstruct (skip "str.__new__(_, _)" rW)) :=
  bad (reconstruct_only rW), (ob 2, ob 5), { tape := [] }
/-- A `BaseHeader.fold` that puts a blank after the colon of an empty header too -/
theorem BaseHeader_fold_wrong1 : Refuted (foldHeader_only rW) (foAlways rW) :=
  bad (foldHeader_only rW), (ob 0, ob 2), { tape := [] }
/-- A `BaseHeader.fold` that does not append a tree that is empty -/
theorem BaseHeader_fold_wrong2 : Refuted (foldHeader_only rW) (foNoTree rW) :=
  bad (foldHeader_only rW), (ob 0, ob 2), { tape := [] }
/-- A `BaseHeader.fold` that takes the object itself for its `name` -/
theorem BaseHeader_fold_wrong3 : Refuted (foldHeader_only rW) (foldHeader (skip1 "name" rW)) :=
  bad (foldHeader_only rW), (ob 0, ob 2), { tape := [] }
/-- A `_reconstruct_header` that calls the new class -/
theorem _reconstruct_header_wrong1 : Refuted (reconstructHeader_only rW) (rhCall rW) :=
  bad (reconstructHeader_only rW), (ob 4, ob 0, ob 2), { tape := [] }
/-- A `_reconstruct_header` that gives the bases as the name -/
theorem _reconstruct_header_wrong2 : Refuted (reconstructHeader_only rW) (rhTurned rW) :=
  bad (reconstructHeader_only rW), (ob 4, ob 0, ob 2), { tape := [] }
/-- A `_reconstruct_header` that does not have the step `_._reconstruct(_)`, as if it gave None, no or 0 -/
theorem _reconstruct_header_wrong3 : Refuted (reconstructHeader_only rW) (reconstructHeader (skip "_._reconstruct(_)" rW)) :=
  bad (reconstructHeader_only rW), (ob 4, ob 0, ob 2), { tape := [] }
/-- A `_reconstruct_header` that has a list where the source has a dict -/
theorem _reconstruct_header_wrong4 : Refuted (reconstructHeader_only rW) (reconstructHeader (listed rW)) :=
  bad (reconstructHeader_only rW), (ob 4, ob 0, ob 2), { tape := [] }
/-- A `UnstructuredHeader.parse` that stores the value as it is given in place of the text of the tree -/
theorem UnstructuredHeader_parse_wrong1 : Refuted (parseUnstructured_only rW) (puValue rW) :=
  bad (parseUnstructured_only rW), (ob 4, ob 0, ob 2), { tape := [] }
/-- A `UnstructuredHeader.parse` that does not store the tree -/
theorem UnstructuredHeader_parse_wrong2 : Refuted (parseUnstructured_only rW) (puOrder rW) :=
  bad (parseUnstructured_only rW), (ob 4, ob 0, ob 2), { tape := [] }
/-- A `UnstructuredHeader.parse` that does not have the step `_[_] = _`, as if it gave None, no or 0 -/
theorem UnstructuredHeader_parse_wrong3 : Refuted (parseUnstructured_only rW) (parseUnstructured (skip "_[_] = _" rW)) :=
  bad (parseUnstructured_only rW), (ob 4, ob 0, ob 2), { tape := [] }
/-- A `DateHeader.parse` that raises the ValueError for a date that cannot be parsed -/
theorem DateHeader_parse_wrong1 : Refuted (parseDate_only rW) (pdRaises rW) :=
  bad (parseDate_only rW), (ob 5, ob 0, ob 4), { tape := [yes, yes, ok (ob 4), err "ValueError" 2] }
/-- A `DateHeader.parse` that keeps the text of the header, where the normal form of the date is documented -/
theorem DateHeader_parse_wrong2 : Refuted (parseDate_only rW) (pdRaw rW) :=
  bad (parseDate_only rW), (ob 2, ob 5, ob 4), { tape := [yes, yes] }
/-- A `DateHeader.parse` that has no defect for an empty value -/
theorem DateHeader_parse_wrong3 : Refuted (parseDate_only rW) (pdNoDefect rW) :=
  bad (parseDate_only rW), (ob 2, ob 5, ob 2), { tape := [] }
/-- A `DateHeader.parse` that does not have the step `errors.InvalidDateDefect(_)`, as if it gave None, no or 0 -/
theorem DateHeader_parse_wrong4 : Refuted (parseDate_only rW) (parseDate (skip "errors.InvalidDateDefect(_)" rW)) :=
  bad (parseDate_only rW), (ob 5, ob 0, ob 4), { tape := [yes, yes, ok (ob 4), err "ValueError" 2] }
/-- A `DateHeader.init` that leaves `datetime` among the keywords -/
theorem DateHeader_init_wrong1 : Refuted (initDate_only rW) (idKeeps rW) :=
  bad (initDate_only rW), (ob 2, tupV [], kwIn (lstV [tupV [tx "datetime", ob 0]])), { tape := [] }
/-- A `DateHeader.init` that takes None where `datetime` is missing -/
theorem DateHeader_init_wrong2 : Refuted (initDate_only rW) (idNone rW) :=
  bad (initDate_only rW), (ob 2, tupV [], kwIn (lstV [])), { tape := [] }
/-- A `DateHeader.init` that does not have the step `_datetime`, as if it gave None, no or 0 -/
theorem DateHeader_init_wrong3 : Refuted (initDate_only rW) (initDate (skip "_datetime" rW)) :=
  bad (initDate_only rW), (ob 2, tupV [], kwIn (lstV [tupV [tx "datetime", ob 0]])), { tape := [] }
/-- A `DateHeader.datetime` that gives the attribute `_parse_tree` -/
theorem DateHeader_datetime_wrong1 : Refuted (getDatetime_only rW) (wrongDatetime rW) :=
  bad (getDatetime_only rW), (ob 4), { tape := [] }
/-- A `AddressHeader.value_parser` that does not look at the rest -/
theorem AddressHeader_value_parser_wrong1 : Refuted (addressParser_only rW) (apSilent rW) :=
  bad (addressParser_only rW), (ob 1), { tape := [ok (ob 1), ok (tupV [ob 1, ob 5])] }
/-- A `AddressHeader.value_parser` that gives the pair of list and rest -/
theorem AddressHeader_value_parser_wrong2 : Refuted (addressParser_only rW) (apPair rW) :=
  bad (addressParser_only rW), (ob 1), { tape := [] }
/-- A `AddressHeader.value_parser` that does not have the step `parser.get_address_list(_)`, as if it gave None, no or 0 -/
theorem AddressHeader_value_parser_wrong3 : Refuted (addressParser_only rW) (addressParser (skip "parser.get_address_list(_)" rW)) :=
  bad (addressParser_only rW), (ob 1), { tape := [] }
/-- A `AddressHeader.parse` that leaves an Address as it is and does not make a Group of it -/
theorem AddressHeader_parse_wrong1 : Refuted (parseAddress_only rW EmailMod.fuel) (paNoWrap rW EmailMod.fuel) :=
  bad (parseAddress_only rW EmailMod.fuel), (ob 1, ob 5, ob 1), { tape := [] }
/-- A `AddressHeader.parse` that parses the normal form again, so that the tree is not that of the source -/
theorem AddressHeader_parse_wrong2 : Refuted (parseAddress_only rW EmailMod.fuel) (paTwice rW EmailMod.fuel) :=
  bad (parseAddress_only rW EmailMod.fuel), (ob 1, ob 5, ob 1), { tape := [no, yes, ok (ob 3), no, ok (ob 4), ok (ob 4), ok (ob 5), ok (ob 4), yes] }
/-- A `AddressHeader.parse` that forgets the defects of the tree -/
theorem AddressHeader_parse_wrong3 : Refuted (parseAddress_only rW EmailMod.fuel) (paNoDefects rW EmailMod.fuel) :=
  bad (parseAddress_only rW EmailMod.fuel), (ob 1, ob 1, ob 1), { tape := [yes, ok (ob 3)] }
/-- A `AddressHeader.parse` that does not have the step `_.join(_)`, as if it gave None, no or 0 -/
theorem AddressHeader_parse_wrong4 : Refuted (parseAddress_only rW EmailMod.fuel) (parseAddress (skip "_.join(_)" rW) EmailMod.fuel) :=
  bad (parseAddress_only rW EmailMod.fuel), (ob 1, ob 5, ob 1), { tape := [] }
/-- A `AddressHeader.init` that stores the list that is given -/
theorem AddressHeader_init_wrong1 : Refuted (initAddress_only rW) (iaList rW) :=
  bad (initAddress_only rW), (ob 4, tupV [], kwIn (lstV [tupV [tx "groups", ob 0]])), { tape := [] }
/-- A `AddressHeader.init` that does not set `_addresses`, which the property reads -/
theorem AddressHeader_init_wrong2 : Refuted (initAddress_only rW) (iaNoCache rW) :=
  bad (initAddress_only rW), (ob 4, tupV [], kwIn (lstV [tupV [tx "groups", ob 0]])), { tape := [] }
/-- A `AddressHeader.init` that does not have the step `tuple(_)`, as if it gave None, no or 0 -/
theorem AddressHeader_init_wrong3 : Refuted (initAddress_only rW) (initAddress (skip "tuple(_)" rW)) :=
  bad (initAddress_only rW), (ob 4, tupV [], kwIn (lstV [tupV [tx "groups", ob 0]])), { tape := [] }
/-- A `AddressHeader.groups` that gives the attribute `_addresses` -/
theorem AddressHeader_groups_wrong1 : Refuted (getGroups_only rW) (wrongGroups rW) :=
  bad (getGroups_only rW), (ob 1), { tape := [] }
/-- A `AddressHeader.addresses` that does not store the tuple -/
theorem AddressHeader_addresses_wrong1 : Refuted (getAddresses_only rW EmailMod.fuel) (gaNoCache rW EmailMod.fuel) :=
  bad (getAddresses_only rW EmailMod.fuel), (ob 0), { tape := [] }
/-- A `AddressHeader.addresses` that gives a tuple of tuples, one for each group -/
theorem AddressHeader_addresses_wrong2 : Refuted (getAddresses_only rW EmailMod.fuel) (gaGroups rW EmailMod.fuel) :=
  bad (getAddresses_only rW EmailMod.fuel), (ob 4), { tape := [ok (none_), ok (ob 1), ok (ob 0), item (ob 5)] }
/-- A `AddressHeader.addresses` that takes the object itself for its `addresses` -/
theorem AddressHeader_addresses_wrong3 : Refuted (getAddresses_only rW EmailMod.fuel) (getAddresses (skip1 "addresses" rW) EmailMod.fuel) :=
  bad (getAddresses_only rW EmailMod.fuel), (ob 4), { tape := [ok (none_), ok (ob 1), ok (ob 0), item (ob 5)] }
/-- A `SingleAddressHeader.address` that gives the first of several addresses -/
theorem SingleAddressHeader_address_wrong1 : Refuted (getAddress_only rW) (adFirst rW) :=
  bad (getAddress_only rW), (ob 4), { tape := [] }
/-- A `SingleAddressHeader.address` that gives None if there is not just one -/
theorem SingleAddressHeader_address_wrong2 : Refuted (getAddress_only rW) (adNone rW) :=
  bad (getAddress_only rW), (ob 4), { tape := [] }
/-- A `SingleAddressHeader.address` that does not have the step `len(_)`, as if it gave None, no or 0 -/
theorem SingleAddressHeader_address_wrong3 : Refuted (getAddress_only rW) (getAddress (skip "len(_)" rW)) :=
  bad (getAddress_only rW), (ob 4), { tape := [] }
/-- A `MIMEVersionHeader.parse` that keeps a main version without a minor one -/
theorem MIMEVersionHeader_parse_wrong1 : Refuted (parseVersion_only rW) (pvMajor rW) :=
  bad (parseVersion_only rW), (ob 4, ob 2, ob 4), { tape := [ok (ob 4)] }
/-- A `MIMEVersionHeader.parse` that takes the text of the header as the version -/
theorem MIMEVersionHeader_parse_wrong2 : Refuted (parseVersion_only rW) (pvText rW) :=
  bad (parseVersion_only rW), (ob 4, ob 2, ob 4), { tape := [ok (ob 4)] }
/-- A `MIMEVersionHeader.parse` that does not have the step `_.value_parser(_)`, as if it gave None, no or 0 -/
theorem MIMEVersionHeader_parse_wrong3 : Refuted (parseVersion_only rW) (parseVersion (skip "_.value_parser(_)" rW)) :=
  bad (parseVersion_only rW), (ob 4, ob 2, ob 4), { tape := [] }
/-- A `MIMEVersionHeader.init` that takes `major` before `version`, so that another one is named if both are missing -/
theorem MIMEVersionHeader_init_wrong1 : Refuted (initVersion_only rW) (ivOrder rW) :=
  bad (initVersion_only rW), (ob 5, tupV [], kwIn (lstV [tupV [tx "major", ob 1]])), { tape := [] }
/-- A `MIMEVersionHeader.init` that leaves the three among the keywords -/
theorem MIMEVersionHeader_init_wrong2 : Refuted (initVersion_only rW) (ivKeeps rW) :=
  bad (initVersion_only rW), (ob 0, tupV [], kwIn (lstV [tupV [tx "version", ob 1], tupV [tx "major", ob 0], tupV [tx "minor", ob 5]])), { tape := [] }
/-- A `MIMEVersionHeader.init` that does not have the step `_major`, as if it gave None, no or 0 -/
theorem MIMEVersionHeader_init_wrong3 : Refuted (initVersion_only rW) (initVersion (skip "_major" rW)) :=
  bad (initVersion_only rW), (ob 4, tupV [], kwIn (lstV [tupV [tx "version", ob 1], tupV [tx "major", ob 0]])), { tape := [] }
/-- A `MIMEVersionHeader.major` that gives the attribute `_minor` -/
theorem MIMEVersionHeader_major_wrong1 : Refuted (getMajor_only rW) (wrongMajor rW) :=
  bad (getMajor_only rW), (ob 4), { tape := [] }
/-- A `MIMEVersionHeader.minor` that gives the attribute `_major` -/
theorem MIMEVersionHeader_minor_wrong1 : Refuted (getMinor_only rW) (wrongMinor rW) :=
  bad (getMinor_only rW), (ob 2), { tape := [] }
/-- A `MIMEVersionHeader.version` that gives the attribute `_major` -/
theorem MIMEVersionHeader_version_wrong1 : Refuted (getVersion_only rW) (wrongVersion rW) :=
  bad (getVersion_only rW), (ob 3), { tape := [] }
/-- A `ParameterizedMIMEHeader.parse` that keeps the case of the names -/
theorem ParameterizedMIMEHeader_parse_wrong1 : Refuted (parseParams_only rW EmailMod.fuel) (ppCase rW EmailMod.fuel) :=
  bad (parseParams_only rW EmailMod.fuel), (ob 2, ob 2, ob 2), { tape := [ok (ob 5), ok (ob 0), txt "", ok (ob 2), ok (ob 5), ok (ob 4), ok (ob 2), ok (ob 4), ok (ob 1), ok (ob 0), item (ob 1), ok (tupV [ob 4, ob 0])] }
/-- A `ParameterizedMIMEHeader.parse` that writes the values in lower case too -/
theorem ParameterizedMIMEHeader_parse_wrong2 : Refuted (parseParams_only rW EmailMod.fuel) (ppLowerValue rW EmailMod.fuel) :=
  bad (parseParams_only rW EmailMod.fuel), (ob 2, ob 2, ob 2), { tape := [ok (ob 5), ok (ob 0), txt "", ok (ob 2), ok (ob 5), ok (ob 4), ok (ob 2), ok (ob 4), ok (ob 1), ok (ob 0), item (ob 1), ok (tupV [ob 4, ob 0])] }
/-- A `ParameterizedMIMEHeader.parse` that does not have the step `_[_] = _`, as if it gave None, no or 0 -/
theorem ParameterizedMIMEHeader_parse_wrong3 : Refuted (parseParams_only rW EmailMod.fuel) (parseParams (skip "_[_] = _" rW) EmailMod.fuel) :=
  bad (parseParams_only rW EmailMod.fuel), (ob 2, ob 3, ob 4), { tape := [] }
/-- A `ParameterizedMIMEHeader.parse` that has a list where the source has a dict -/
theorem ParameterizedMIMEHeader_parse_wrong4 : Refuted (parseParams_only rW EmailMod.fuel) (parseParams (listed rW) EmailMod.fuel) :=
  bad (parseParams_only rW EmailMod.fuel), (ob 2, ob 3, ob 4), { tape := [ok (ob 1)] }
/-- A `ParameterizedMIMEHeader.init` that leaves `params` among the keywords -/
theorem ParameterizedMIMEHeader_init_wrong1 : Refuted (initParams_only rW) (ipKeeps rW) :=
  bad (initParams_only rW), (ob 0, tupV [], kwIn (lstV [tupV [tx "params", ob 4]])), { tape := [] }
/-- A `ParameterizedMIMEHeader.init` that calls `init` of the next class first -/
theorem ParameterizedMIMEHeader_init_wrong2 : Refuted (initParams_only rW) (ipLate rW) :=
  bad (initParams_only rW), (ob 0, tupV [], kwIn (lstV [tupV [tx "params", ob 4]])), { tape := [] }
/-- A `ParameterizedMIMEHeader.init` that does not have the step `_params`, as if it gave None, no or 0 -/
theorem ParameterizedMIMEHeader_init_wrong3 : Refuted (initParams_only rW) (initParams (skip "_params" rW)) :=
  bad (initParams_only rW), (ob 0, tupV [], kwIn (lstV [tupV [tx "params", ob 4]])), { tape := [] }
/-- A `ParameterizedMIMEHeader.params` that gives the dict itself, which the caller can change -/
theorem ParameterizedMIMEHeader_params_wrong1 : Refuted (getParams_only rW) (gpRaw rW) :=
  bad (getParams_only rW), (ob 1), { tape := [] }
/-- A `ParameterizedMIMEHeader.params` that gives a view of the dict, as before 3.15 -/
theorem ParameterizedMIMEHeader_params_wrong2 : Refuted (getParams_only rW) (gpDict rW) :=
  bad (getParams_only rW), (ob 1), { tape := [] }
/-- A `ParameterizedMIMEHeader.params` that does not have the step `frozendict(_)`, as if it gave None, no or 0 -/
theorem ParameterizedMIMEHeader_params_wrong3 : Refuted (getParams_only rW) (getParams (skip "frozendict(_)" rW)) :=
  bad (getParams_only rW), (ob 1), { tape := [] }
/-- A `ContentTypeHeader.init` that reads the tree before `init` of the next class has set it -/
theorem ContentTypeHeader_init_wrong1 : Refuted (initType_only rW) (itEarly rW) :=
  bad (initType_only rW), (ob 0, tupV [], lstV []), { tape := [] }
/-- A `ContentTypeHeader.init` that takes the subtype for the main type -/
theorem ContentTypeHeader_init_wrong2 : Refuted (initType_only rW) (itSwap rW) :=
  bad (initType_only rW), (ob 0, tupV [], lstV []), { tape := [] }
/-- A `ContentTypeHeader.init` that takes the object itself for its `subtype` -/
theorem ContentTypeHeader_init_wrong3 : Refuted (initType_only rW) (initType (skip1 "subtype" rW)) :=
  bad (initType_only rW), (ob 0, tupV [], lstV []), { tape := [ok (ob 3), ok (ob 4)] }
/-- A `ContentTypeHeader.maintype` that gives the attribute `_subtype` -/
theorem ContentTypeHeader_maintype_wrong1 : Refuted (getMaintype_only rW) (wrongMaintype rW) :=
  bad (getMaintype_only rW), (ob 2), { tape := [] }
/-- A `ContentTypeHeader.subtype` that gives the attribute `_maintype` -/
theorem ContentTypeHeader_subtype_wrong1 : Refuted (getSubtype_only rW) (wrongSubtype rW) :=
  bad (getSubtype_only rW), (ob 4), { tape := [] }
/-- A `ContentTypeHeader.content_type` that has no slash -/
theorem ContentTypeHeader_content_type_wrong1 : Refuted (contentType_only rW) (ctNoSlash rW) :=
  bad (contentType_only rW), (ob 3), { tape := [] }
/-- A `ContentTypeHeader.content_type` that has the subtype first -/
theorem ContentTypeHeader_content_type_wrong2 : Refuted (contentType_only rW) (ctTurned rW) :=
  bad (contentType_only rW), (ob 3), { tape := [] }
/-- A `ContentTypeHeader.content_type` that does not have the step `_ + _`, as if it gave None, no or 0 -/
theorem ContentTypeHeader_content_type_wrong3 : Refuted (contentType_only rW) (contentType (skip "_ + _" rW)) :=
  bad (contentType_only rW), (ob 3), { tape := [] }
/-- A `ContentDispositionHeader.init` that gives None to `_sanitize` too -/
theorem ContentDispositionHeader_init_wrong1 : Refuted (initDisposition_only rW) (inAlways rW) :=
  bad (initDisposition_only rW), (ob 0, tupV [], lstV []), { tape := [ok (ob 4), ok (ob 1)] }
/-- A `ContentDispositionHeader.init` that keeps surrogates -/
theorem ContentDispositionHeader_init_wrong2 : Refuted (initDisposition_only rW) (inRaw rW) :=
  bad (initDisposition_only rW), (ob 0, tupV [ob 0, ob 4], lstV []), { tape := [ok (ob 1), ok (ob 3), ok (ob 4)] }
/-- A `ContentDispositionHeader.init` that does not have the step `_content_disposition`, as if it gave None, no or 0 -/
theorem ContentDispositionHeader_init_wrong3 : Refuted (initDisposition_only rW) (initDisposition (skip "_content_disposition" rW)) :=
  bad (initDisposition_only rW), (ob 0, tupV [], lstV []), { tape := [ok (ob 4), ok (ob 1)] }
/-- A `ContentDispositionHeader.content_disposition` that gives the attribute `_params` -/
theorem ContentDispositionHeader_content_disposition_wrong1 : Refuted (getDisposition_only rW) (wrongDisposition rW) :=
  bad (getDisposition_only rW), (ob 5), { tape := [] }
/-- A `ContentTransferEncodingHeader.parse` that stores the value as it is given in place of the text of the tree -/
theorem ContentTransferEncodingHeader_parse_wrong1 : Refuted (parseCte_only rW) (ptValue rW) :=
  bad (parseCte_only rW), (ob 1, ob 3, ob 4), { tape := [] }
/-- A `ContentTransferEncodingHeader.parse` that forgets the defects of the tree -/
theorem ContentTransferEncodingHeader_parse_wrong2 : Refuted (parseCte_only rW) (ptNoDefects rW) :=
  bad (parseCte_only rW), (ob 1, ob 3, ob 4), { tape := [] }
/-- A `ContentTransferEncodingHeader.parse` that does not have the step `_[_] = _`, as if it gave None, no or 0 -/
theorem ContentTransferEncodingHeader_parse_wrong3 : Refuted (parseCte_only rW) (parseCte (skip "_[_] = _" rW)) :=
  bad (parseCte_only rW), (ob 1, ob 3, ob 4), { tape := [] }
/-- A `ContentTransferEncodingHeader.init` that keeps surrogates -/
theorem ContentTransferEncodingHeader_init_wrong1 : Refuted (initCte_only rW) (icRaw rW) :=
  bad (initCte_only rW), (ob 1, tupV [], lstV []), { tape := [ok (ob 5), ok (ob 1)] }
/-- A `ContentTransferEncodingHeader.init` that reads the tree before `init` of the next class has set it -/
theorem ContentTransferEncodingHeader_init_wrong2 : Refuted (initCte_only rW) (icEarly rW) :=
  bad (initCte_only rW), (ob 1, tupV [], lstV []), { tape := [] }
/-- A `ContentTransferEncodingHeader.init` that takes the object itself for its `cte` -/
theorem ContentTransferEncodingHeader_init_wrong3 : Refuted (initCte_only rW) (initCte (skip1 "cte" rW)) :=
  bad (initCte_only rW), (ob 1, tupV [], lstV []), { tape := [] }
/-- A `ContentTransferEncodingHeader.cte` that gives the attribute `_parse_tree` -/
theorem ContentTransferEncodingHeader_cte_wrong1 : Refuted (getCte_only rW) (wrongCte rW) :=
  bad (getCte_only rW), (ob 2), { tape := [] }
/-- A `MessageIDHeader.parse` that stores the value as it is given in place of the text of the tree -/
theorem MessageIDHeader_parse_wrong1 : Refuted (parseMessageId_only rW) (ptValue rW) :=
  bad (parseMessageId_only rW), (ob 3, ob 0, ob 1), { tape := [] }
/-- A `MessageIDHeader.parse` that forgets the defects of the tree -/
theorem MessageIDHeader_parse_wrong2 : Refuted (parseMessageId_only rW) (ptNoDefects rW) :=
  bad (parseMessageId_only rW), (ob 3, ob 0, ob 1), { tape := [] }
/-- A `MessageIDHeader.parse` that does not have the step `_.extend(_)`, as if it gave None, no or 0 -/
theorem MessageIDHeader_parse_wrong3 : Refuted (parseMessageId_only rW) (parseMessageId (skip "_.extend(_)" rW)) :=
  bad (parseMessageId_only rW), (ob 0, ob 3, ob 3), { tape := [ok (ob 1)] }
/-- A `ReferencesHeader.parse` that stores the value as it is given in place of the text of the tree -/
theorem ReferencesHeader_parse_wrong1 : Refuted (parseReferences_only rW) (ptValue rW) :=
  bad (parseReferences_only rW), (ob 3, ob 3, ob 0), { tape := [] }
/-- A `ReferencesHeader.parse` that forgets the defects of the tree -/
theorem ReferencesHeader_parse_wrong2 : Refuted (parseReferences_only rW) (ptNoDefects rW) :=
  bad (parseReferences_only rW), (ob 3, ob 3, ob 0), { tape := [] }
/-- A `ReferencesHeader.parse` that does not have the step `_.value_parser(_)`, as if it gave None, no or 0 -/
theorem ReferencesHeader_parse_wrong3 : Refuted (parseReferences_only rW) (parseReferences (skip "_.value_parser(_)" rW)) :=
  bad (parseReferences_only rW), (ob 3, ob 3, ob 0), { tape := [] }
/-- A `HeaderRegistry.__init__` that begins empty whatever is asked for -/
theorem HeaderRegistry___init___wrong1 : Refuted (registryInit_only rW) (riNever rW) :=
  bad (registryInit_only rW), (ob 4, some (ob 2), none, some (.at 1 [1])), { tape := [] }
/-- A `HeaderRegistry.__init__` that takes the default map itself, so that `map_to_type` changes it for all -/
theorem HeaderRegistry___init___wrong2 : Refuted (registryInit_only rW) (riShared rW) :=
  bad (registryInit_only rW), (ob 4, some (ob 2), none, some (.at 1 [1])), { tape := [] }
/-- A `HeaderRegistry.__init__` that takes the object itself for its `registry` -/
theorem HeaderRegistry___init___wrong3 : Refuted (registryInit_only rW) (registryInit (skip1 "registry" rW)) :=
  bad (registryInit_only rW), (ob 4, some (ob 2), none, some (.at 1 [1])), { tape := [] }
/-- A `HeaderRegistry.__init__` that has a list where the source has a dict -/
theorem HeaderRegistry___init___wrong4 : Refuted (registryInit_only rW) (registryInit (listed rW)) :=
  bad (registryInit_only rW), (ob 4, some (ob 2), none, some (.at 1 [1])), { tape := [] }
/-- A `HeaderRegistry.map_to_type` that stores the name as it is written -/
theorem HeaderRegistry_map_to_type_wrong1 : Refuted (mapToType_only rW) (mtCase rW) :=
  bad (mapToType_only rW), (ob 3, ob 2, ob 1), { tape := [] }
/-- A `HeaderRegistry.map_to_type` that changes the default class -/
theorem HeaderRegistry_map_to_type_wrong2 : Refuted (mapToType_only rW) (mtClass rW) :=
  bad (mapToType_only rW), (ob 3, ob 2, ob 1), { tape := [] }
/-- A `HeaderRegistry.map_to_type` that does not have the step `_.lower()`, as if it gave None, no or 0 -/
theorem HeaderRegistry_map_to_type_wrong3 : Refuted (mapToType_only rW) (mapToType (skip "_.lower()" rW)) :=
  bad (mapToType_only rW), (ob 3, ob 2, ob 1), { tape := [] }
/-- A `HeaderRegistry.__getitem__` that looks for the name as it is written -/
theorem HeaderRegistry___getitem___wrong1 : Refuted (getClass_only rW) (gcCase rW) :=
  bad (getClass_only rW), (ob 1, ob 3), { tape := [] }
/-- A `HeaderRegistry.__getitem__` that has the base class first, so that its methods win -/
theorem HeaderRegistry___getitem___wrong2 : Refuted (getClass_only rW) (gcOrder rW) :=
  bad (getClass_only rW), (ob 1, ob 3), { tape := [ok (ob 0), ok (ob 2), ok (ob 5), ok (ob 4)] }
/-- A `HeaderRegistry.__getitem__` that does not have the step `_ + _`, as if it gave None, no or 0 -/
theorem HeaderRegistry___getitem___wrong3 : Refuted (getClass_only rW) (getClass (skip "_ + _" rW)) :=
  bad (getClass_only rW), (ob 1, ob 3), { tape := [ok (ob 0), ok (ob 2), ok (ob 5), ok (ob 4)] }
/-- A `HeaderRegistry.__getitem__` that has a list where the source has a dict -/
theorem HeaderRegistry___getitem___wrong4 : Refuted (getClass_only rW) (getClass (listed rW)) :=
  bad (getClass_only rW), (ob 1, ob 3), { tape := [ok (ob 0), ok (ob 2), ok (ob 5), ok (ob 4)] }
/-- A `HeaderRegistry.__call__` that gives the value as the name -/
theorem HeaderRegistry___call___wrong1 : Refuted (makeHeaderObj_only rW) (moSwap rW) :=
  bad (makeHeaderObj_only rW), (ob 5, ob 0, ob 4), { tape := [] }
/-- A `HeaderRegistry.__call__` that does not give the name to the class -/
theorem HeaderRegistry___call___wrong2 : Refuted (makeHeaderObj_only rW) (moNoName rW) :=
  bad (makeHeaderObj_only rW), (ob 2, ob 2, ob 2), { tape := [] }
/-- A `HeaderRegistry.__call__` that does not have the step `_[_]`, as if it gave None, no or 0 -/
theorem HeaderRegistry___call___wrong3 : Refuted (makeHeaderObj_only rW) (makeHeaderObj (skip "_[_]" rW)) :=
  bad (makeHeaderObj_only rW), (ob 2, ob 2, ob 2), { tape := [] }
end PyLean.CoreLibs.EmailRest
