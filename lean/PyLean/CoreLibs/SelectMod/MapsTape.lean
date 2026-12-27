import PyLean.CoreLibs.SelectMod.Tape0
import PyLean.CoreLibs.SelectMod.Maps

/-! The functions of oreLibs.SelectMod.Maps by their names, for the difftest and for telling wrong functions apart -/

namespace PyLean.CoreLibs.SelectMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.EmailMod

def mapsIn (W : World St V) (fn : String) (l : List V) : Option (M St V V) :=
  let x : Args := ⟨l⟩
  match fn with
  | "_fileobj_to_fd" => some (fileobjToFd W (x.v 0))
  | "_SelectorMapping.__init__" => some (unit (mapInit W (x.v 0, x.v 1)))
  | "_SelectorMapping.__len__" => some (mapLen W (x.v 0))
  | "_SelectorMapping.get" => some (mapGet W (x.v 0, x.v 1, x.o 2))
  | "_SelectorMapping.__getitem__" => some (mapItem W (x.v 0, x.v 1))
  | "_SelectorMapping.__iter__" => some (mapIter W (x.v 0))
  | "BaseSelector.register" => some (baseRegister W (x.v 0, x.v 1, x.v 2, x.o 3))
  | "BaseSelector.unregister" => some (baseUnregister W (x.v 0, x.v 1))
  | "BaseSelector.modify" => some (baseModify W (x.v 0, x.v 1, x.v 2, x.o 3))
  | "BaseSelector.select" => some (baseSelect W (x.v 0, x.o 1))
  | "BaseSelector.close" => some (baseClose W (x.v 0))
  | "BaseSelector.get_key" => some (baseGetKey W (x.v 0, x.v 1))
  | "BaseSelector.get_map" => some (baseGetMap W (x.v 0))
  | "BaseSelector.__enter__" => some (baseEnter W (x.v 0))
  | "BaseSelector.__exit__" => some (baseExit W (x.v 0, x.v 1))
  | "_BaseSelectorImpl.__init__" => some (unit (implInit W (x.v 0)))
  | "_BaseSelectorImpl._fileobj_lookup" => some (implLookup W fuel (x.v 0, x.v 1))
  | "_BaseSelectorImpl.register" => some (implRegister W (x.v 0, x.v 1, x.v 2, x.o 3))
  | "_BaseSelectorImpl.unregister" => some (implUnregister W (x.v 0, x.v 1))
  | "_BaseSelectorImpl.modify" => some (implModify W (x.v 0, x.v 1, x.v 2, x.o 3))
  | "_BaseSelectorImpl.close" => some (unit (implClose W (x.v 0)))
  | "_BaseSelectorImpl.get_map" => some (implGetMap W (x.v 0))
  | "SelectSelector.__init__" => some (unit (selInit W (x.v 0)))
  | "SelectSelector.register" => some (selRegister W (x.v 0, x.v 1, x.v 2, x.o 3))
  | "SelectSelector.unregister" => some (selUnregister W (x.v 0, x.v 1))
  | "SelectSelector.select" => some (selSelect W fuel (x.v 0, x.o 1))
  | _ => none
end PyLean.CoreLibs.SelectMod
