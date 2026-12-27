import PyLean.CoreLibs.SelectMod.Tape0
import PyLean.CoreLibs.SelectMod.Polls

/-! The functions of oreLibs.SelectMod.Polls by their names, for the difftest and for telling wrong functions apart -/

namespace PyLean.CoreLibs.SelectMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.EmailMod

def pollsIn (W : World St V) (fn : String) (l : List V) : Option (M St V V) :=
  let x : Args := ⟨l⟩
  match fn with
  | "_PollLikeSelector.__init__" => some (unit (pollInit W (x.v 0)))
  | "_PollLikeSelector.register" => some (pollRegister W (x.v 0, x.v 1, x.v 2, x.o 3))
  | "_PollLikeSelector.unregister" => some (pollUnregister W (x.v 0, x.v 1))
  | "_PollLikeSelector.modify" => some (pollModify W (x.v 0, x.v 1, x.v 2, x.o 3))
  | "_PollLikeSelector.select" => some (pollSelect W fuel (x.v 0, x.o 1))
  | "EpollSelector.fileno" => some (epollFileno W (x.v 0))
  | "EpollSelector.select" => some (epollSelect W fuel (x.v 0, x.o 1))
  | "EpollSelector.close" => some (unit (epollClose W (x.v 0)))
  | "DevpollSelector.fileno" => some (devpollFileno W (x.v 0))
  | "DevpollSelector.close" => some (unit (devpollClose W (x.v 0)))
  | "KqueueSelector.__init__" => some (unit (queueInit W (x.v 0)))
  | "KqueueSelector.fileno" => some (queueFileno W (x.v 0))
  | "KqueueSelector.register" => some (queueRegister W (x.v 0, x.v 1, x.v 2, x.o 3))
  | "KqueueSelector.unregister" => some (queueUnregister W (x.v 0, x.v 1))
  | "KqueueSelector.select" => some (queueSelect W fuel (x.v 0, x.o 1))
  | "KqueueSelector.close" => some (unit (queueClose W (x.v 0)))
  | "_can_use" => some (canUse W (x.v 0))
  | "DefaultSelector" => some (chooseDefault W ())
  | _ => none
end PyLean.CoreLibs.SelectMod
