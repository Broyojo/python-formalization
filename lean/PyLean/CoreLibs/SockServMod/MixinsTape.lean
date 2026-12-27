import PyLean.CoreLibs.SockServMod.Tape0
import PyLean.CoreLibs.SockServMod.Mixins

/-! The functions of oreLibs.SockServMod.Mixins by their names, for the difftest and for telling wrong functions apart -/

namespace PyLean.CoreLibs.SockServMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.EmailMod

def mixinsIn (W : World St V) (fn : String) (l : List V) : Option (M St V V) :=
  let x : Args := ⟨l⟩
  match fn with
  | "ForkingMixIn.collect_children" => some (unit (collectChildren W fuel (x.v 0, x.o 1)))
  | "ForkingMixIn.handle_timeout" => some (unit (forkTimeout W (x.v 0)))
  | "ForkingMixIn.service_actions" => some (unit (forkActions W (x.v 0)))
  | "ForkingMixIn.process_request" => some (unit (forkProcess W (x.v 0, x.v 1, x.v 2)))
  | "ForkingMixIn.server_close" => some (unit (forkServerClose W (x.v 0)))
  | "_Threads.append" => some (unit (threadsAppend W (x.v 0, x.v 1)))
  | "_Threads.pop_all" => some (threadsPopAll W (x.v 0))
  | "_Threads.join" => some (unit (threadsJoin W fuel (x.v 0)))
  | "_Threads.reap" => some (unit (threadsReap W fuel (x.v 0)))
  | "_NoThreads.append" => some (noThreadsAppend W (x.v 0, x.v 1))
  | "_NoThreads.join" => some (noThreadsJoin W (x.v 0))
  | "ThreadingMixIn.process_request_thread" => some (unit (threadRun W (x.v 0, x.v 1, x.v 2)))
  | "ThreadingMixIn.process_request" => some (unit (threadProcess W (x.v 0, x.v 1, x.v 2)))
  | "ThreadingMixIn.server_close" => some (unit (threadServerClose W (x.v 0)))
  | "BaseRequestHandler.__init__" => some (unit (handlerInit W (x.v 0, x.v 1, x.v 2, x.v 3)))
  | "BaseRequestHandler.setup" => some (handlerSetup W (x.v 0))
  | "BaseRequestHandler.handle" => some (handlerHandle W (x.v 0))
  | "BaseRequestHandler.finish" => some (handlerFinish W (x.v 0))
  | "StreamRequestHandler.setup" => some (unit (streamSetup W (x.v 0)))
  | "StreamRequestHandler.finish" => some (unit (streamFinish W (x.v 0)))
  | "_SocketWriter.__init__" => some (unit (writerInit W (x.v 0, x.v 1)))
  | "_SocketWriter.writable" => some (writerWritable W (x.v 0))
  | "_SocketWriter.write" => some (writerWrite W (x.v 0, x.v 1))
  | "_SocketWriter.fileno" => some (writerFileno W (x.v 0))
  | "DatagramRequestHandler.setup" => some (unit (gramSetup W (x.v 0)))
  | "DatagramRequestHandler.finish" => some (unit (gramFinish W (x.v 0)))
  | "__getattr__" => some (modGetattr W (x.v 0))
  | _ => none
end PyLean.CoreLibs.SockServMod
