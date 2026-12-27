import PyLean.CoreLibs.SockServMod.Tape0
import PyLean.CoreLibs.SockServMod.Servers

/-! The functions of oreLibs.SockServMod.Servers by their names, for the difftest and for telling wrong functions apart -/

namespace PyLean.CoreLibs.SockServMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.EmailMod

def serversIn (W : World St V) (fn : String) (l : List V) : Option (M St V V) :=
  let x : Args := ⟨l⟩
  match fn with
  | "BaseServer.__init__" => some (unit (baseInit W (x.v 0, x.v 1, x.v 2)))
  | "BaseServer.server_activate" => some (baseActivate W (x.v 0))
  | "BaseServer.serve_forever" => some (unit (serveForever W fuel (x.v 0, x.o 1)))
  | "BaseServer.shutdown" => some (unit (shutdownIt W (x.v 0)))
  | "BaseServer.service_actions" => some (baseActions W (x.v 0))
  | "BaseServer.handle_request" => some (handleRequest W fuel (x.v 0))
  | "BaseServer._handle_request_noblock" => some (handleNoblock W (x.v 0))
  | "BaseServer.handle_timeout" => some (baseTimeout W (x.v 0))
  | "BaseServer.verify_request" => some (baseVerify W (x.v 0, x.v 1, x.v 2))
  | "BaseServer.process_request" => some (unit (baseProcess W (x.v 0, x.v 1, x.v 2)))
  | "BaseServer.server_close" => some (baseServerClose W (x.v 0))
  | "BaseServer.finish_request" => some (unit (baseFinish W (x.v 0, x.v 1, x.v 2)))
  | "BaseServer.shutdown_request" => some (unit (baseShutdownRequest W (x.v 0, x.v 1)))
  | "BaseServer.close_request" => some (baseCloseRequest W (x.v 0, x.v 1))
  | "BaseServer.handle_error" => some (unit (baseError W (x.v 0, x.v 1, x.v 2)))
  | "BaseServer.__enter__" => some (baseEnter W (x.v 0))
  | "BaseServer.__exit__" => some (baseExit W (x.v 0, x.v 1))
  | "TCPServer.__init__" => some (unit (tcpInit W (x.v 0, x.v 1, x.v 2, x.o 3)))
  | "TCPServer.server_bind" => some (unit (tcpBind W (x.v 0)))
  | "TCPServer.server_activate" => some (unit (tcpActivate W (x.v 0)))
  | "TCPServer.server_close" => some (unit (tcpServerClose W (x.v 0)))
  | "TCPServer.fileno" => some (tcpFileno W (x.v 0))
  | "TCPServer.get_request" => some (tcpGetRequest W (x.v 0))
  | "TCPServer.shutdown_request" => some (unit (tcpShutdownRequest W (x.v 0, x.v 1)))
  | "TCPServer.close_request" => some (unit (tcpCloseRequest W (x.v 0, x.v 1)))
  | "UDPServer.get_request" => some (udpGetRequest W (x.v 0))
  | "UDPServer.server_activate" => some (udpActivate W (x.v 0))
  | "UDPServer.shutdown_request" => some (unit (udpShutdownRequest W (x.v 0, x.v 1)))
  | "UDPServer.close_request" => some (udpCloseRequest W (x.v 0, x.v 1))
  | _ => none
end PyLean.CoreLibs.SockServMod
