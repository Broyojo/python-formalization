import PyLean.TextLibs.Lh.Tape
import PyLean.TextLibs.Lf.Dict

/-! The world of Lh/Tape.lean with the exceptions that the bodies of Lib/logging/config.py meet, and the functions by their names, for the difftest and for telling wrong functions apart -/

namespace PyLean.TextLibs.Lf

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.Cli (cs raise)

def isExcF (c : String) (v : V) : Bool :=
  match v with
  | .pr (.at _ t) _ =>
    if t = cs "configparser.ParsingError" then c == "configparser.ParsingError" || up 8 c "Exception"
    else if t = cs "NameError" then c == "NameError" || up 8 c "Exception"
    else if t = cs "UnboundLocalError" then c == "UnboundLocalError" || c == "NameError" || up 8 c "Exception"
    else Lh.isExcH c v
  | _ => false
def fW : World St V := { Lh.hW with
  isExc := isExcF
  test := fun n a => match n, a with
    | "_ != _", [.at 2 a, .at 2 b] => return a != b
    | n, a => Lh.hW.test n a }
def fuel : Nat := 200
def tableIn (W : World St V) (fn : String) (a : List V) : Option (M St V V) :=
  let v (i : Nat) : V := a.getD i (.at 0 [])
  let o (i : Nat) : Option V := if a.getD i (.at 12 []) = .at 12 [] then none else some (v i)
  let u (m : M St V Unit) : M St V V := do m; return .at 0 []
  match fn with
  | "fileConfig" => u (fileConfig W ⟨v 0, o 1, o 2, o 3⟩)
  | "_resolve" => resolveName W fuel (v 0)
  | "_strip_spaces" => stripSpaces W (v 0)
  | "_create_formatters" => createFormatters W fuel (v 0)
  | "_install_handlers" => installHandlers W fuel (v 0, v 1)
  | "_handle_existing_loggers" => u (existingLoggers W fuel (v 0, v 1, v 2))
  | "_install_loggers" => u (installLoggers W fuel (v 0, v 1, v 2))
  | "_clearExistingHandlers" => u (clearHandlers W ())
  | "valid_ident" => validIdent W (v 0)
  | "ConvertingMixin.convert_with_key" => convertKey W (v 0, v 1, v 2, o 3)
  | "ConvertingMixin.convert" => convertIn W (v 0, v 1)
  | "ConvertingDict.__getitem__" => itemOf W "dict.__getitem__(_, _)" (v 0, v 1)
  | "ConvertingDict.get" => dictGet W (v 0, v 1, o 2)
  | "ConvertingDict.pop" => dictPop W (v 0, v 1, o 2)
  | "ConvertingList.__getitem__" => itemOf W "list.__getitem__(_, _)" (v 0, v 1)
  | "ConvertingList.pop" => listPop W (v 0, o 1)
  | "ConvertingTuple.__getitem__" => tupleItem W (v 0, v 1)
  | "BaseConfigurator.__init__" => u (confInit W (v 0, v 1))
  | "BaseConfigurator.resolve" => resolve W fuel (v 0, v 1)
  | "BaseConfigurator.ext_convert" => extConvert W (v 0, v 1)
  | "BaseConfigurator.cfg_convert" => cfgConvert W fuel (v 0, v 1)
  | "BaseConfigurator.convert" => convert W (v 0, v 1)
  | "BaseConfigurator.configure_custom" => custom W fuel (v 0, v 1)
  | "BaseConfigurator.as_tuple" => asTuple W (v 0, v 1)
  | "_is_queue_like_object" => queueLike W (v 0)
  | "DictConfigurator.configure" => u (configure W fuel (v 0))
  | "DictConfigurator.configure_formatter" => confFormatter W (v 0, v 1)
  | "DictConfigurator.configure_filter" => confFilter W (v 0, v 1)
  | "DictConfigurator.add_filters" => u (addFilters W fuel (v 0, v 1, v 2))
  | "DictConfigurator._configure_queue_handler" => queueHandler W (v 0, v 1, v 2)
  | "DictConfigurator.configure_handler" => confHandler W fuel (v 0, v 1)
  | "DictConfigurator.add_handlers" => u (addHandlers W fuel (v 0, v 1, v 2))
  | "DictConfigurator.common_logger_config" => u (commonConfig W fuel (v 0, v 1, v 2, o 3))
  | "DictConfigurator.configure_logger" => u (confLogger W (v 0, v 1, v 2, o 3))
  | "DictConfigurator.configure_root" => u (confRoot W (v 0, v 1, o 2))
  | "dictConfig" => u (dictConfig W (v 0))
  | "listen" => listen W (o 0, o 1)
  | "ConfigStreamHandler.handle" => u (serveOne W fuel (v 0))
  | "ConfigSocketReceiver.__init__" => u (recvInit W fuel (v 0, ⟨o 1, o 2, o 3, o 4, o 5⟩))
  | "ConfigSocketReceiver.serve_until_stopped" => u (serve W fuel (v 0))
  | "Server.__init__" => u (threadInit W (v 0, v 1, v 2, v 3, v 4))
  | "Server.run" => u (threadRun W (v 0))
  | "stopListening" => u (stopListening W ())
  | _ => none
end PyLean.TextLibs.Lf
