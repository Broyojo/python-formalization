import PyLean.CoreLibs.Cli.Replay
import PyLean.TextLibs.Base64Main
import PyLean.TextLibs.QuopriMain

/-! Difftests of `main` of Lib/base64.py and Lib/quopri.py: a recorded run is replayed (CoreLibs/Cli/Replay.lean). -/

namespace PyLean.TextLibs

open Lean PyLean PyLean.CoreLibs.Cli.Replay
open PyLean.TextLibs.Quopri.Any (QWorld)

def worldR : QWorld S := (Quopri.Any.Tape.tapeQ fun _ => "S").up RS

def b64R (j : Json) : Base64Main.MSys S where
  toSys := sysR j
  B := { worldR.toBWorld with
    read := fun f n => askV "read" [valJ f, toJson n]
    readline := fun f => askV "readline" [valJ f]
    write := fun f v => ask_ "write" [valJ f, valJ v] }
  bytesIO d := askV "bytesio" [valJ d]
  fuel := 200

def flag (j : Json) (k : String) : Bool := ((j.getObjVal? k).toOption.bind fun b => b.getBool?.toOption).getD true

def quopriR (j : Json) : QuopriMain.QSys S where
  toSys := sysR j
  Q := worldR
  files i o := {
    read := askV "fread" [valJ i]
    readline := askV "freadline" [valJ i]
    writer := do
      match ← askV "writer" [valJ o] with
      | .obj r => return r
      | _ => stop "no write method"
    write := fun w v => ask_ "fwrite" [valJ (.obj w), valJ v] }
  a2b := flag j "a2b"
  b2a := flag j "b2a"
  fuel := 400

def runMain (fn : String) (j : Json) : Option (Except String Json) :=
  match fn with
  | "base64.main" => some (result (fun _ => .null) j (Base64Main.main (b64R j)))
  | "quopri.main" => some (result (fun _ => .null) j (QuopriMain.main (quopriR j)))
  | _ => none

end PyLean.TextLibs
