import PyLean.CoreLibs.Cwx.Model

/-! Text for sys.stdout and sys.stderr from C code. Python/sysmodule.c:4579-4727, CPython 3.15.2, as it is written -/

namespace PyLean.CoreLibs.Syw
open PyLean.CoreLibs.Flp (T cs)
open PyLean.CoreLibs.Cwx (Err)

/-- The stream of C: stdout or stderr -/
inductive Stream | stdout | stderr
  deriving DecidableEq
/-- The exception that is set, and the rest -/
structure St (S : Type) where
  exc : Option Err
  out : S
/-- What is outside. O is for objects, A for a format with its arguments; bytes are numbers. -/
structure World (O A S : Type) where
  /-- PySys_GetAttr(name) -/
  attr : T → S → Except Err O × S
  /-- PyObject_CallMethodOneArg(file, 'write', text) -/
  write : O → O → S → Except Err Unit × S
  /-- PyUnicode_FromString() -/
  str : List Nat → S → Except Err O × S
  /-- All bytes that PyOS_vsnprintf() would write with room enough; `none` when it reports an error -/
  printf : A → Option (List Nat)
  /-- PyUnicode_FromFormatV(), PyUnicode_AsUTF8() -/
  format : A → S → Except Err O × S
  utf8 : O → S → Except Err (List Nat) × S
  /-- fputs(bytes, stream), up to the first NUL -/
  puts : List Nat → Stream → S → S

section
variable {O A S : Type} (W : World O A S)
/-- A C string ends at its first NUL. -/
def cstr (b : List Nat) : List Nat := b.takeWhile (· ≠ 0)
/-- sys_pyfile_write_unicode() (:4582-4594); NULL is `none`. -/
def pyWriteUnicode_ (unicode : O) (file : Option O) (s : St S) : Int × St S := match file with
  | none => (-1, s)
  | some f => match W.write f unicode s.out with
    | (.error e, x) => (-1, ⟨some e, x⟩)
    | (.ok _, x) => (0, { s with out := x })
/-- sys_pyfile_write() (:4596-4612) -/
def pyWrite_ (text : List Nat) (file : Option O) (s : St S) : Int × St S := match file with
  | none => (-1, s)
  | some f => match W.str text s.out with
    | (.error e, x) => (-1, ⟨some e, x⟩)
    | (.ok u, x) => pyWriteUnicode_ W u (some f) { s with out := x }
/-- PySys_GetAttr() for these functions: the file or NULL with an exception -/
def file_ (key : T) (s : St S) : Option O × St S := match W.attr key s.out with
  | (.error e, x) => (none, ⟨some e, x⟩)
  | (.ok f, x) => (some f, { s with out := x })
/-- sys_write() (:4642-4664); `none` when PyOS_vsnprintf() reports an error: what is in the buffer then is not laid down. -/
def sysWrite_ (key : T) (fp : Stream) (a : A) (s : St S) : Option (St S) := match W.printf a with
  | none => none
  | some all =>
    let buffer := cstr (all.take 1000)
    let (file, s1) := file_ W key { s with exc := none }
    let r := pyWrite_ W buffer file s1
    let s2 := if r.1 ≠ 0 then ⟨none, W.puts buffer fp r.2.out⟩ else r.2
    let s3 := if all.length ≥ 1001 then
        let r := pyWrite_ W (cs "... truncated" |>.map Char.toNat) file s2
        if r.1 ≠ 0 then { r.2 with out := W.puts (cs "... truncated" |>.map Char.toNat) fp r.2.out } else r.2
      else s2
    some { s3 with exc := s.exc }
/-- PySys_WriteStdout() (:4666-4674), PySys_WriteStderr() (:4676-4684) -/
def writeStdout_ (a : A) (s : St S) : Option (St S) := sysWrite_ W (cs "stdout") .stdout a s
def writeStderr_ (a : A) (s : St S) : Option (St S) := sysWrite_ W (cs "stderr") .stderr a s
/-- sys_format() (:4686-4707) -/
def sysFormat_ (key : T) (fp : Stream) (a : A) (s : St S) : St S := match W.format a s.out with
  | (.error _, x) => ⟨s.exc, x⟩
  | (.ok message, x) =>
    let (file, s1) := file_ W key ⟨none, x⟩
    let r := pyWriteUnicode_ W message file s1
    let s2 : St S := if r.1 ≠ 0 then match W.utf8 message r.2.out with
        | (.error e, x) => ⟨some e, x⟩
        | (.ok b, x) => ⟨none, W.puts (cstr b) fp x⟩
      else r.2
    { s2 with exc := s.exc }
/-- PySys_FormatStdout() (:4709-4717), PySys_FormatStderr() (:4719-4727) -/
def formatStdout_ (a : A) (s : St S) : St S := sysFormat_ W (cs "stdout") .stdout a s
def formatStderr_ (a : A) (s : St S) : St S := sysFormat_ W (cs "stderr") .stderr a s
end
end PyLean.CoreLibs.Syw
