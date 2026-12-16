import PyLean.Pickle.ToolsDisExact

/-!
`pickletools._main` (`Lib/pickletools.py:2888-2930`, new in 3.15.2), the command line
front end: `python -m pickletools [-o OUT] [-m] [-l N] [-a] [-p PREAMBLE] FILE...`.

Scope (stated):
* `parser.parse_args(args)` (`:2889-2911`) is not modelled: the model starts from the
  parsed `Namespace` (`MainNS`), whose `pickle_file` argparse makes non-empty
  (`nargs='+'`) and whose `indentlevel` it makes an int. Its usage errors (`SystemExit`)
  and `--help` are out of scope.
* `args.preamble.format(name=name)` is `str.format` of a user template: an explicit
  function `fmt`, which may raise (`KeyError`, `ValueError`, `IndexError`, ...).
* the files, `sys.stdout` and `sys.stdin.buffer` are a world `ω` with callbacks
  (`MainWorld`): `open(path, 'w')`, `output.write`, `output.close()`, `open(path, 'rb')`
  (its bytes), `f.close()` at the end of `with`, and `get_theme(tty_file=output)`; each may
  raise. An input file is read as bytes with a working `tell` (a regular file); its
  `read` does not raise. `sys.stdin.buffer` is its bytes and how its `tell` behaves: it
  raises `OSError: [Errno 29] Illegal seek` on a pipe or a terminal. A second `-` is out of
  scope (the model gives it the same bytes, where CPython continues after the first
  pickle).
-/

namespace PyLean.Pickle

open PyLean

/-- The `Namespace` `parse_args` returns (`:2889-2911`). -/
structure MainNS where
  pickle_file : List String
  output : Option String
  memo : Bool
  indentlevel : Int
  annotate : Bool
  preamble : String

/-- Where `output` writes: `sys.stdout`, or the file opened by `-o`. -/
inductive Dest where
  | stdout
  | file
  deriving DecidableEq, Repr

/-- The files and standard streams, as callbacks on a state `ω`. -/
structure MainWorld (ω : Type) where
  /-- `output.write(x)`. -/
  write : ω → Dest → String → ω × Option PyExc
  /-- `get_theme(tty_file=output).pickletools`. -/
  theme : ω → Dest → ω × Except PyExc PTheme
  /-- `open(path, 'w')`. -/
  openOut : ω → String → ω × Option PyExc
  /-- `output.close()`. -/
  closeOut : ω → ω × Option PyExc
  /-- `open(path, 'rb')`: the bytes of the file. -/
  openIn : ω → String → ω × Except PyExc Bytes
  /-- `f.close()` when the `with` block ends. -/
  closeIn : ω → ω × Option PyExc
  /-- `sys.stdin.buffer`: its bytes and its `tell`. -/
  stdin : ω → Bytes × TellMode

/-- `get_theme(tty_file=output)` as an action of `dis`. -/
def themeAct {ω : Type} (W : MainWorld ω) (dest : Dest) : DIO ω PTheme := fun st =>
  match W.theme st.out dest with
  | (o, .ok t) => .ok (t, { st with out := o })
  | (o, .error e) => .error (e, { st with out := o })

/-- `dis(src, output, memo, args.indentlevel, annotate)`: the world and memo after it. -/
def mainDis {ω : Type} (W : MainWorld ω) (dest : Dest) (tell : TellMode) (data : Bytes)
    (memo : List (Int × String)) (il ann : Int) (o : ω) : DW ω × Option PyExc :=
  disIO (fun o x => W.write o dest x) (themeAct W dest) tell data memo il ann o

/-- The preamble, `:2919-2922`: written only when there is more than one file. -/
def mainPreamble {ω : Type} (W : MainWorld ω) (ns : MainNS) (dest : Dest)
    (fmt : String → String → Except PyExc String) (arg : String) (o : ω) : ω × Option PyExc :=
  if ns.pickle_file.length > 1 then
    let name := if arg = "-" then "<stdin>" else arg
    match fmt ns.preamble name with
    | .error e => (o, some e)
    | .ok p => W.write o dest (p ++ "\n")
  else (o, none)

/-- One file, `:2923-2928`: `dis` of stdin for `-`, else of the file opened with `with`,
whose `close` runs whether `dis` raised or not, and whose exception replaces `dis`'s.
The memo is the one carried along with `-m`, else a new dict (`memo=None`). -/
def mainOne {ω : Type} (W : MainWorld ω) (ns : MainNS) (dest : Dest) (ann : Int) (arg : String)
    (memo : List (Int × String)) (o : ω) : DW ω × Option PyExc :=
  let m := if ns.memo then memo else []
  if arg = "-" then
    mainDis W dest (W.stdin o).2 (W.stdin o).1 m ns.indentlevel ann o
  else
    match W.openIn o arg with
    | (o1, .error e) => (⟨o1, m⟩, some e)
    | (o1, .ok data) =>
      let r := mainDis W dest .yes data m ns.indentlevel ann o1
      match W.closeIn r.1.out with
      | (o2, some e) => (⟨o2, r.1.memo⟩, some e)
      | (o2, none) => (⟨o2, r.1.memo⟩, r.2)

/-- The loop over the files, `:2917-2928`. -/
def mainLoop {ω : Type} (W : MainWorld ω) (ns : MainNS) (dest : Dest)
    (fmt : String → String → Except PyExc String) (ann : Int) :
    List String → List (Int × String) → ω → ω × Option PyExc
  | [], _, o => (o, none)
  | arg :: rest, memo, o =>
    match mainPreamble W ns dest fmt arg o with
    | (o1, some e) => (o1, some e)
    | (o1, none) =>
      match mainOne W ns dest ann arg memo o1 with
      | (st, some e) => (st.out, some e)
      | (st, none) => mainLoop W ns dest fmt ann rest st.memo st.out

/-- `_main` after `parse_args`, `:2912-2930`. -/
def mainIO {ω : Type} (W : MainWorld ω) (fmt : String → String → Except PyExc String) (ns : MainNS)
    (o : ω) : ω × Option PyExc :=
  let ann : Int := if ns.annotate then 30 else 0
  match ns.output with
  | none => mainLoop W ns .stdout fmt ann ns.pickle_file [] o
  | some path =>
    match W.openOut o path with
    | (o1, some e) => (o1, some e)
    | (o1, none) =>
      let r := mainLoop W ns .file fmt ann ns.pickle_file [] o1
      match W.closeOut r.1 with
      | (o2, some e) => (o2, some e)
      | (o2, none) => (o2, r.2)

/-! ## The statement -/

/-- A world of named files and a captured stdout, as the witnesses use: `out` collects
what is written to `sys.stdout` (`Dest.stdout`) and to the `-o` file (`Dest.file`). -/
structure SW where
  stdout : String := ""
  file : String := ""
  opened : Bool := false

def swWorld (files : List (String × Bytes)) (stdin : Bytes × TellMode) (th : PTheme) : MainWorld SW where
  write o d x := match d with
    | .stdout => ({ o with stdout := o.stdout ++ x }, none)
    | .file => ({ o with file := o.file ++ x }, none)
  theme o _ := (o, .ok th)
  openOut o p := if p = "" then (o, some (.named "FileNotFoundError" "[Errno 2] No such file or directory: ''"))
    else ({ o with opened := true }, none)
  closeOut o := (o, none)
  openIn o p := match files.lookup p with
    | some b => (o, .ok b)
    | none => (o, .error (.named "FileNotFoundError" s!"[Errno 2] No such file or directory: '{p}'"))
  closeIn o := (o, none)
  stdin _ := stdin

/-- `"==> {name} <==".format(name=n)`, the default preamble; any other template is
taken to have no field. -/
def dfltFmt (p n : String) : Except PyExc String :=
  if p = "==> {name} <==" then .ok ("==> " ++ n ++ " <==") else .ok p

/-- **`_main`** (`Lib/pickletools.py:2888-2930`) from the parsed arguments, every world:

* `stdout`/`file`: without `-o` the loop writes to `sys.stdout`; with `-o PATH` it opens
  `PATH` first (its exception ends `_main` with nothing written), runs the loop on it, and
  closes it in `finally`, whose exception replaces the loop's;
* `loop`: per argument in order, the preamble `fmt(preamble, name)` plus `"\n"` in one write
  when there are several files (`<stdin>` for `-`), then `dis` with `indentlevel`,
  `annotate` 30 or 0, and the memo carried over with `-m` or new; the first exception
  ends the loop;
* `one`: `-` disassembles `sys.stdin.buffer`; a path is opened (`open`'s exception
  propagates), disassembled with `tell`, and closed even when `dis` raised;
* witnesses (`MainWitness`) run on 3.15.2 (`_main([...])` over temporary files, stdout captured): two
  files sharing a memo key work with `-m` and fail without, an `-a -l 0` run, a missing
  file, and stdin from a pipe, whose `tell` raises `OSError` before anything is printed.
-/
def MainExact : Prop :=
  (∀ {ω : Type} (W : MainWorld ω) (fmt : String → String → Except PyExc String) (ns : MainNS) (o : ω),
    ns.output = none →
    mainIO W fmt ns o = mainLoop W ns .stdout fmt (if ns.annotate then 30 else 0) ns.pickle_file [] o) ∧
  (∀ {ω : Type} (W : MainWorld ω) (fmt : String → String → Except PyExc String) (ns : MainNS) (o : ω)
      (path : String),
    ns.output = some path →
    mainIO W fmt ns o =
      match W.openOut o path with
      | (o1, some e) => (o1, some e)
      | (o1, none) =>
        match W.closeOut (mainLoop W ns .file fmt (if ns.annotate then 30 else 0) ns.pickle_file [] o1).1 with
        | (o2, some e) => (o2, some e)
        | (o2, none) => (o2, (mainLoop W ns .file fmt (if ns.annotate then 30 else 0) ns.pickle_file [] o1).2)) ∧
  (∀ {ω : Type} (W : MainWorld ω) (ns : MainNS) (dest : Dest) (fmt : String → String → Except PyExc String)
      (ann : Int) (arg : String) (rest : List String) (memo : List (Int × String)) (o : ω),
    mainLoop W ns dest fmt ann (arg :: rest) memo o =
      match (if ns.pickle_file.length > 1 then
          match fmt ns.preamble (if arg = "-" then "<stdin>" else arg) with
          | .error e => (o, some e)
          | .ok p => W.write o dest (p ++ "\n")
        else (o, none)) with
      | (o1, some e) => (o1, some e)
      | (o1, none) =>
        match (if arg = "-" then
            mainDis W dest (W.stdin o1).2 (W.stdin o1).1 (if ns.memo then memo else []) ns.indentlevel ann o1
          else
            match W.openIn o1 arg with
            | (o2, .error e) => (⟨o2, if ns.memo then memo else []⟩, some e)
            | (o2, .ok data) =>
              match W.closeIn (mainDis W dest .yes data (if ns.memo then memo else []) ns.indentlevel ann o2).1.out with
              | (o3, some e) => (⟨o3, (mainDis W dest .yes data (if ns.memo then memo else []) ns.indentlevel ann o2).1.memo⟩, some e)
              | (o3, none) => (⟨o3, (mainDis W dest .yes data (if ns.memo then memo else []) ns.indentlevel ann o2).1.memo⟩,
                  (mainDis W dest .yes data (if ns.memo then memo else []) ns.indentlevel ann o2).2)) with
        | (st, some e) => (st.out, some e)
        | (st, none) => mainLoop W ns dest fmt ann rest st.memo st.out) ∧
  (∀ {ω : Type} (W : MainWorld ω) (ns : MainNS) (dest : Dest) (fmt : String → String → Except PyExc String)
      (ann : Int) (memo : List (Int × String)) (o : ω),
    mainLoop W ns dest fmt ann [] memo o = (o, none))

theorem mainExact_proven : MainExact := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ω W fmt ns o h
    simp only [mainIO, h]
  · intro ω W fmt ns o path h
    simp only [mainIO, h]
  · intro ω W ns dest fmt ann arg rest memo o
    rw [mainLoop]
    unfold mainPreamble mainOne
    rfl
  · intro ω W ns dest fmt ann memo o
    rfl

/-! ## Witnesses -/

def wFiles : List (String × Bytes) :=
  [("a.pkl", [0x4e, 0x70, 0x30, 0x0a, 0x2e]), ("b.pkl", [0x67, 0x30, 0x0a, 0x2e]),
   ("c.pkl", [0x28, 0x4e, 0x74, 0x2e])]

/-- `sys.stdin.buffer` over a pipe holding `b'N.'`: its `tell` raises. -/
def wPipe : Bytes × TellMode := ([0x4e, 0x2e], .raises (.named "OSError" "[Errno 29] Illegal seek"))

def wNS (files : List String) : MainNS :=
  { pickle_file := files, output := none, memo := false, indentlevel := 4, annotate := false,
    preamble := "==> {name} <==" }

def wRun (ns : MainNS) : String × String × Option PyExc :=
  let r := mainIO (swWorld wFiles wPipe PTheme.none) dfltFmt ns {}
  (r.1.stdout, r.1.file, r.2)

/-- `_main` run on 3.15.2 in a directory holding `a.pkl` (`b'Np0\n.'`), `b.pkl`
(`b'g0\n.'`) and `c.pkl` (`b'(Nt.'`), stdout captured, and `python -m pickletools` with
`b'N.'` piped on stdin. -/
def MainWitness : Prop :=
  wRun { wNS ["a.pkl", "b.pkl"] with memo := true } = ("==> a.pkl <==\n    0: N    NONE\n    1: p    PUT        0\n    4: .    STOP\nhighest protocol among opcodes = 0\n==> b.pkl <==\n    0: g    GET        0\n    3: .    STOP\nhighest protocol among opcodes = 0\n", "", none) ∧
  wRun (wNS ["a.pkl", "b.pkl"]) =
    ("==> a.pkl <==\n    0: N    NONE\n    1: p    PUT        0\n    4: .    STOP\nhighest protocol among opcodes = 0\n==> b.pkl <==\n    0: g    GET        0\n", "", some (.valueError "memo key 0 has never been stored into")) ∧
  wRun { wNS ["c.pkl"] with annotate := true, indentlevel := 0 } = ("    0: (    MARK                      Push markobject onto the stack.\n    1: N    NONE                      Push None on the stack.\n    2: t    TUPLE      (MARK at 0)    Build a tuple out of the topmost stack slice, after markobject.\n    3: .    STOP                      Stop the unpickling machine.\nhighest protocol among opcodes = 0\n", "", none) ∧
  wRun (wNS ["nope.pkl"]) =
    ("", "", some (.named "FileNotFoundError" "[Errno 2] No such file or directory: 'nope.pkl'")) ∧
  wRun { wNS ["a.pkl"] with output := some "out.txt" } = ("", "    0: N    NONE\n    1: p    PUT        0\n    4: .    STOP\nhighest protocol among opcodes = 0\n", none) ∧
  wRun (wNS ["-"]) = ("", "", some (.named "OSError" "[Errno 29] Illegal seek")) ∧
  wRun (wNS ["-", "a.pkl"]) = ("==> <stdin> <==\n", "", some (.named "OSError" "[Errno 29] Illegal seek"))

theorem mainWitness_proven : MainWitness := by
  unfold MainWitness
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- `_main` from the parsed arguments, every world (`MainExact`), and the runs of
`MainWitness`. -/
def MainWhole : Prop := MainExact ∧ MainWitness

theorem mainWhole_proven : MainWhole := ⟨mainExact_proven, mainWitness_proven⟩

/-- `python -m pickletools -` disassembles a pickle on standard input ("`-` to indicate
reading from standard input", `Doc/library/pickletools.rst:78-80`): for every stdin that
holds `b'N.'`, whatever kind of file it is, `_main(['-'])` raises nothing. -/
def MainStdinPipe : Prop :=
  ∀ tm : TellMode, (mainIO (swWorld wFiles ([0x4e, 0x2e], tm) PTheme.none) dfltFmt (wNS ["-"]) {}).2 = none

theorem mainStdinPipe_refuted : ¬MainStdinPipe := by
  intro h
  have := h (.raises (.named "OSError" "[Errno 29] Illegal seek"))
  revert this
  decide +kernel

end PyLean.Pickle
