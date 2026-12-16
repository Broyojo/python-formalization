import PyLean.Pickle.ToolsDisErr

/-!
`pickletools._main` (`Lib/pickletools.py:2888-2930`, new in 3.15.2), the command line
front end: `python -m pickletools [-o OUT] [-m] [-l N] [-a] [-p PREAMBLE] FILE...`.

Scope (stated):
* `parser.parse_args(args)` (`:2889-2910`) is not modelled: the model starts from the
  parsed `Namespace` (`MainNS`), whose `pickle_file` argparse makes non-empty
  (`nargs='+'`) and whose `indentlevel` it makes an int. Its usage errors (`SystemExit`)
  and `--help` are out of scope.
* `args.preamble.format(name=name)` is `str.format` of a user template: an explicit
  function `fmt`, which may raise (`KeyError`, `ValueError`, `IndexError`, ...).
* the files, `sys.stdout` and `sys.stdin.buffer` are a world `ω` with callbacks
  (`MainWorld`): `open(path, 'w')`, `output.write`, `output.close()`, `open(path, 'rb')`,
  `f.close()` at the end of `with`, and `get_theme(tty_file=output)`; each may raise.
  `open(path, 'rb')` gives the file's bytes and how its `tell` behaves (`TellMode`): a
  regular file's works, a FIFO's or `/dev/stdin` on a pipe raises `OSError: [Errno 29]
  Illegal seek`. Reads do not raise.
* `sys.stdin.buffer` is one stream for the whole run: its bytes from offset 0 and its
  `tell`. Each `-` continues where the previous `dis` of stdin stopped reading, after its
  STOP (`_genops` reads no further, `:2321-2326`), and `tell` reports the absolute offset;
  stdin starts at offset 0 (a fresh redirect or pipe).
-/

namespace PyLean.Pickle

open PyLean

/-- The `Namespace` `parse_args` returns (`:2889-2910`). -/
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
  /-- `open(path, 'rb')`: the bytes of the file and its `tell`. -/
  openIn : ω → String → ω × Except PyExc (Bytes × TellMode)
  /-- `f.close()` when the `with` block ends. -/
  closeIn : ω → ω × Option PyExc
  /-- `sys.stdin.buffer`: all its bytes from offset 0, and its `tell`. -/
  stdin : Bytes × TellMode

/-- `get_theme(tty_file=output)` as an action of `dis`. -/
def themeAct {ω : Type} (W : MainWorld ω) (dest : Dest) : DIO ω PTheme := fun st =>
  match W.theme st.out dest with
  | (o, .ok t) => .ok (t, { st with out := o })
  | (o, .error e) => .error (e, { st with out := o })

/-- `disRun` on a stream already at offset `start`. -/
def disRunAt {σ : Type} (w : Writer σ) (t : PTheme) (tell : TellMode) (il ann : Int) (data : Bytes)
    (start : Nat) : DIO σ Unit :=
  match tell with
  | .raises e => dThrow e
  | .yes => disLoopIO w t true il ann data (data.length + 1) start { annocol := ann }
  | .no => disLoopIO w t false il ann data (data.length + 1) start { annocol := ann }

/-- `disIO` on a stream already at offset `start`. -/
def disIOAt {σ : Type} (w : Writer σ) (theme : DIO σ PTheme) (tell : TellMode) (data : Bytes)
    (start : Nat) (memo : List (Int × String)) (il ann : Int) (out : σ) : DW σ × Option PyExc :=
  let prog : DIO σ Unit := do
    let t ← theme
    disRunAt w t tell il ann data start
  match prog ⟨out, memo⟩ with
  | .ok ((), st) => (st, none)
  | .error (e, st) => (st, some e)

theorem disIOAt_zero {σ : Type} (w : Writer σ) (theme : DIO σ PTheme) (tell : TellMode) (data : Bytes)
    (memo : List (Int × String)) (il ann : Int) (out : σ) :
    disIOAt w theme tell data 0 memo il ann out = disIO w theme tell data memo il ann out := by
  unfold disIOAt disIO
  cases tell <;> rfl

/-- Where reading stops once `dis` has returned: just after the STOP opcode `_genops`
read last. -/
def stopEnd (tell : Bool) (data : Bytes) : Nat → Nat → Option Nat
  | 0, _ => none
  | f + 1, pos =>
    match genopStep tell pos data with
    | .ok (op, p') => if op.info.code == oSTOP then some p' else stopEnd tell data f p'
    | .error _ => none

/-- The offset of `sys.stdin.buffer` after a `dis` of it that returned, from `spos`. -/
def stdinNext (stdin : Bytes × TellMode) (spos : Nat) : Nat :=
  match stdin.2 with
  | .yes => (stopEnd true stdin.1 (stdin.1.length + 1) spos).getD spos
  | .no => (stopEnd false stdin.1 (stdin.1.length + 1) spos).getD spos
  | .raises _ => spos

/-- `dis(src, output, memo, args.indentlevel, annotate)` with `src` at offset `start`: the
world and memo after it. -/
def mainDis {ω : Type} (W : MainWorld ω) (dest : Dest) (tell : TellMode) (data : Bytes) (start : Nat)
    (memo : List (Int × String)) (il ann : Int) (o : ω) : DW ω × Option PyExc :=
  disIOAt (fun o x => W.write o dest x) (themeAct W dest) tell data start memo il ann o

/-- The preamble, `:2919-2922`: written only when there is more than one file. -/
def mainPreamble {ω : Type} (W : MainWorld ω) (ns : MainNS) (dest : Dest)
    (fmt : String → String → Except PyExc String) (arg : String) (o : ω) : ω × Option PyExc :=
  if ns.pickle_file.length > 1 then
    let name := if arg = "-" then "<stdin>" else arg
    match fmt ns.preamble name with
    | .error e => (o, some e)
    | .ok p => W.write o dest (p ++ "\n")
  else (o, none)

/-- One file, `:2923-2927`: `dis` of stdin from where it stands for `-` (and stdin's new
offset), else of the file opened with `with`, from offset 0, whose `close` runs whether
`dis` raised or not, and whose exception replaces `dis`'s. The memo is the one carried
along with `-m`, else a new dict (`memo=None`, `:2912`). -/
def mainOne {ω : Type} (W : MainWorld ω) (ns : MainNS) (dest : Dest) (ann : Int) (arg : String)
    (memo : List (Int × String)) (spos : Nat) (o : ω) : DW ω × Option PyExc × Nat :=
  let m := if ns.memo then memo else []
  if arg = "-" then
    let r := mainDis W dest W.stdin.2 W.stdin.1 spos m ns.indentlevel ann o
    (r.1, r.2, match r.2 with
      | none => stdinNext W.stdin spos
      | some _ => spos)
  else
    match W.openIn o arg with
    | (o1, .error e) => (⟨o1, m⟩, some e, spos)
    | (o1, .ok (data, tm)) =>
      let r := mainDis W dest tm data 0 m ns.indentlevel ann o1
      match W.closeIn r.1.out with
      | (o2, some e) => (⟨o2, r.1.memo⟩, some e, spos)
      | (o2, none) => (⟨o2, r.1.memo⟩, r.2, spos)

/-- The loop over the files, `:2917-2927`, with the memo and stdin's offset. -/
def mainLoop {ω : Type} (W : MainWorld ω) (ns : MainNS) (dest : Dest)
    (fmt : String → String → Except PyExc String) (ann : Int) :
    List String → List (Int × String) → Nat → ω → ω × Option PyExc
  | [], _, _, o => (o, none)
  | arg :: rest, memo, spos, o =>
    match mainPreamble W ns dest fmt arg o with
    | (o1, some e) => (o1, some e)
    | (o1, none) =>
      match mainOne W ns dest ann arg memo spos o1 with
      | (st, some e, _) => (st.out, some e)
      | (st, none, sp) => mainLoop W ns dest fmt ann rest st.memo sp st.out

/-- `_main` after `parse_args`, `:2911-2930`. -/
def mainIO {ω : Type} (W : MainWorld ω) (fmt : String → String → Except PyExc String) (ns : MainNS)
    (o : ω) : ω × Option PyExc :=
  let ann : Int := if ns.annotate then 30 else 0
  match ns.output with
  | none => mainLoop W ns .stdout fmt ann ns.pickle_file [] 0 o
  | some path =>
    match W.openOut o path with
    | (o1, some e) => (o1, some e)
    | (o1, none) =>
      let r := mainLoop W ns .file fmt ann ns.pickle_file [] 0 o1
      match W.closeOut r.1 with
      | (o2, some e) => (o2, some e)
      | (o2, none) => (o2, r.2)

/-! ## The statement -/

/-- **`_main`** (`Lib/pickletools.py:2888-2930`) from the parsed arguments, every world:

* `stdout`/`file`: without `-o` the loop writes to `sys.stdout`; with `-o PATH` it opens
  `PATH` first (its exception ends `_main` with nothing written), runs the loop on it, and
  closes it in `finally`, whose exception replaces the loop's;
* `loop`: per argument in order, the preamble `fmt(preamble, name)` plus `"\n"` in one write
  when there are several files (`<stdin>` for `-`), then `dis` with `indentlevel`,
  `annotate` 30 or 0, and the memo carried over with `-m` or new; the first exception
  ends the loop;
* `stdin`: `-` disassembles `sys.stdin.buffer` from the offset where the last `-` stopped
  (0 at first), with stdin's `tell`; after a `dis` that returned, the next `-` starts just
  after that pickle's STOP;
* `path`: a path is opened (`open`'s exception propagates), disassembled from offset 0 with
  its own `tell`, and closed even when `dis` raised, `close`'s exception winning;
* `dis`: on a stream at offset 0, `dis` here is `disIO` of `pickletools-dis-exact`.

Witnesses (`MainWitness`) run on 3.15.2. -/
def MainExact : Prop :=
  (∀ {ω : Type} (W : MainWorld ω) (fmt : String → String → Except PyExc String) (ns : MainNS) (o : ω),
    ns.output = none →
    mainIO W fmt ns o = mainLoop W ns .stdout fmt (if ns.annotate then 30 else 0) ns.pickle_file [] 0 o) ∧
  (∀ {ω : Type} (W : MainWorld ω) (fmt : String → String → Except PyExc String) (ns : MainNS) (o : ω)
      (path : String),
    ns.output = some path →
    mainIO W fmt ns o =
      match W.openOut o path with
      | (o1, some e) => (o1, some e)
      | (o1, none) =>
        match W.closeOut (mainLoop W ns .file fmt (if ns.annotate then 30 else 0) ns.pickle_file [] 0 o1).1 with
        | (o2, some e) => (o2, some e)
        | (o2, none) => (o2, (mainLoop W ns .file fmt (if ns.annotate then 30 else 0) ns.pickle_file [] 0 o1).2)) ∧
  -- loop
  (∀ {ω : Type} (W : MainWorld ω) (ns : MainNS) (dest : Dest) (fmt : String → String → Except PyExc String)
      (ann : Int) (arg : String) (rest : List String) (memo : List (Int × String)) (spos : Nat) (o : ω),
    mainLoop W ns dest fmt ann (arg :: rest) memo spos o =
      match (if ns.pickle_file.length > 1 then
          match fmt ns.preamble (if arg = "-" then "<stdin>" else arg) with
          | .error e => (o, some e)
          | .ok p => W.write o dest (p ++ "\n")
        else (o, none)) with
      | (o1, some e) => (o1, some e)
      | (o1, none) =>
        match mainOne W ns dest ann arg memo spos o1 with
        | (st, some e, _) => (st.out, some e)
        | (st, none, sp) => mainLoop W ns dest fmt ann rest st.memo sp st.out) ∧
  (∀ {ω : Type} (W : MainWorld ω) (ns : MainNS) (dest : Dest) (fmt : String → String → Except PyExc String)
      (ann : Int) (memo : List (Int × String)) (spos : Nat) (o : ω),
    mainLoop W ns dest fmt ann [] memo spos o = (o, none)) ∧
  -- stdin
  (∀ {ω : Type} (W : MainWorld ω) (ns : MainNS) (dest : Dest) (ann : Int) (memo : List (Int × String))
      (spos : Nat) (o : ω),
    mainOne W ns dest ann "-" memo spos o =
      let r := disIOAt (fun o x => W.write o dest x) (themeAct W dest) W.stdin.2 W.stdin.1 spos
        (if ns.memo then memo else []) ns.indentlevel ann o
      (r.1, r.2, if r.2 = none then stdinNext W.stdin spos else spos)) ∧
  -- path
  (∀ {ω : Type} (W : MainWorld ω) (ns : MainNS) (dest : Dest) (ann : Int) (arg : String)
      (memo : List (Int × String)) (spos : Nat) (o : ω),
    arg ≠ "-" →
    mainOne W ns dest ann arg memo spos o =
      match W.openIn o arg with
      | (o1, .error e) => (⟨o1, if ns.memo then memo else []⟩, some e, spos)
      | (o1, .ok (data, tm)) =>
        let r := disIO (fun o x => W.write o dest x) (themeAct W dest) tm data
          (if ns.memo then memo else []) ns.indentlevel ann o1
        match W.closeIn r.1.out with
        | (o2, some e) => (⟨o2, r.1.memo⟩, some e, spos)
        | (o2, none) => (⟨o2, r.1.memo⟩, r.2, spos))

theorem mainExact_proven : MainExact := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ω W fmt ns o h
    simp only [mainIO, h]
  · intro ω W fmt ns o path h
    simp only [mainIO, h]
  · intro ω W ns dest fmt ann arg rest memo spos o
    rw [mainLoop]
    unfold mainPreamble
    rfl
  · intro ω W ns dest fmt ann memo spos o
    rfl
  · intro ω W ns dest ann memo spos o
    unfold mainOne mainDis
    simp only [if_pos]
    cases (disIOAt (fun o x => W.write o dest x) (themeAct W dest) W.stdin.2 W.stdin.1 spos
        (if ns.memo then memo else []) ns.indentlevel ann o).2 <;> rfl
  · intro ω W ns dest ann arg memo spos o h
    unfold mainOne mainDis
    simp only [if_neg h, disIOAt_zero]

/-! ## Witnesses -/

def wFiles : List (String × (Bytes × TellMode)) :=
  [("a.pkl", ([0x4e, 0x70, 0x30, 0x0a, 0x2e], .yes)), ("b.pkl", ([0x67, 0x30, 0x0a, 0x2e], .yes)),
   ("c.pkl", ([0x28, 0x4e, 0x74, 0x2e], .yes)),
   ("ff", ([0x4e, 0x2e], .raises (.named "OSError" "[Errno 29] Illegal seek")))]

/-- A world of named files and a captured stdout: `stdout` collects what is written to
`sys.stdout` (`Dest.stdout`) and `file` what is written to the `-o` file (`Dest.file`). -/
structure SW where
  stdout : String := ""
  file : String := ""

def swWorld (files : List (String × (Bytes × TellMode))) (stdin : Bytes × TellMode) (th : PTheme) :
    MainWorld SW where
  write o d x := match d with
    | .stdout => ({ o with stdout := o.stdout ++ x }, none)
    | .file => ({ o with file := o.file ++ x }, none)
  theme o _ := (o, .ok th)
  openOut o _ := (o, none)
  closeOut o := (o, none)
  openIn o p := match files.lookup p with
    | some b => (o, .ok b)
    | none => (o, .error (.named "FileNotFoundError" s!"[Errno 2] No such file or directory: '{p}'"))
  closeIn o := (o, none)
  stdin := stdin

/-- `"==> {name} <==".format(name=n)`, the default preamble; any other template is
taken to have no field. -/
def dfltFmt (p n : String) : Except PyExc String :=
  if p = "==> {name} <==" then .ok ("==> " ++ n ++ " <==") else .ok p

/-- `sys.stdin.buffer` over a pipe holding `b'N.'`: its `tell` raises. -/
def wPipe : Bytes × TellMode := ([0x4e, 0x2e], .raises (.named "OSError" "[Errno 29] Illegal seek"))

/-- `sys.stdin.buffer` redirected from a file holding `b'N.]p0\n.'`. -/
def wStdinFile : Bytes × TellMode := ([0x4e, 0x2e, 0x5d, 0x70, 0x30, 0x0a, 0x2e], .yes)

def wNS (files : List String) : MainNS :=
  { pickle_file := files, output := none, memo := false, indentlevel := 4, annotate := false,
    preamble := "==> {name} <==" }

def wRunIn (stdin : Bytes × TellMode) (ns : MainNS) : String × String × Option PyExc :=
  let r := mainIO (swWorld wFiles stdin PTheme.none) dfltFmt ns {}
  (r.1.stdout, r.1.file, r.2)

def wRun (ns : MainNS) : String × String × Option PyExc := wRunIn wPipe ns

/-- `_main` run on 3.15.2 in a directory holding `a.pkl` (`b'Np0\n.'`), `b.pkl`
(`b'g0\n.'`), `c.pkl` (`b'(Nt.'`) and a FIFO `ff` fed `b'N.'`, stdout captured, and
`python -m pickletools` with `b'N.'` piped on stdin or with stdin redirected from a file
holding `b'N.]p0\n.'`. -/
def MainWitness : Prop :=
  wRun { wNS ["a.pkl", "b.pkl"] with memo := true } = ("==> a.pkl <==\n    0: N    NONE\n    1: p    PUT        0\n    4: .    STOP\nhighest protocol among opcodes = 0\n==> b.pkl <==\n    0: g    GET        0\n    3: .    STOP\nhighest protocol among opcodes = 0\n", "", none) ∧
  wRun (wNS ["a.pkl", "b.pkl"]) =
    ("==> a.pkl <==\n    0: N    NONE\n    1: p    PUT        0\n    4: .    STOP\nhighest protocol among opcodes = 0\n==> b.pkl <==\n    0: g    GET        0\n", "", some (.valueError "memo key 0 has never been stored into")) ∧
  wRun { wNS ["c.pkl"] with annotate := true, indentlevel := 0 } = ("    0: (    MARK                      Push markobject onto the stack.\n    1: N    NONE                      Push None on the stack.\n    2: t    TUPLE      (MARK at 0)    Build a tuple out of the topmost stack slice, after markobject.\n    3: .    STOP                      Stop the unpickling machine.\nhighest protocol among opcodes = 0\n", "", none) ∧
  wRun (wNS ["nope.pkl"]) =
    ("", "", some (.named "FileNotFoundError" "[Errno 2] No such file or directory: 'nope.pkl'")) ∧
  wRun { wNS ["a.pkl"] with output := some "out.txt" } = ("", "    0: N    NONE\n    1: p    PUT        0\n    4: .    STOP\nhighest protocol among opcodes = 0\n", none) ∧
  wRun (wNS ["-"]) = ("", "", some (.named "OSError" "[Errno 29] Illegal seek")) ∧
  wRun (wNS ["-", "a.pkl"]) = ("==> <stdin> <==\n", "", some (.named "OSError" "[Errno 29] Illegal seek")) ∧
  wRun (wNS ["ff"]) = ("", "", some (.named "OSError" "[Errno 29] Illegal seek")) ∧
  wRunIn wStdinFile (wNS ["-", "-"]) = ("==> <stdin> <==\n    0: N    NONE\n    1: .    STOP\nhighest protocol among opcodes = 0\n==> <stdin> <==\n    2: ]    EMPTY_LIST\n    3: p    PUT        0\n    6: .    STOP\nhighest protocol among opcodes = 1\n", "", none) ∧
  wRunIn wStdinFile (wNS ["-", "-", "-"]) = ("==> <stdin> <==\n    0: N    NONE\n    1: .    STOP\nhighest protocol among opcodes = 0\n==> <stdin> <==\n    2: ]    EMPTY_LIST\n    3: p    PUT        0\n    6: .    STOP\nhighest protocol among opcodes = 1\n==> <stdin> <==\n", "", some (.valueError "pickle exhausted before seeing STOP")) ∧
  wRunIn wStdinFile { wNS ["-", "a.pkl", "-"] with memo := true } = ("==> <stdin> <==\n    0: N    NONE\n    1: .    STOP\nhighest protocol among opcodes = 0\n==> a.pkl <==\n    0: N    NONE\n    1: p    PUT        0\n    4: .    STOP\nhighest protocol among opcodes = 0\n==> <stdin> <==\n    2: ]    EMPTY_LIST\n    3: p    PUT        0\n    6: .    STOP\nhighest protocol among opcodes = 1\n", "", none)

theorem mainWitness_proven : MainWitness := by
  unfold MainWitness
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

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
