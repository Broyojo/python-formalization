import PyLean.CoreLibs.SubprocMod.Flags

/-! What these functions of Lib/subprocess.py return, raise, change and call, for every outside -/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PyLean.CoreLibs.SubprocMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.TextLibs.Lg (orV onAll)
open PyLean.TextLibs.Op (over Over)
open PyLean.CoreLibs.EmailMod
open PyLean.CoreLibs.Cli (raise tryX finallyX Tries tries_congr cs)

section
variable {U O : Type} (W : World U O)

/-- `close()`; a BrokenPipeError is ignored. -/
def QuietCloseIs (h : O → U → Prop) (stdin : O) (s : U) (k : Unit → U → Prop) : Prop :=
  let h := fun (e : O) (s : U) => (
    if W.isExc "BrokenPipeError" e = true then
      gives ()
    else h e s : Prop)
  then! W.call "_.close()" [stdin]; gives ()
theorem quietClose_is {h : O → U → Prop} {stdin : O} {s : U} {k : Unit → U → Prop} : Tries (quietClose W stdin s) k h ↔ QuietCloseIs W h stdin s k := by
  part_p quietClose QuietCloseIs []
/-- A part of the input, at most `_PIPE_BUF` long and from the offset on, is written to `key.fd`, and what `os.write` gives is added to the offset. After a BrokenPipeError the offset stays, `key.fd` is unregistered and `stdin` closed, where a BrokenPipeError is ignored; the same without one when the offset has reached the length of the input. -/
def FeedIs (h : O → U → Prop) (selector : O) (stdin : O) (view : O) (off : O) (key : O) (s : U) (k : O → U → Prop) : Prop :=
  after e := W.call "_ + _" [off, (W.glob "_PIPE_BUF")]; after c := W.call "_[_:_]" [view, off, e]; let k := fun r (s : U) => (
    if r.2 = false then
      gives r.1
    else
    after n := W.num "len(_)" [view]; after b := W.test "_ >= _" [r.1, (W.int n)]; if b = false then
      gives r.1
    else
    after d := W.attr "fd" key; then! W.call "_.unregister(_)" [selector, d]; QuietCloseIs W h stdin s fun _ s =>
    gives r.1 : Prop)
  let h := fun (e : O) (s : U) => (
    if W.isExc "BrokenPipeError" e = true then
      after d := W.attr "fd" key; then! W.call "_.unregister(_)" [selector, d]; QuietCloseIs W h stdin s fun _ s =>
      gives (off, false)
    else h e s : Prop)
  after d := W.attr "fd" key; after n := W.call "os.write(_, _)" [d, c]; after o := W.call "_ += _" [off, n]; gives (o, true)
theorem feed_is {h : O → U → Prop} {selector : O} {stdin : O} {view : O} {off : O} {key : O} {s : U} {k : O → U → Prop} : Tries (feed W selector stdin view off key s) k h ↔ FeedIs W h selector stdin view off key s k := by
  part_p feed FeedIs [quietClose_is]
/-- If `key.fileobj` is in the buffers, at most 32768 bytes are read from `key.fd`. Data are appended to its buffer; at the end of the file it is unregistered, and if `close_on_eof` is true closed, where an OSError is ignored. -/
def DrainIs (h : O → U → Prop) (selector : O) (bufs : O) (eof : O) (key : O) (s : U) (k : Unit → U → Prop) : Prop :=
  after o := W.attr "fileobj" key; after b := W.test "_ in _" [o, bufs]; if b = false then
    gives ()
  else
  after d := W.attr "fd" key; after x := W.call "os.read(_, _)" [d, (W.int 32768)]; after b := W.truth x; if b = true then
    after o := W.attr "fileobj" key; after l := W.call "_[_]" [bufs, o]; then! W.call "_.append(_)" [l, x]; gives ()
  else
  after o := W.attr "fileobj" key; then! W.call "_.unregister(_)" [selector, o]; after b := W.truth eof; if b = false then
    gives ()
  else
  let h := fun (e : O) (s : U) => (
    if W.isExc "OSError" e = true then
      gives ()
    else h e s : Prop)
  after o := W.attr "fileobj" key; then! W.call "_.close()" [o]; gives ()
theorem drain_is {h : O → U → Prop} {selector : O} {bufs : O} {eof : O} {key : O} {s : U} {k : Unit → U → Prop} : Tries (drain W selector bufs eof key s) k h ↔ DrainIs W h selector bufs eof key s k := by
  part_p drain DrainIs []
/-- Is there an end time, and is the clock behind it now? -/
def LateIs (h : O → U → Prop) (endtime : O) (s : U) (k : Bool → U → Prop) : Prop :=
  if W.isNone endtime = true then
    gives false
  else
  after t := W.call "_time()" []; Go h (W.test "_ > _" [t, endtime]) s k
theorem late_is {h : O → U → Prop} {endtime : O} {s : U} {k : Bool → U → Prop} : Tries (late W endtime s) k h ↔ LateIs W h endtime s k := by
  part_p late LateIs []
/-- Is it not None, and then 0 or less? -/
def SpentIs (h : O → U → Prop) (rem : O) (s : U) (k : Bool → U → Prop) : Prop :=
  if W.isNone rem = true then
    gives false
  else
  Go h (W.test "_ <= _" [rem, (W.int 0)]) s k
theorem spent_is {h : O → U → Prop} {rem : O} {s : U} {k : Bool → U → Prop} : Tries (spent W rem s) k h ↔ SpentIs W h rem s k := by
  part_p spent SpentIs []
/-- `fileno()` of `stdin` if that is true, else None. As long as `selector.get_map()` is true: `_deadline_remaining(endtime)`; if that is not None and at most 0, the result is the offset and False. `select` of what remains; if there is an end time and the clock is behind it then, the same, and nothing of what is ready is read. Then each item that is ready, in order, unpacked into two, the key and the events: if `key.fd` is the number of `stdin`, a part of the input is written, else the file is read, if it is in the buffers. When the map is false, the result is the offset and True. -/
def CommunicateIoIs (n : Nat) (a : O × O × O × O × O × O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let selector := a.1; let stdin := a.2.1; let view := a.2.2.1; let off := a.2.2.2.1; let bufs := a.2.2.2.2.1; let endtime := a.2.2.2.2.2.1; let eof := a.2.2.2.2.2.2.getD (W.bool false)
  let k := fun f (s : U) => (
    While W h (fun off s k =>
      after m := W.call "_.get_map()" [selector]; after b := W.truth m; if b = false then
        gives (.inr (off, true))
      else
      after rem := W.call "_deadline_remaining(_)" [endtime]; SpentIs W h rem s fun b s =>
      if b = true then
        gives (.inr (off, false))
      else
      after l := W.call "_.select(_)" [selector, rem]; LateIs W h endtime s fun b s =>
      if b = true then
        gives (.inr (off, false))
      else
      Over W h n l off (fun off x s k =>
        after p := W.pair x; after d := W.attr "fd" p.1; after b := W.test "_ == _" [d, f]; if b = true then
          FeedIs W h selector stdin view off p.1 s k
        else
        DrainIs W h selector bufs eof p.1 s fun _ s =>
        gives off) s fun off s =>
      gives (.inl off)) n off s fun r s =>
    gives (W.tup [r.1, W.bool r.2]) : Prop)
  after b := W.truth stdin; if b = true then
    Go h (W.call "_.fileno()" [stdin]) s k
  else
  gives W.none
theorem communicateIo_only (n : Nat) : Only (fun a s R => CommunicateIoIs W n a s (Ret R) (Err R)) (communicateIo W n) := by same_p communicateIo CommunicateIoIs [spent_is, late_is, feed_is, drain_is]
/-- No argument if `sys.flags.optimize` is not over 0, else one: `-` and as many `O`. -/
def OptimArgsIs (a : Unit) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after v := W.call "sys.flags.optimize" []; after b := W.test "_ > _" [v, (W.int 0)]; if b = false then
    gives (W.lst [])
  else
  after o := W.call "_ * _" [(W.s "O"), v]; after a := W.call "_ + _" [(W.s "-"), o]; gives (W.lst [a])
theorem optimArgs_only : Only (fun a s R => OptimArgsIs W a s (Ret R) (Err R)) (optimArgs W) := by same_p optimArgs OptimArgsIs []
/-- For each of the flags `debug`, `dont_write_bytecode`, `no_site`, `verbose`, `bytes_warning` and `quiet`, in this order, that is over 0: `-` and its letter as often as the number says -/
def CountedIs (h : O → U → Prop) (args : O) (s : U) (k : Unit → U → Prop) : Prop :=
  Each (fun u p s k =>
    after v := W.call "getattr(_, _)" [(W.glob "sys.flags"), (W.s p.1)]; after b := W.test "_ > _" [v, (W.int 0)]; if b = false then
      gives ()
    else
    after o := W.call "_ * _" [(W.s p.2), v]; after a := W.call "_ + _" [(W.s "-"), o]; then! W.call "_.append(_)" [args, a];
    gives ()) [("debug", "d"), ("dont_write_bytecode", "B"), ("no_site", "S"), ("verbose", "v"), ("bytes_warning", "b"), ("quiet", "q")] () s fun u s =>
  gives ()
theorem counted_is {h : O → U → Prop} {args : O} {s : U} {k : Unit → U → Prop} : Tries (counted W args s) k h ↔ CountedIs W h args s k := by
  part_p counted CountedIs []
/-- `-I` if `isolated` is true; else `-E`, `-s` and `-P`, each if `ignore_environment`, `no_user_site` or `safe_path` is true. -/
def IsolationIs (h : O → U → Prop) (args : O) (s : U) (k : Unit → U → Prop) : Prop :=
  after v := W.call "sys.flags.isolated" []; after b := W.truth v; if b = true then
    then! W.call "_.append(_)" [args, (W.s "-I")]; gives ()
  else
  Each (fun u p s k =>
    after v := W.call p.1 []; after b := W.truth v; if b = false then
      gives ()
    else
    then! W.call "_.append(_)" [args, (W.s p.2)]; gives ()) [("sys.flags.ignore_environment", "-E"), ("sys.flags.no_user_site", "-s"), ("sys.flags.safe_path", "-P")] () s fun u s =>
  gives ()
theorem isolation_is {h : O → U → Prop} {args : O} {s : U} {k : Unit → U → Prop} : Tries (isolation W args s) k h ↔ IsolationIs W h args s k := by
  part_p isolation IsolationIs []
/-- From the copy of the warning options go `error::BytesWarning` if `bytes_warning` is over 1, else `default::BytesWarning` if it is true, and `default` in the development mode; `remove` raises if it is not there. Each that is left is given with `-W` in front. -/
def WarnArgsIs (h : O → U → Prop) (args : O) (w : O) (bw : O) (dev : O) (s : U) (k : Unit → U → Prop) : Prop :=
  after b := W.test "_ > _" [bw, (W.int 1)]; let k := fun u (s : U) => (
    after b := W.truth dev; let k := fun u (s : U) => (
      gives () : Prop)
    if b = false then
      gives ()
    else
    then! W.call "_.remove(_)" [w, (W.s "default")]; gives () : Prop)
  if b = true then
    then! W.call "_.remove(_)" [w, (W.s "error::BytesWarning")]; gives ()
  else
  after b := W.truth bw; if b = false then
    gives ()
  else
  then! W.call "_.remove(_)" [w, (W.s "default::BytesWarning")]; gives ()
theorem warnArgs_is {h : O → U → Prop} {args : O} {w : O} {bw : O} {dev : O} {s : U} {k : Unit → U → Prop} : Tries (warnArgs W args w bw dev s) k h ↔ WarnArgsIs W h args w bw dev s k := by
  part_p warnArgs WarnArgsIs []
/-- The list that `_optim_args_from_interpreter_flags` gives, which is taken as any object, with these appended: the flags that count; `-I` or the three it stands for; the warning options without those that the flags `bytes_warning` and `dev_mode` have made; `-X dev` in the development mode; and for each of the sorted `-X` options but `dev`, `-X` and its name, with `=` and the text of its value unless that is True. -/
def InterpreterArgsIs (n : Nat) (a : Unit) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after args := W.call "_optim_args_from_interpreter_flags()" []; CountedIs W h args s fun _ s =>
  IsolationIs W h args s fun _ s =>
  after w := W.call "sys.warnoptions" []; after w := W.call "_[:]" [w]; after d := W.call "{}" []; after x := W.call "getattr(_, '_xoptions', _)" [(W.glob "sys"), d];
  after bw := W.call "sys.flags.bytes_warning" []; after dev := W.call "sys.flags.dev_mode" []; WarnArgsIs W h args w bw dev s fun _ s =>
  Over W h n w () (fun u o s k =>
    after a := W.call "_ + _" [(W.s "-W"), o]; then! W.call "_.append(_)" [args, a]; gives ()) s fun u s =>
  after b := W.truth dev; let k := fun u (s : U) => (
    after l := W.call "sorted(_)" [x]; Over W h n l () (fun u o s k =>
      after b := W.test "_ == _" [o, (W.s "dev")]; if b = true then
        gives ()
      else
      after v := W.call "_[_]" [x, o]; let k := fun a (s : U) => (
        then! W.call "_.extend(_)" [args, (W.tup [(W.s "-X"), a])]; gives () : Prop)
      if W.same v (W.bool true) = true then
        gives o
      else
      after t := W.text o; after q := W.text v; gives (W.str (t ++ cs "=" ++ q))) s fun u s =>
    gives args : Prop)
  if b = false then
    gives ()
  else
  then! W.call "_.extend(_)" [args, (W.tup [(W.s "-X"), (W.s "dev")])]; gives ()
theorem interpreterArgs_only (n : Nat) : Only (fun a s R => InterpreterArgsIs W n a s (Ret R) (Err R)) (interpreterArgs W n) := by same_p interpreterArgs InterpreterArgsIs [counted_is, isolation_is, warnArgs_is]
/-- If `sys.flags.warn_default_encoding` is true, an EncodingWarning `'encoding' argument not specified.` with a stack level: 2 and one more for each frame below the first that has the same file name, up to the first that has another or to the end. Then `utf-8` if `sys.flags.utf8_mode` is true, else `locale.getencoding()`. -/
def TextEncodingIs (n : Nat) (a : Unit) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after v := W.call "sys.flags.warn_default_encoding" []; after b := W.truth v; let k := fun u (s : U) => (
    after v := W.call "sys.flags.utf8_mode" []; after b := W.truth v; if b = true then
      gives (W.s "utf-8")
    else
    Go h (W.call "locale.getencoding()" []) s k : Prop)
  if b = false then
    gives ()
  else
  after f := W.call "sys._getframe()" []; after c := W.attr "f_code" f; after name := W.attr "co_filename" c; While W h (fun st s k =>
    after f := W.attr "f_back" st.1; after b := W.truth f; if b = false then
      gives (.inr st.2)
    else
    after c := W.attr "f_code" f; after m := W.attr "co_filename" c; after b := W.test "_ != _" [m, name]; if b = true then
      gives (.inr st.2)
    else
    gives (.inl (f, st.2 + 1))) n (f, (2 : Int)) s fun l s =>
  then! W.call "warnings.warn(_, _, _)" [(W.s "'encoding' argument not specified."), (W.glob "EncodingWarning"), (W.int l)]; gives ()
theorem textEncoding_only (n : Nat) : Only (fun a s R => TextEncodingIs W n a s (Ret R) (Err R)) (textEncoding W n) := by same_p textEncoding TextEncodingIs []
/-- The items of the sequence are asked for one after the other, and `os.fsdecode` of each, which gives a text or raises, is written before the next is asked for. What is written for a text, `cmdArg`, is stated in Cmd.lean: a blank if something is there already; a quotation mark in front and at the end if the text is empty or has a blank or a tab; `\"` for a quotation mark, with the backslashes right before it doubled, and with those at the end doubled if a quotation mark follows. -/
def ListToCmdlineIs (n : Nat) (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let seq := a
  Over W h n seq [] (fun r x s k =>
    after x := W.call "os.fsdecode(_)" [x]; after t := W.text x; gives (cmdArg r t)) s fun l s =>
  gives (W.str l)
theorem listToCmdline_only (n : Nat) : Only (fun a s R => ListToCmdlineIs W n a s (Ret R) (Err R)) (listToCmdline W n) := by same_p listToCmdline ListToCmdlineIs []
/-- Is it equal to the first text, or else to the second? -/
def OneOf2Is (h : O → U → Prop) (x : O) (a : String) (b : String) (s : U) (k : Bool → U → Prop) : Prop :=
  after c := W.test "_ == _" [x, (W.s a)]; if c = true then
    gives true
  else
  Go h (W.test "_ == _" [x, (W.s b)]) s k
theorem oneOf2_is {h : O → U → Prop} {x : O} {a : String} {b : String} {s : U} {k : Bool → U → Prop} : Tries (oneOf2 W x a b s) k h ↔ OneOf2Is W h x a b s k := by
  part_p oneOf2 OneOf2Is []
/-- `os.confstr('CS_GNU_LIBC_VERSION')` is split once at white space. If there are not two parts, a ValueError. The second is split at the dots, and each piece made an int. Then: is `sys.platform` equal to `linux`, the first part to `glibc`, and the tuple of the ints at least `(2, 24)`? The comparison of the tuples is one step. -/
def GoodLibcIs (n : Nat) (h : O → U → Prop) (_u : Unit) (s : U) (k : Bool → U → Prop) : Prop :=
  after v := W.call "os.confstr(_)" [(W.s "CS_GNU_LIBC_VERSION")]; after p := W.call "_.split(maxsplit=_)" [v, (W.int 1)]; after z := W.num "len(_)" [p]; if ¬ z = 2 then
    h (W.exc "ValueError" []) s
  else
  after c := W.call "_[_]" [p, (W.int 0)]; after q := W.call "_[_]" [p, (W.int 1)]; after q := W.call "_.split(_)" [q, (W.s ".")]; Over W h n q [] (fun l x s k =>
    after i := W.call "int(_)" [x]; gives (l ++ [i])) s fun l s =>
  after s1 := W.call "sys.platform" []; after b := W.test "_ == _" [s1, (W.s "linux")]; if b = false then
    gives false
  else
  after b := W.test "_ == _" [c, (W.s "glibc")]; if b = false then
    gives false
  else
  Go h (W.test "_ >= _" [(W.tup l), (W.tup [(W.int 2), (W.int 24)])]) s k
theorem goodLibc_is {n : Nat} {h : O → U → Prop} {_u : Unit} {s : U} {k : Bool → U → Prop} : Tries (goodLibc W n _u s) k h ↔ GoodLibcIs W n h _u s k := by
  part_p goodLibc GoodLibcIs []
/-- On POSIX: False if `os` has no `posix_spawn`. If the environment variable `_PYTHON_SUBPROCESS_USE_POSIX_SPAWN` is `0` or `1`, the truth of its int. True if `sys.platform` is `darwin` or `sunos5`. Else True for Linux with glibc 2.24 or later, by `os.confstr`; an AttributeError, a ValueError or an OSError of this last test is taken for no. -/
def UsePosixSpawnIs (n : Nat) (a : Unit) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after b := W.test "hasattr(_, 'posix_spawn')" [(W.glob "os")]; if b = false then
    gives (W.bool false)
  else
  after v := W.call "os.environ.get(_)" [(W.s "_PYTHON_SUBPROCESS_USE_POSIX_SPAWN")]; OneOf2Is W h v ("0") ("1") s fun b s =>
  if b = true then
    after i := W.call "int(_)" [v]; after b := W.truth i; gives (W.bool b)
  else
  after p := W.call "sys.platform" []; OneOf2Is W h p ("darwin") ("sunos5") s fun b s =>
  if b = true then
    gives (W.bool true)
  else
  let k := fun r (s : U) => (
    gives (W.bool r) : Prop)
  let h := fun (e : O) (s : U) => (
    if ["AttributeError", "ValueError", "OSError"].any (W.isExc · e) = true then
      gives false
    else h e s : Prop)
  GoodLibcIs W n h () s k
theorem usePosixSpawn_only (n : Nat) : Only (fun a s R => UsePosixSpawnIs W n a s (Ret R) (Err R)) (usePosixSpawn W n) := by same_p usePosixSpawn UsePosixSpawnIs [oneOf2_is, goodLibc_is]
/-- Is `errno` of the exception EMFILE or ENFILE? -/
def TableFullIs (h : O → U → Prop) (e : O) (s : U) (k : Bool → U → Prop) : Prop :=
  after x := W.attr "errno" e; Go h (W.test "_ in {errno.EMFILE, errno.ENFILE}" [x]) s k
theorem tableFull_is {h : O → U → Prop} {e : O} {s : U} {k : Bool → U → Prop} : Tries (tableFull W e s) k h ↔ TableFullIs W h e s k := by
  part_p tableFull TableFullIs []
/-- False if `os` has no `pidfd_open`. It is called for the own process and 0. After an OSError, True if its `errno` is EMFILE or ENFILE, else False. What it gives is closed, outside of the `try`, and the result is True. -/
def CanPidfdIs (a : Unit) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after b := W.test "hasattr(_, 'pidfd_open')" [(W.glob "os")]; if b = false then
    gives (W.bool false)
  else
  let k := fun r (s : U) => (
    if r.1.isNone = true then
      gives (W.bool r.2)
    else
    then! W.call "os.close(_)" [(r.1.getD W.none)]; gives (W.bool true) : Prop)
  let h := fun (e : O) (s : U) => (
    if W.isExc "OSError" e = true then
      TableFullIs W h e s fun b s =>
      gives (none, b)
    else h e s : Prop)
  after p := W.call "os.getpid()" []; after f := W.call "os.pidfd_open(_, _)" [p, (W.int 0)]; gives (some f, false)
theorem canPidfd_only : Only (fun a s R => CanPidfdIs W a s (Ret R) (Err R)) (canPidfd W) := by same_p canPidfd CanPidfdIs [tableFull_is]
/-- An event for the end of the own process is made and given to `control`; True. -/
def AskKqueueIs (h : O → U → Prop) (kq : O) (s : U) (k : Bool → U → Prop) : Prop :=
  after p := W.call "os.getpid()" []; after f := W.call "_ | _" [(W.glob "select.KQ_EV_ADD"), (W.glob "select.KQ_EV_ONESHOT")];
  after e := W.call "select.kevent(_, filter=_, flags=_, fflags=_)" [p, (W.glob "select.KQ_FILTER_PROC"), f, (W.glob "select.KQ_NOTE_EXIT")];
  then! W.call "_.control(_, _, _)" [kq, (W.lst [e]), (W.int 1), (W.int 0)]; gives true
theorem askKqueue_is {h : O → U → Prop} {kq : O} {s : U} {k : Bool → U → Prop} : Tries (askKqueue W kq s) k h ↔ AskKqueueIs W h kq s k := by
  part_p askKqueue AskKqueueIs []
/-- False if one of `kqueue`, `KQ_EV_ADD`, `KQ_EV_ONESHOT`, `KQ_FILTER_PROC` and `KQ_NOTE_EXIT` is missing in `select`; they are looked for in this order up to the first that is missing. A queue is made and asked about the own process. After an OSError, True if its `errno` is EMFILE or ENFILE, else False. If there is a queue it is closed in each case, after `errno` has been looked at; else True. -/
def CanKqueueIs (a : Unit) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  EachE (fun u x s k =>
    after b := W.test "hasattr(_, _)" [(W.glob "select"), (W.s x)]; if b = true then
      gives (.inl ())
    else
    gives (.inr false)) (fun _ => true) ["kqueue", "KQ_EV_ADD", "KQ_EV_ONESHOT", "KQ_FILTER_PROC", "KQ_NOTE_EXIT"] () s fun b s =>
  if b = false then
    gives (W.bool false)
  else
  let k := fun z (s : U) => (
    if z.1.isNone = true then
      gives (W.bool z.2)
    else
    let k0 := k
    let h0 := h
    let k := fun v (s : U) => (let k := fun (_ : Unit) (s : U) => k0 v s
      if W.isNone (z.1.getD W.none) = true then
        gives ()
      else
      then! W.call "_.close()" [(z.1.getD W.none)]; gives () : Prop)
    let h := fun (e : O) (s : U) => (let k := fun (_ : Unit) (s : U) => h0 e s
      if W.isNone (z.1.getD W.none) = true then
        gives ()
      else
      then! W.call "_.close()" [(z.1.getD W.none)]; gives () : Prop)
    let h := fun (e : O) (s : U) => (
      if W.isExc "OSError" e = true then
        TableFullIs W h e s fun b s =>
        gives (W.bool b)
      else h e s : Prop)
    AskKqueueIs W h (z.1.getD W.none) s fun b s =>
    gives (W.bool b) : Prop)
  let h := fun (e : O) (s : U) => (
    if W.isExc "OSError" e = true then
      TableFullIs W h e s fun b s =>
      gives (none, b)
    else h e s : Prop)
  after q := W.call "select.kqueue()" []; gives (some q, false)
theorem canKqueue_only : Only (fun a s R => CanKqueueIs W a s (Ret R) (Err R)) (canKqueue W) := by same_p canKqueue CanKqueueIs [tableFull_is, askKqueue_is]
end
end PyLean.CoreLibs.SubprocMod
