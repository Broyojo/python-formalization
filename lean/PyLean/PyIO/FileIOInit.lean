import PyLean.PyIO.FileIORead

/-!
`FileIO.__init__` (`Lib/_pyio.py:1511-1641`) and `FileIO.read` (:1685-1705), end to end.
-/

namespace PyLean.PyIO.FIO

open PyLean

set_option linter.unusedSimpArgs false

/-- `read(size)`, for every state, size, `os.read` and `os.readinto` answers: closed
raises the closed `ValueError`, then not readable `UnsupportedOperation('File not open
for reading')`, with no call; `None` or a negative `int` is `readall()` (`ReadallSpec`);
another object is compared with 0 (`size < 0`; its exception propagates, a true answer
is `readall()`); otherwise one `os.read(fd, size)` with `size` as given, whose bytes are
answered, a `BlockingIOError` becomes `None`, and any other exception propagates. -/
def ReadSpec : Prop := ∀ (env : Env) (s : FS) (size : SizeArg) (ans : List (R (List Nat))),
  read env s size ans =
    if s.closed then ([], .error ⟨"ValueError", "I/O operation on closed file.", .other⟩)
    else if ¬ s.readable then
      ([], .error ⟨"UnsupportedOperation", "File not open for reading", .os none⟩)
    else match size with
      | .none => readall env s ans
      | .int n => if n < 0 then readall env s ans
          else ([.read s.fd (.int n)], noneOnBlocking (env.read s.fd (.int n)))
      | .obj r lt => match lt with
        | .error e => ([], .error e)
        | .ok true => readall env s ans
        | .ok false => ([.read s.fd (.obj r)], noneOnBlocking (env.read s.fd (.obj r)))

theorem readSpec_proven : ReadSpec := by
  intro env s size ans
  unfold read checkClosed checkReadable closedErr vErr unsupErr
  cases s.closed
  · cases s.readable
    · rfl
    · simp only [Bool.false_eq_true, ite_false, Bool.not_true, not_true_eq_false]
      cases size with
      | none => rfl
      | int n =>
        by_cases h : n < 0
        · simp [h]
        · simp [h, catchBlocking_eq]
      | obj r lt =>
        cases lt with
        | error e => rfl
        | ok b => cases b <;> simp [Except.map, catchBlocking_eq]
  · rfl

/-! ## `__init__` -/

/-- The first rule that fails. -/
def firstErr : List (Bool × OErr) → Option OErr
  | [] => none
  | (c, e) :: t => if c then some e else firstErr t

/-- The mode rules of :1552-1558, in order: not a `str`; a character outside `xrwab+`;
not exactly one of `r`/`w`/`a`/`x` (counted with repeats), or more than one `+`. -/
def modeRules : ModeArg → List (Bool × OErr)
  | .other m => [(true, ⟨"TypeError", s!"invalid mode: {m}", .other⟩)]
  | .str m =>
    let cs := m.toList
    [(!cs.all (fun c => ['x', 'r', 'w', 'a', 'b', '+'].contains c),
        ⟨"ValueError", s!"invalid mode: {m}", .other⟩),
     ((cs.filter (fun c => ['r', 'w', 'a', 'x'].contains c)).length != 1 ||
        (cs.filter (· == '+')).length > 1,
        ⟨"ValueError", "Must have exactly one of create/read/write/append mode and at most one plus",
          .other⟩)]

/-- The argument rules of :1546-1558 that follow the `bool` warning, in order: a negative
`int` descriptor, then `modeRules`. -/
def initRules (file : FArg) (mode : ModeArg) : List (Bool × OErr) :=
  (match file with | .int v _ => decide (v < 0) | _ => false,
    ⟨"ValueError", "negative file descriptor", .other⟩) :: modeRules mode

/-- The attributes the mode sets (only ever to `True`: a second `__init__` keeps the
first one's) and the `os.open` flags, Linux values: the one letter of `x`/`r`/`w`/`a`
selects `x` created and writable, `O_EXCL|O_CREAT` (192); `r` readable, 0; `w` writable
and truncating, `O_CREAT|O_TRUNC` (576); `a` writable and appending, `O_APPEND|O_CREAT`
(1088); `+` makes it readable and writable; then `O_RDWR` (2) when the object is now
readable and writable, `O_RDONLY` (0) when only readable, `O_WRONLY` (1) otherwise, and
`O_CLOEXEC` (524288). -/
def modeAttrs (cs : List Char) (s : FS) : FS × Nat :=
  let (s, f) : FS × Nat :=
    if cs.contains 'x' then ({ s with created := true, writable := true }, 192)
    else if cs.contains 'r' then ({ s with readable := true }, 0)
    else if cs.contains 'w' then ({ s with writable := true, truncate := true }, 576)
    else ({ s with writable := true, appending := true }, 1088)
  let s := if cs.contains '+' then { s with readable := true, writable := true } else s
  (s, f ||| (if s.readable && s.writable then 2 else if s.readable then 0 else 1) ||| 524288)

theorem one_letter (cs : List Char)
    (h : (cs.filter (fun c => ['r', 'w', 'a', 'x'].contains c)).length = 1) :
    cs.contains 'x' = true ∨ cs.contains 'r' = true ∨ cs.contains 'w' = true ∨
      cs.contains 'a' = true := by
  apply Classical.byContradiction
  intro hn
  simp only [not_or, Bool.not_eq_true] at hn
  have : cs.filter (fun c => ['r', 'w', 'a', 'x'].contains c) = [] := by
    rw [List.filter_eq_nil_iff]
    intro c hc hp
    simp only [List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true,
      beq_iff_eq] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · have := List.contains_iff_mem.mpr hc; simp_all
    · have := List.contains_iff_mem.mpr hc; simp_all
    · have := List.contains_iff_mem.mpr hc; simp_all
    · have := List.contains_iff_mem.mpr hc; simp_all
  rw [this] at h
  simp at h

theorem initMode_eq (s : FS) (mode : ModeArg) :
    initMode s mode = match firstErr (modeRules mode) with
      | some e => .error e
      | none => .ok (modeAttrs (match mode with | .str m => m | .other m => m).toList s) := by
  cases mode with
  | other m => rfl
  | str m =>
    simp only [initMode, modeRules, firstErr, vErr]
    by_cases h1 : (!m.toList.all (fun c => ['x', 'r', 'w', 'a', 'b', '+'].contains c)) = true
    · simp only [h1, ite_true]
    · simp only [h1, Bool.false_eq_true, ite_false]
      by_cases h2 : ((m.toList.filter (fun c => ['r', 'w', 'a', 'x'].contains c)).length != 1 ||
          (m.toList.filter (· == '+')).length > 1) = true
      · simp only [h2, ite_true]
      · simp only [h2, Bool.false_eq_true, ite_false]
        have hc : (m.toList.filter (fun c => ['r', 'w', 'a', 'x'].contains c)).length = 1 := by
          simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, not_or] at h2
          exact Classical.not_not.mp h2.1
        have hl := one_letter _ hc
        have f1 : oEXCL ||| oCREAT = 192 := by decide
        have f2 : oCREAT ||| oTRUNC = 576 := by decide
        have f3 : oAPPEND ||| oCREAT = 1088 := by decide
        simp only [modeAttrs, f1, f2, f3, oRDWR, oRDONLY, oWRONLY, oCLOEXEC]
        rcases hl with hx | hr | hw | ha
        · simp only [hx, ite_true]
        · by_cases hx : m.toList.contains 'x' = true
          · simp only [hx, ite_true]
          · simp only [hx, hr, Bool.false_eq_true, ite_false, ite_true]
        · by_cases hx : m.toList.contains 'x' = true
          · simp only [hx, ite_true]
          · by_cases hr : m.toList.contains 'r' = true
            · simp only [hx, hr, Bool.false_eq_true, ite_false, ite_true]
            · simp only [hx, hr, hw, Bool.false_eq_true, ite_false, ite_true]
        · by_cases hx : m.toList.contains 'x' = true
          · simp only [hx, ite_true]
          · by_cases hr : m.toList.contains 'r' = true
            · simp only [hx, hr, Bool.false_eq_true, ite_false, ite_true]
            · by_cases hw : m.toList.contains 'w' = true
              · simp only [hx, hr, hw, Bool.false_eq_true, ite_false, ite_true]
              · simp only [hx, hr, hw, ha, Bool.false_eq_true, ite_false, ite_true]

/-- The descriptor for a name (:1595-1607): a falsy `closefd` raises
`ValueError('Cannot use closefd=False with file name')`; without an opener one
`os.open(file, flags, 0o666)`; with one, `opener(file, flags)` (which may change the
object), refusing a non-`int` answer with `TypeError('expected integer from opener')` and
a negative one with `ValueError('opener returned N')`. A descriptor passed in (`fd >= 0`)
makes no call (`none`: nothing is owned). `file` is the `file` object `__init__` was given,
passed to `os.open` and to the opener as it is. -/
def openSpec (env : Env) (s3 : FS) (file : Arg) (fd : Int) (flags : Nat) (closefd : Obj)
    (opener : Bool) : FS × List Ev × R (Option Int) :=
  if fd < 0 then
    if closefd.truthy = false then
      (s3, [], .error ⟨"ValueError", "Cannot use closefd=False with file name", .other⟩)
    else if opener = false then
      (s3, [.osopen file flags 0o666], (env.osopen file flags).map some)
    else
      let o := env.opener file flags s3
      (o.1, [.opener file flags], match o.2 with
        | .error e => .error e
        | .ok .other => .error ⟨"TypeError", "expected integer from opener", .other⟩
        | .ok (.int v) => if v < 0 then .error ⟨"ValueError", s!"opener returned {v}", .other⟩
            else .ok (some v))
  else (s3, [], .ok none)

/-- The `except:` clause (:1636-1640) for the calls `l` made in the `try`: `_stat_atopen`
becomes `None`, the owned descriptor is closed once, last (its exception replaces the
first), and the exception propagates. -/
def finishSpec (env : Env) (l2 : List Ev) (s : FS) (l : List Ev) (owned : Option Int) (e : OErr) :
    FS × List Ev × R Unit :=
  let s := { s with stat := some none }
  match owned with
  | none => (s, l2 ++ l, .error e)
  | some o => (s, l2 ++ l ++ [.close o], match env.close o with
      | .error e' => .error e'
      | .ok () => .error e)

/-- After the descriptor `fd` (:1611-1641): `_closefd = closefd`, one `os.fstat(fd)` stored
as `_stat_atopen`, a directory raising `IsADirectoryError('[Errno 21] Is a directory:
<repr(file)>')`, `name = file`, and for an appending object one `os.lseek(fd, 0,
SEEK_END)`, whose `OSError` with `errno == ESPIPE` (29) is ignored and whose other
exceptions propagate; every exception goes through `finishSpec`; on success `_fd` is the
descriptor. -/
def afterSpec (env : Env) (closefd : Obj) (l2 : List Ev) (fileV : Arg) (s4 : FS) (l4 : List Ev)
    (owned : Option Int) (fd : Int) : FS × List Ev × R Unit :=
  let s5 := { s4 with closefd := closefd }
  let l5 := l4 ++ [.fstat fd]
  match env.fstat fd with
  | .error e => finishSpec env l2 s5 l5 owned e
  | .ok st =>
  let s6 := { s5 with stat := some (some st) }
  if st.isDir then
    finishSpec env l2 s6 l5 owned ⟨"IsADirectoryError", s!"[Errno 21] Is a directory: {fileV.repr}",
      .os (some 21)⟩
  else
  let s7 := { s6 with name := some fileV }
  if s7.appending then
    let l8 := l5 ++ [.lseek fd (.int 0) (.int 2)]
    match env.lseek fd (.int 0) (.int 2) with
    | .ok _ => ({ s7 with fd := fd }, l2 ++ l8, .ok ())
    | .error e => match e.kind with
      | .other => finishSpec env l2 s7 l8 owned e
      | .blocking n | .os n => if n = some 29 then ({ s7 with fd := fd }, l2 ++ l8, .ok ())
          else finishSpec env l2 s7 l8 owned e
  else ({ s7 with fd := fd }, l2 ++ l5, .ok ())

/-- From :1538 on, for the object `s1` and the calls `l1` so far: a `float` file raises
`TypeError('integer argument expected, got float')`; a `bool` file calls
`warnings.warn("bool is used as a file descriptor", RuntimeWarning, 2)` (its changes to
the object are kept, its exception propagates) and is used as its `int`; the first
failing rule of `initRules` raises with no file opened; otherwise the mode sets its
attributes and flags (`modeAttrs`), then `openSpec` and `afterSpec`. -/
def initArgsSpec (env : Env) (s1 : FS) (l1 : List Ev) (file : FArg) (mode : ModeArg)
    (closefd : Obj) (opener : Bool) : FS × List Ev × R Unit :=
  match file with
  | .float => (s1, l1, .error ⟨"TypeError", "integer argument expected, got float", .other⟩)
  | _ =>
  let wmsg := "bool is used as a file descriptor"
  let w : FS × List Ev × R Unit := match file with
    | .int _ true => ((env.warn wmsg "RuntimeWarning" 2 s1).1, l1 ++ [.warn wmsg "RuntimeWarning" 2],
        (env.warn wmsg "RuntimeWarning" 2 s1).2)
    | _ => (s1, l1, .ok ())
  match w with
  | (s2, l2, .error e) => (s2, l2, .error e)
  | (s2, l2, .ok ()) =>
  match firstErr (initRules file mode) with
  | some e => (s2, l2, .error e)
  | none =>
  let fv : Arg × Int := match file with
    | .int v _ => (.int v, v)
    | .obj r => (.obj r, -1)
    | .float => (.obj "", -1)
  let cs := (match mode with | .str m => m | .other m => m).toList
  match openSpec env (modeAttrs cs s2).1 fv.1 fv.2 (modeAttrs cs s2).2 closefd opener with
  | (s4, l4, .error e) => finishSpec env l2 s4 l4 none e
  | (s4, l4, .ok owned) => afterSpec env closefd l2 fv.1 s4 l4 owned (owned.getD fv.2)

/-- `FileIO.__init__(file, mode, closefd, opener)`, end to end, for every state (a fresh
object or one being re-initialised), argument, `os` answer and re-entrant callback: an
object holding `fd >= 0` first drops `_stat_atopen`, calls `os.close(fd)` when its
`closefd` is truthy, and sets `_fd = -1` even when that close raises (its exception then
propagates); then `initArgsSpec`: the `float` refusal, the `bool` warning, the rules of
`initRules` in order (negative descriptor, mode not a `str`, a character outside
`xrwab+`, not exactly one of `rwax` or several `+`), the attributes and Linux flags of
`modeAttrs`, the descriptor (`openSpec`: `os.open` and the opener get the very `file`
object passed in, which the log records) and the rest (`afterSpec`), every exception
after the descriptor checks closing the descriptor `os.open` or the opener returned. -/
def InitSpec : Prop := ∀ (env : Env) (s : FS) (file : FArg) (mode : ModeArg) (closefd : Obj)
    (opener : Bool),
  init env s file mode closefd opener =
    let reset := decide (0 ≤ s.fd)
    let s1 : FS := if reset then { s with stat := some none, fd := -1 } else s
    let cl := reset && s.closefd.truthy
    let l1 : List Ev := if cl then [.close s.fd] else []
    match (if cl then env.close s.fd else .ok ()) with
    | .error e => (s1, l1, .error e)
    | .ok () => initArgsSpec env s1 l1 file mode closefd opener

theorem initOpen_eq (env : Env) (s : FS) (file : Arg) (fd : Int) (flags : Nat) (closefd : Obj)
    (opener : Bool) :
    initOpen env s file fd flags closefd opener = openSpec env s file fd flags closefd opener := by
  unfold initOpen openSpec
  by_cases hfd : fd < 0
  · simp only [hfd, ite_true]
    cases hc : closefd.truthy
    · rfl
    · cases ho : opener
      · simp only [Bool.not_true, Bool.false_eq_true, ite_false, Bool.not_false, ite_true]
        cases env.osopen file flags <;> rfl
      · simp only [Bool.not_true, Bool.false_eq_true, ite_false]
        rcases env.opener file flags s with ⟨s', r⟩
        rcases r with e | a
        · rfl
        · cases a with
          | other => rfl
          | int v => by_cases hv : v < 0 <;> simp [hv, vErr]
  · simp [hfd]

theorem initAfter_eq (env : Env) (closefd : Obj) (l2 : List Ev) (fileV : Arg) (s4 : FS)
    (l4 : List Ev) (owned : Option Int) (fd : Int) :
    (match initAfter env s4 fileV fd l4 owned closefd with
      | (s, log2, owned, .error e) =>
        let s := { s with stat := some none }
        match owned with
        | none => (s, l2 ++ log2, .error e)
        | some o =>
          match env.close o with
          | .error e' => (s, l2 ++ log2 ++ [.close o], .error e')
          | .ok () => (s, l2 ++ log2 ++ [.close o], .error e)
      | (s, log2, _, .ok fd) => ({ s with fd := fd }, l2 ++ log2, .ok ())) =
    afterSpec env closefd l2 fileV s4 l4 owned fd := by
  have hfin : ∀ (s : FS) (l : List Ev) (e : OErr),
      (let s := { s with stat := some none }
       match owned with
       | none => (s, l2 ++ l, Except.error e)
       | some o =>
         match env.close o with
         | .error e' => (s, l2 ++ l ++ [Ev.close o], Except.error e')
         | .ok () => (s, l2 ++ l ++ [Ev.close o], Except.error e)) = finishSpec env l2 s l owned e := by
    intro s l e
    unfold finishSpec
    cases owned with
    | none => rfl
    | some o => cases h : env.close o <;> simp [h]
  unfold initAfter afterSpec
  cases hst : env.fstat fd with
  | error e => exact hfin _ _ e
  | ok st =>
    simp only []
    cases hd : st.isDir
    · simp only [Bool.false_eq_true, ite_false]
      cases ha : s4.appending
      · rfl
      · simp only [ite_true]
        cases hl : env.lseek fd (.int 0) (.int 2) with
        | ok p => rfl
        | error e =>
          rcases e with ⟨c, m, k⟩
          cases k with
          | other => exact hfin _ _ _
          | blocking n =>
            simp only [OErr.isOS, OErr.errno, eSPIPE, Bool.not_true, Bool.false_eq_true, ite_false]
            by_cases hn : n = some 29
            · simp [hn]
            · simp only [hn, ite_false]
              have : (n != some 29) = true := by simp [hn]
              simp only [this, ite_true]
              unfold finishSpec
              cases owned with
              | none => simp [ha]
              | some o => cases h : env.close o <;> simp [h, ha]
          | os n =>
            simp only [OErr.isOS, OErr.errno, eSPIPE, Bool.not_true, Bool.false_eq_true, ite_false]
            by_cases hn : n = some 29
            · simp [hn]
            · simp only [hn, ite_false]
              have : (n != some 29) = true := by simp [hn]
              simp only [this, ite_true]
              unfold finishSpec
              cases owned with
              | none => simp [ha]
              | some o => cases h : env.close o <;> simp [h, ha]
    · simp only [ite_true]
      unfold finishSpec
      cases owned with
      | none => simp [eISDIR]
      | some o => cases h : env.close o <;> simp [h, eISDIR]

theorem initArgs_eq (env : Env) (s1 : FS) (l1 : List Ev) (file : FArg) (mode : ModeArg)
    (closefd : Obj) (opener : Bool) :
    initArgs env s1 l1 file mode closefd opener = initArgsSpec env s1 l1 file mode closefd opener := by
  -- the part after the argument checks, for the object `s2` and calls `l2`
  have tail : ∀ (s2 : FS) (l2 : List Ev) (fileV : Arg) (fd : Int),
      (match initMode s2 mode with
        | .error e => ((s2, l2, .error e) : FS × List Ev × R Unit)
        | .ok (s, flags) =>
          match initTry env s fileV fd flags closefd opener with
          | (s, log2, owned, .error e) =>
            let s := { s with stat := some none }
            match owned with
            | none => (s, l2 ++ log2, .error e)
            | some o =>
              match env.close o with
              | .error e' => (s, l2 ++ log2 ++ [.close o], .error e')
              | .ok () => (s, l2 ++ log2 ++ [.close o], .error e)
          | (s, log2, _, .ok fd) => ({ s with fd := fd }, l2 ++ log2, .ok ())) =
      (match firstErr (modeRules mode) with
        | some e => ((s2, l2, .error e) : FS × List Ev × R Unit)
        | none =>
          let cs := (match mode with | .str m => m | .other m => m).toList
          match openSpec env (modeAttrs cs s2).1 fileV fd (modeAttrs cs s2).2 closefd opener with
          | (s4, l4, .error e) => finishSpec env l2 s4 l4 none e
          | (s4, l4, .ok owned) => afterSpec env closefd l2 fileV s4 l4 owned (owned.getD fd)) := by
    intro s2 l2 fileV fd
    rw [initMode_eq]
    cases firstErr (modeRules mode) with
    | some e => rfl
    | none =>
      simp only []
      unfold initTry
      rw [initOpen_eq]
      generalize openSpec env (modeAttrs (match mode with | .str m => m | .other m => m).toList s2).1 fileV fd
        (modeAttrs (match mode with | .str m => m | .other m => m).toList s2).2 closefd opener = q
      rcases q with ⟨s4, l4, e | owned⟩
      · simp only [finishSpec]
      · exact initAfter_eq env closefd l2 fileV s4 l4 owned (owned.getD fd)
  unfold initArgs initArgsSpec
  cases file with
  | float => rfl
  | obj r =>
    simp only [initRules, firstErr, decide_false, Bool.false_eq_true, ite_false]
    exact tail s1 l1 (.obj r) (-1)
  | int v b =>
    simp only [initRules, firstErr]
    cases b
    · simp only [Bool.false_eq_true, ite_false]
      by_cases hv : v < 0
      · simp [hv, vErr]
      · simp only [hv, ite_false, decide_false, Bool.false_eq_true]
        exact tail s1 l1 (.int v) v
    · simp only [ite_true]
      obtain ⟨cl, oo, op, fs, ls, rd, ri, wr, ft, it, warn⟩ := env
      simp only []
      generalize warn "bool is used as a file descriptor" "RuntimeWarning" 2 s1 = p
      rcases p with ⟨s2, w⟩
      cases w with
      | error e => rfl
      | ok u =>
        cases u
        by_cases hv : v < 0
        · simp [hv, vErr]
        · simp only [hv, ite_false, decide_false, Bool.false_eq_true]
          exact tail s2 _ (.int v) v

theorem initSpec_proven : InitSpec := by
  intro env s file mode closefd opener
  unfold init
  simp only [initArgs_eq]
  by_cases hfd : 0 ≤ s.fd
  · cases ht : s.closefd.truthy
    · simp [hfd, ht]
    · cases hc : env.close s.fd <;> simp [hfd, ht, hc]
  · simp [hfd]

end PyLean.PyIO.FIO
