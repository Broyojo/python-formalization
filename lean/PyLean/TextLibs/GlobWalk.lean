import PyLean.TextLibs.GlobPure

/-! `_lexists`, `_isdir`, `_iterdir` and `_listdir`, whole bodies, in terms of the system calls
(`GOs`), the path conversion of `Modules/posixmodule.c` and the fd converters. Every `OSError` the
file system raises is caught: none of these functions raises one. -/

namespace PyLean.TextLibs.Glob

open PyLean
open PyLean.TextLibs.Path (PV PathArg fspath pathConv isOSErr isValErr sIsDir errnoCls fsdec fsenc
  fsencodeV)
open PyLean.TextLibs.Fnmatch (S)

set_option linter.unusedSimpArgs false

/-- A result that is not an `OSError`. -/
def NoOSP {α : Type} (r : Py α) : Prop := ∀ e, r = .error e → isOSErr e = false

theorem contains_ite (c : Prop) [Decidable c] (a b : String)
    (ha : Path.osClasses.contains a = true) (hb : Path.osClasses.contains b = true) :
    Path.osClasses.contains (if c then a else b) = true := by
  by_cases h : c
  · rw [if_pos h]; exact ha
  · rw [if_neg h]; exact hb

theorem isOSErr_oserr (n : Nat) : isOSErr (oserr n) = true := by
  simp only [isOSErr, oserr]
  unfold errnoCls
  repeat' apply contains_ite
  all_goals decide

theorem fdConv_err (n : Int) (e : PyExc) (h : fdConv n = .error e) : isOSErr e = false := by
  unfold fdConv at h
  by_cases h1 : n > 2147483647
  · simp [h1] at h; subst h; rfl
  · by_cases h2 : n < -2147483648
    · simp [h1, h2] at h; subst h; rfl
    · simp [h1, h2] at h

theorem dirFdConv_err (n : Int) (e : PyExc) (h : dirFdConv n = .error e) : isOSErr e = false := by
  unfold dirFdConv at h
  cases hf : fdConv n with
  | error x => simp [hf, bind, Except.bind] at h; subst h; exact fdConv_err n x hf
  | ok m => simp [hf, bind, Except.bind, pure, Except.pure] at h

/-- The `except (OSError, ValueError)` step of `_lexists`/`_isdir` raises no `OSError`. -/
theorem catchOV_noOS {β : Type} (x : PyExc) (z : β) (e : PyExc)
    (he : (if isOSErr x || isValErr x then .ok z else .error x : Py β) = .error e) :
    isOSErr e = false := by
  by_cases hx : (isOSErr x || isValErr x) = true
  · simp [hx] at he
  · simp only [hx] at he
    simp at he
    subst he
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hx
    exact hx.1


/-- A run that does not end in an `OSError`. -/
def NoOS (r : Run) : Prop := ∀ e, r.exc = some e → isOSErr e = false

/-- Whether a call answered. -/
def okB {α : Type} : Except Nat α → Bool
  | .ok _ => true
  | .error _ => false

/-- Whether `stat` answered a directory (`stat.S_ISDIR(st_mode)`). -/
def dirB : Except Nat UInt32 → Bool
  | .ok m => sIsDir m
  | .error _ => false

/-- The directory fd a `dir_fd` in the C `int` range names: `none` (the call without `*at`) for
`AT_FDCWD`. -/
def atFd (n : Int) : Option Int := if n = -100 then none else some n

theorem dirFdConv_big (n : Int) (h : 2147483647 < n) :
    dirFdConv n = .error (.overflowError "fd is greater than maximum") := by
  simp [dirFdConv, fdConv, h, bind, Except.bind]

theorem dirFdConv_small (n : Int) (h : n < -2147483648) :
    dirFdConv n = .error (.overflowError "fd is less than minimum") := by
  have : ¬ 2147483647 < n := by omega
  simp [dirFdConv, fdConv, h, this, bind, Except.bind]

theorem dirFdConv_ok (n : Int) (h1 : -2147483648 ≤ n) (h2 : n ≤ 2147483647) :
    dirFdConv n = .ok (atFd n) := by
  have a : ¬ 2147483647 < n := by omega
  have b : ¬ n < -2147483648 := by omega
  simp [dirFdConv, fdConv, a, b, bind, Except.bind, pure, Except.pure, atFd]

theorem fdConv_fin (fd : Fin 2147483648) : fdConv (fd.val : Int) = .ok (fd.val : Int) := by
  have := fd.isLt
  have a : ¬ (2147483647 : Int) < (fd.val : Int) := by omega
  have b : ¬ (fd.val : Int) < -2147483648 := by omega
  simp [fdConv, a, b]

/-! ### The path conversion -/

/-- `path_converter` on a `str` or `bytes` (`Modules/posixmodule.c:1398-1597`): a `bytes` is passed
as it is, a `str` encoded by `os.fsencode` (UTF-8 with `surrogateescape`; its error is raised); a
NUL byte is the `ValueError` `"<fn>: embedded null character in path"`. -/
def ConvSpec : Prop :=
  ∀ fn : String,
    (∀ b : S, pathConv fn (.val ⟨true, b⟩) =
      if 0 ∈ b then .error (.valueError s!"{fn}: embedded null character in path")
      else .ok (⟨true, b⟩, b)) ∧
    (∀ s e, fsenc s = .error e → pathConv fn (.val ⟨false, s⟩) = .error e) ∧
    (∀ s b, fsenc s = .ok b → pathConv fn (.val ⟨false, s⟩) =
      if 0 ∈ b then .error (.valueError s!"{fn}: embedded null character in path")
      else .ok (⟨false, s⟩, b))

theorem convSpec_proven : ConvSpec := by
  intro fn
  refine ⟨fun b => ?_, fun s e h => ?_, fun s b h => ?_⟩
  · by_cases h0 : 0 ∈ b <;> simp [pathConv, fspath, h0, bind, Except.bind, pure, Except.pure]
  · simp [pathConv, fspath, h, bind, Except.bind]
  · by_cases h0 : 0 ∈ b <;> simp [pathConv, fspath, h, h0, bind, Except.bind, pure, Except.pure]

theorem pathConv_val (fn : String) (v w : PV) (b : S) (h : pathConv fn (.val v) = .ok (w, b)) :
    w = v := by
  obtain ⟨isb, s⟩ := v
  cases isb
  · cases he : fsenc s with
    | error e => rw [(convSpec_proven fn).2.1 s e he] at h; cases h
    | ok b' =>
      rw [(convSpec_proven fn).2.2 s b' he] at h
      by_cases h0 : 0 ∈ b' <;> simp [h0] at h
      exact h.1.symm
  · rw [(convSpec_proven fn).1 s] at h
    by_cases h0 : 0 ∈ s <;> simp [h0] at h
    exact h.1.symm

/-! ### `_lexists` and `_isdir` -/

/-- `_lexists(pathname, dir_fd)`: a conversion error is caught when it is an `OSError` or a
`ValueError` (as the NUL error and `UnicodeEncodeError` are) and raised otherwise; then, without
`dir_fd`, whether `lstat(2)` answers; with a `dir_fd` out of the C `int` range, the `OverflowError`
of the converter (not caught); else whether `fstatat(dir_fd, path, AT_SYMLINK_NOFOLLOW)` answers
(plain `lstat` for `AT_FDCWD`). Every `OSError` of the call is caught (a broken link exists). -/
def LexistsSpec : Prop :=
  ConvSpec ∧
  ∀ (o : GOs) (v : PV) (dfd : Option Int),
    (∀ e, pathConv "lstat" (.val v) = .error e →
      lexistsG o v dfd = if isOSErr e || isValErr e then .ok false else .error e) ∧
    (∀ w b, pathConv "lstat" (.val v) = .ok (w, b) →
      (dfd = none → lexistsG o v dfd = .ok (okB (o.lstat none b))) ∧
      (∀ n, dfd = some n → 2147483647 < n →
        lexistsG o v dfd = .error (.overflowError "fd is greater than maximum")) ∧
      (∀ n, dfd = some n → n < -2147483648 →
        lexistsG o v dfd = .error (.overflowError "fd is less than minimum")) ∧
      (∀ n, dfd = some n → -2147483648 ≤ n → n ≤ 2147483647 →
        lexistsG o v dfd = .ok (okB (o.lstat (atFd n) b)))) ∧
    NoOSP (lexistsG o v dfd)

theorem lexistsSpec_proven : LexistsSpec := by
  refine ⟨convSpec_proven, fun o v dfd => ⟨fun e he => ?_, fun w b hc => ⟨fun hd => ?_,
    fun n hd hn => ?_, fun n hd hn => ?_, fun n hd h1 h2 => ?_⟩, ?_⟩⟩
  · cases dfd <;> simp [lexistsG, osLstatG, he, bind, Except.bind]
  · subst hd
    cases h : o.lstat none b <;>
      simp [lexistsG, osLstatG, hc, h, bind, Except.bind, pure, Except.pure, okB, isOSErr_oserr]
  · subst hd
    simp [lexistsG, osLstatG, hc, dirFdConv_big n hn, bind, Except.bind, isOSErr, isValErr]
  · subst hd
    simp [lexistsG, osLstatG, hc, dirFdConv_small n hn, bind, Except.bind, isOSErr, isValErr]
  · subst hd
    cases h : o.lstat (atFd n) b <;>
      simp [lexistsG, osLstatG, hc, dirFdConv_ok n h1 h2, h, bind, Except.bind, pure, Except.pure,
        okB, isOSErr_oserr]
  · intro e he
    cases dfd with
    | none =>
      cases h : osLstatG o v none <;> simp only [lexistsG, h, reduceCtorEq] at he
      exact catchOV_noOS _ _ _ he
    | some n =>
      cases h : osLstatG o v (some n) <;> simp only [lexistsG, h, reduceCtorEq] at he
      exact catchOV_noOS _ _ _ he

/-- `_isdir(pathname, dir_fd)`: as `_lexists`, with `stat(2)` (following links) and
`stat.S_ISDIR` of the mode it answers. -/
def IsdirSpec : Prop :=
  ConvSpec ∧
  ∀ (o : GOs) (v : PV) (dfd : Option Int),
    (∀ e, pathConv "stat" (.val v) = .error e →
      isdirG o v dfd = if isOSErr e || isValErr e then .ok false else .error e) ∧
    (∀ w b, pathConv "stat" (.val v) = .ok (w, b) →
      (dfd = none → isdirG o v dfd = .ok (dirB (o.stat none b))) ∧
      (∀ n, dfd = some n → 2147483647 < n →
        isdirG o v dfd = .error (.overflowError "fd is greater than maximum")) ∧
      (∀ n, dfd = some n → n < -2147483648 →
        isdirG o v dfd = .error (.overflowError "fd is less than minimum")) ∧
      (∀ n, dfd = some n → -2147483648 ≤ n → n ≤ 2147483647 →
        isdirG o v dfd = .ok (dirB (o.stat (atFd n) b)))) ∧
    NoOSP (isdirG o v dfd)

theorem isdirSpec_proven : IsdirSpec := by
  refine ⟨convSpec_proven, fun o v dfd => ⟨fun e he => ?_, fun w b hc => ⟨fun hd => ?_,
    fun n hd hn => ?_, fun n hd hn => ?_, fun n hd h1 h2 => ?_⟩, ?_⟩⟩
  · cases dfd <;> simp [isdirG, osStatG, he, bind, Except.bind]
  · subst hd
    cases h : o.stat none b <;>
      simp [isdirG, osStatG, hc, h, bind, Except.bind, pure, Except.pure, dirB, isOSErr_oserr]
  · subst hd
    simp [isdirG, osStatG, hc, dirFdConv_big n hn, bind, Except.bind, isOSErr, isValErr]
  · subst hd
    simp [isdirG, osStatG, hc, dirFdConv_small n hn, bind, Except.bind, isOSErr, isValErr]
  · subst hd
    cases h : o.stat (atFd n) b <;>
      simp [isdirG, osStatG, hc, dirFdConv_ok n h1 h2, h, bind, Except.bind, pure, Except.pure,
        dirB, isOSErr_oserr]
  · intro e he
    cases dfd with
    | none =>
      cases h : osStatG o v none <;> simp only [isdirG, h, reduceCtorEq] at he
      exact catchOV_noOS _ _ _ he
    | some n =>
      cases h : osStatG o v (some n) <;> simp only [isdirG, h, reduceCtorEq] at he
      exact catchOV_noOS _ _ _ he

/-! ### `_iterdir` -/

/-- The directory `_iterdir` scans without `dir_fd`: `dirname`, or `'.'`/`b'.'` for an empty one. -/
def pdot (d : PV) : PV := if d.s ≠ [] then d else ⟨d.isb, [46]⟩

theorem pdot_isb (d : PV) : (pdot d).isb = d.isb := by
  unfold pdot; split <;> rfl

theorem iterSetup_none (o : GOs) (d : PV) : iterSetup o d none = .ok (.path (pdot d), none, false) := by
  obtain ⟨isb, s⟩ := d
  by_cases h : s = []
  · subst h; cases isb <;> rfl
  · simp [iterSetup, pdot, h]

/-- Whether `_iterdir` keeps an entry: always, or (`dironly`) when `entry.is_dir()` returns true
(an `OSError` from it skips the entry). -/
def keepE (dironly : Bool) (e : DEnt) : Bool :=
  !dironly || (match e.isDir with
    | .ok true => true
    | _ => false)

/-- What `_iterdir` yields for a kept entry: `entry.name` (the bytes, or `os.fsdecode` of them),
through `os.fsencode` when `enc`. -/
def entVal (enc isbN : Bool) (e : DEnt) : Py PV := do
  let nm ← entName isbN e
  if enc then return ⟨true, ← fsencodeV nm⟩ else return nm

/-- The value of `entVal` (read only where it succeeds). -/
def entValD (enc isbN : Bool) (e : DEnt) : PV :=
  match entVal enc isbN e with
  | .ok y => y
  | .error _ => default

/-- An entry the loop passes: its name is made (a real `d_name` always decodes, with
`surrogateescape`), and if it is kept its value is too. -/
def EntGood (dironly enc isbN : Bool) (e : DEnt) : Prop :=
  (∃ nm, entName isbN e = .ok nm) ∧ (keepE dironly e = true → ∃ y, entVal enc isbN e = .ok y)

theorem entStep_eq (dironly enc isbN : Bool) (e : DEnt) (nm : PV) (hn : entName isbN e = .ok nm) :
    entStep dironly enc e nm =
      if keepE dironly e then
        (match entVal enc isbN e with
         | .ok y => .ok (some y)
         | .error x => if isOSErr x then .ok none else .error x)
      else .ok none := by
  have hv : entVal enc isbN e =
      (if enc then (match fsencodeV nm with
        | .ok b => .ok ⟨true, b⟩
        | .error x => .error x) else .ok nm) := by
    simp only [entVal, hn, bind, Except.bind, pure, Except.pure]
    cases enc <;> simp
    cases fsencodeV nm <;> rfl
  rw [hv]
  unfold entStep keepE
  cases dironly with
  | false =>
    cases enc with
    | false => simp [pure, Except.pure, bind, Except.bind]
    | true => cases fsencodeV nm <;> simp [pure, Except.pure, bind, Except.bind]
  | true =>
    cases hd : e.isDir with
    | error n => simp [pure, Except.pure, bind, Except.bind, isOSErr_oserr]
    | ok b =>
      cases b with
      | false => simp [pure, Except.pure, bind, Except.bind]
      | true =>
        cases enc with
        | false => simp [pure, Except.pure, bind, Except.bind]
        | true => cases fsencodeV nm <;> simp [pure, Except.pure, bind, Except.bind]

theorem entLoop_good (dironly enc isbN : Bool) (stop : Option Nat) :
    ∀ (pre rest : List DEnt), (∀ e ∈ pre, EntGood dironly enc isbN e) →
      entLoop dironly enc isbN stop (pre ++ rest) =
        ⟨(pre.filter (keepE dironly)).map (entValD enc isbN) ++ (entLoop dironly enc isbN stop rest).ys,
         (entLoop dironly enc isbN stop rest).exc⟩
  | [], rest, _ => by simp
  | e :: pre, rest, h => by
    obtain ⟨⟨nm, hn⟩, hk⟩ := h e (by simp)
    have ih := entLoop_good dironly enc isbN stop pre rest (fun d hd => h d (by simp [hd]))
    simp only [List.cons_append, entLoop, hn]
    rw [entStep_eq _ _ _ _ _ hn]
    by_cases hke : keepE dironly e = true
    · obtain ⟨y, hy⟩ := hk hke
      simp [hke, hy, ih, entValD, List.filter_cons]
    · simp [hke, ih, List.filter_cons]

/-- The loop over a stream's entries, for every `dironly`, encoding and kind of names: when every
entry is good, it yields the values of the kept entries in order and ends as the stream does (a
failed `readdir` raises `OSError`); an entry whose name cannot be made ends it with that error
after the kept entries before it; a kept entry whose `os.fsencode` fails ends it with that error,
unless it is an `OSError`, which skips the entry. -/
def EntLoopSpec : Prop :=
  ∀ (dironly enc isbN : Bool) (stop : Option Nat),
    (∀ ents : List DEnt, (∀ e ∈ ents, EntGood dironly enc isbN e) →
      entLoop dironly enc isbN stop ents =
        ⟨(ents.filter (keepE dironly)).map (entValD enc isbN), stop.map oserr⟩) ∧
    (∀ pre e post x, (∀ d ∈ pre, EntGood dironly enc isbN d) → entName isbN e = .error x →
      entLoop dironly enc isbN stop (pre ++ e :: post) =
        ⟨(pre.filter (keepE dironly)).map (entValD enc isbN), some x⟩) ∧
    (∀ pre e post nm x, (∀ d ∈ pre, EntGood dironly enc isbN d) → entName isbN e = .ok nm →
      keepE dironly e = true → entVal enc isbN e = .error x →
      entLoop dironly enc isbN stop (pre ++ e :: post) =
        if isOSErr x then
          ⟨(pre.filter (keepE dironly)).map (entValD enc isbN) ++ (entLoop dironly enc isbN stop post).ys,
           (entLoop dironly enc isbN stop post).exc⟩
        else ⟨(pre.filter (keepE dironly)).map (entValD enc isbN), some x⟩)

theorem entLoopSpec_proven : EntLoopSpec := by
  intro dironly enc isbN stop
  refine ⟨fun ents h => ?_, fun pre e post x hp hx => ?_, fun pre e post nm x hp hn hk hx => ?_⟩
  · have := entLoop_good dironly enc isbN stop ents [] h
    simp only [List.append_nil] at this
    rw [this]; simp [entLoop]
  · rw [entLoop_good dironly enc isbN stop pre _ hp]
    simp [entLoop, hx, Run.raise]
  · rw [entLoop_good dironly enc isbN stop pre _ hp]
    simp only [entLoop, hn]
    rw [entStep_eq _ _ _ _ _ hn]
    simp only [hk, ite_true, hx]
    by_cases ho : isOSErr x = true
    · simp [ho]
    · simp [ho, Run.raise]

theorem catchOS_noOS (r : Run) : NoOS (catchOS r) := by
  intro e he
  unfold catchOS at he
  cases h : r.exc with
  | none => simp [h] at he
  | some x =>
    simp only [h] at he
    by_cases hx : isOSErr x = true
    · simp [hx] at he
    · simp [hx] at he; rw [h] at he; cases he; simpa using hx

theorem catchOS_ok (ys : List PV) (stop : Option Nat) :
    catchOS ⟨ys, stop.map oserr⟩ = ⟨ys, none⟩ := by
  cases stop <;> simp [catchOS, isOSErr_oserr]

/-- `_iterdir(dirname, dir_fd, dironly)`, for every file system: without `dir_fd`, `os.scandir` of
`dirname` (of `'.'` or `b'.'`, by kind, when empty), names of its kind; with `dir_fd` and an empty
`dirname`, `os.scandir(dir_fd)` (an fd out of range raises the converter's `OverflowError`), `str`
names encoded when `dirname` is a `bytes`; with `dir_fd` and a `dirname`, `os.open(dirname,
dir_fd=dir_fd)`, then `os.scandir` of the new fd, then `os.close` of it (an `OSError` from `close`
replaces the exception in flight). A conversion error is raised unless it is an `OSError`; every
`OSError` (opening, reading, closing) ends the run quietly, so the run never ends in an `OSError`.
With a readable directory whose entries are good, the run is exactly the values of the kept
entries. -/
def IterdirSpec : Prop :=
  EntLoopSpec ∧ ∀ (o : GOs) (dirname : PV) (dironly : Bool),
    (∀ dfd, NoOS (iterdir o dirname dfd dironly)) ∧
    ((∀ e, pathConv "scandir" (.val (pdot dirname)) = .error e →
        iterdir o dirname none dironly = if isOSErr e then .nil else .raise e) ∧
     (∀ w b, pathConv "scandir" (.val (pdot dirname)) = .ok (w, b) →
        (∀ n, o.scandir b = .error n → iterdir o dirname none dironly = .nil) ∧
        (∀ l, o.scandir b = .ok l →
          iterdir o dirname none dironly = catchOS (entLoop dironly false dirname.isb l.stop l.ents)) ∧
        (∀ l, o.scandir b = .ok l → (∀ e ∈ l.ents, EntGood dironly false dirname.isb e) →
          iterdir o dirname none dironly =
            ⟨(l.ents.filter (keepE dironly)).map (entValD false dirname.isb), none⟩))) ∧
    (∀ n, dirname.s = [] →
      (∀ e, fdConv n = .error e → iterdir o dirname (some n) dironly = .raise e) ∧
      (fdConv n = .ok n →
        (∀ k, o.fdscandir n = .error k → iterdir o dirname (some n) dironly = .nil) ∧
        (∀ l, o.fdscandir n = .ok l →
          iterdir o dirname (some n) dironly = catchOS (entLoop dironly dirname.isb false l.stop l.ents)))) ∧
    (∀ n, dirname.s ≠ [] →
      (∀ e, pathConv "open" (.val dirname) = .error e →
        iterdir o dirname (some n) dironly = if isOSErr e then .nil else .raise e) ∧
      (∀ w b, pathConv "open" (.val dirname) = .ok (w, b) →
        (∀ e, dirFdConv n = .error e → iterdir o dirname (some n) dironly = .raise e) ∧
        (∀ d, dirFdConv n = .ok d →
          (∀ k, o.openDir d b = .error k → iterdir o dirname (some n) dironly = .nil) ∧
          (∀ fd : Fin 2147483648, o.openDir d b = .ok fd →
            iterdir o dirname (some n) dironly =
              match o.close fd.val with
              | .ok () => catchOS (match o.fdscandir fd.val with
                  | .error k => .raise (oserr k)
                  | .ok l => entLoop dironly dirname.isb false l.stop l.ents)
              | .error _ => ⟨(match o.fdscandir fd.val with
                  | .error _ => []
                  | .ok l => (entLoop dironly dirname.isb false l.stop l.ents).ys), none⟩))))

theorem iterdirSpec_proven : IterdirSpec := by
  refine ⟨entLoopSpec_proven, fun o dirname dironly => ⟨fun dfd => catchOS_noOS _, ?_, ?_, ?_⟩⟩
  · refine ⟨fun e he => ?_, fun w b hc => ⟨fun n hs => ?_, fun l hs => ?_, fun l hs hg => ?_⟩⟩
    · simp only [iterdir, iterSetup_none, osScandir, he, bind, Except.bind, catchOS, Run.raise, Run.nil]
      try (by_cases hx : isOSErr e = true <;> simp [hx])
    · simp [iterdir, iterSetup_none, osScandir, hc, hs, bind, Except.bind, catchOS, Run.raise,
        Run.nil, isOSErr_oserr]
    · have hw := pathConv_val _ _ _ _ hc
      subst hw
      simp [iterdir, iterSetup_none, osScandir, hc, hs, bind, Except.bind, pdot_isb]
    · have hl := (entLoopSpec_proven dironly false dirname.isb l.stop).1 l.ents hg
      have hw := pathConv_val _ _ _ _ hc
      subst hw
      simp [iterdir, iterSetup_none, osScandir, hc, hs, bind, Except.bind, pdot_isb, hl, catchOS_ok]
  · intro n hd
    refine ⟨fun e he => ?_, fun hf => ⟨fun k hk => ?_, fun l hl => ?_⟩⟩
    · simp [iterdir, iterSetup, hd, osScandir, he, bind, Except.bind, catchOS, Run.raise,
        fdConv_err n e he]
    · simp [iterdir, iterSetup, hd, osScandir, hf, hk, bind, Except.bind, catchOS, Run.raise, Run.nil,
        isOSErr_oserr]
    · simp [iterdir, iterSetup, hd, osScandir, hf, hl, bind, Except.bind, pure, Except.pure]
  · intro n hd
    refine ⟨fun e he => ?_, fun w b hc => ⟨fun e he => ?_, fun d hdd => ⟨fun k hk => ?_, fun fd hfd => ?_⟩⟩⟩
    · simp [iterdir, iterSetup, hd, osOpenDir, he, bind, Except.bind, catchOS, Run.raise, Run.nil]
      try (by_cases hx : isOSErr e = true <;> simp [hx])
    · simp [iterdir, iterSetup, hd, osOpenDir, hc, he, bind, Except.bind, catchOS, Run.raise,
        dirFdConv_err n e he]
    · simp [iterdir, iterSetup, hd, osOpenDir, hc, hdd, hk, bind, Except.bind, catchOS, Run.raise,
        Run.nil, isOSErr_oserr]
    · simp only [iterdir, iterSetup, hd, osOpenDir, hc, hdd, hfd, bind, Except.bind, pure, Except.pure,
        ne_eq, not_false_eq_true, ite_true, osScandir, fdConv_fin]
      cases hcl : o.close fd.val with
      | ok u => cases u; cases o.fdscandir fd.val <;> rfl
      | error k =>
        cases hs : o.fdscandir fd.val <;> simp [catchOS, isOSErr_oserr, Run.raise]

/-! ### `_listdir` -/

/-- `_listdir(dirname, dir_fd, dironly)` is the list of `_iterdir`'s run, or the exception it ends
in, which is never an `OSError`; for a readable directory with good entries (no `dir_fd`), the
values of the kept entries. -/
def ListdirSpec : Prop :=
  ∀ (o : GOs) (dirname : PV) (dfd : Option Int) (dironly : Bool),
    ((iterdir o dirname dfd dironly).exc = none →
      listdir o dirname dfd dironly = .ok (iterdir o dirname dfd dironly).ys) ∧
    (∀ e, (iterdir o dirname dfd dironly).exc = some e → listdir o dirname dfd dironly = .error e) ∧
    NoOSP (listdir o dirname dfd dironly) ∧
    (∀ w b l, pathConv "scandir" (.val (pdot dirname)) = .ok (w, b) →
      o.scandir b = .ok l → (∀ e ∈ l.ents, EntGood dironly false dirname.isb e) →
      listdir o dirname none dironly = .ok ((l.ents.filter (keepE dironly)).map (entValD false dirname.isb)))

theorem listdirSpec_proven : ListdirSpec := by
  intro o dirname dfd dironly
  refine ⟨fun h => by simp [listdir, Run.toList, h], fun e h => by simp [listdir, Run.toList, h],
    fun e he => ?_, fun w b l hc hs hg => ?_⟩
  · unfold listdir Run.toList at he
    cases h : (iterdir o dirname dfd dironly).exc with
    | none => simp [h] at he
    | some x =>
      simp [h] at he
      subst he
      exact (iterdirSpec_proven.2 o dirname dironly).1 dfd x h
  · have := ((iterdirSpec_proven.2 o dirname dironly).2.1).2 w b hc
    rw [listdir, this.2.2 l hs hg]
    rfl

end PyLean.TextLibs.Glob
