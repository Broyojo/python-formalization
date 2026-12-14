import PyLean.TextLibs.PathPxRel

/-! `posixpath.realpath` and `posixpath.ismount`, whole bodies, over any file system. -/

namespace PyLean.TextLibs.Path

open PyLean

set_option linter.unusedSimpArgs false

/-! ### The system calls -/

/-- `os.lstat` and `os.readlink` of any argument: `path_converter` refuses an object that is neither
`str`, `bytes` nor `os.PathLike` with a `TypeError` naming the function, passes on the error of
`__fspath__` (or its `TypeError` for a bad result), encodes a `str` with UTF-8 and `surrogateescape`
(passing on its error), and refuses a NUL byte with a `ValueError`; the system call then gets the
bytes, and its `errno` becomes the `OSError` of `osErr` with the converted `str` or `bytes` as
filename; `readlink` gives `bytes` for a `bytes` argument and the decoded link for a `str`. -/
def PxPathConvSpec : Prop :=
  ∀ (fn : String) (o : PxOs),
    (∀ c, pathConv fn (.other c) =
      .error (.typeError s!"{fn}: path should be string, bytes or os.PathLike, not {c}")) ∧
    (∀ a e, (∀ c, a ≠ .other c) → fspath a = .error e → pathConv fn a = .error e) ∧
    (∀ a v, (∀ c, a ≠ .other c) → fspath a = .ok v → v.isb = true →
      pathConv fn a = if 0 ∈ v.s then .error (.valueError s!"{fn}: embedded null character in path")
        else .ok (v, v.s)) ∧
    (∀ a v, (∀ c, a ≠ .other c) → fspath a = .ok v → v.isb = false →
      pathConv fn a = (fsenc v.s).bind fun b =>
        if 0 ∈ b then .error (.valueError s!"{fn}: embedded null character in path") else .ok (v, b)) ∧
    (∀ a, osLstat o a = (pathConv "lstat" a).bind fun p =>
      match o.lstat p.2 with
      | .ok s => .ok s
      | .error n => .error (osErr n p.1)) ∧
    (∀ a, osReadlink o a = (pathConv "readlink" a).bind fun p =>
      match o.readlink p.2 with
      | .error n => .error (osErr n p.1)
      | .ok t => if p.1.isb then .ok ⟨true, t⟩ else (fsdec t).map (⟨false, ·⟩))

theorem pxPathConvSpec_proven : PxPathConvSpec := by
  intro fn o
  refine ⟨fun c => rfl, fun a e ha he => ?_, fun a v ha hv hb => ?_, fun a v ha hv hb => ?_,
    fun a => ?_, fun a => ?_⟩
  · cases a with
    | other c => exact absurd rfl (ha c)
    | val v => simp [pathConv, he, bind, Except.bind] at he ⊢
    | fsp c r bad => simp [pathConv, he, bind, Except.bind]
  · cases a with
    | other c => exact absurd rfl (ha c)
    | val w =>
      simp only [fspath, Except.ok.injEq] at hv
      subst hv
      by_cases h0 : 0 ∈ w.s <;> simp [pathConv, fspath, hb, h0, bind, Except.bind, pure, Except.pure]
    | fsp c r bad =>
      by_cases h0 : 0 ∈ v.s <;> simp [pathConv, hv, hb, h0, bind, Except.bind, pure, Except.pure]
  · cases a with
    | other c => exact absurd rfl (ha c)
    | val w =>
      simp only [fspath, Except.ok.injEq] at hv
      subst hv
      cases hf : fsenc w.s with
      | error e => simp [pathConv, fspath, hb, hf, bind, Except.bind]
      | ok b => by_cases h0 : 0 ∈ b <;> simp [pathConv, fspath, hb, hf, h0, bind, Except.bind, pure, Except.pure]
    | fsp c r bad =>
      cases hf : fsenc v.s with
      | error e => simp [pathConv, hv, hb, hf, bind, Except.bind]
      | ok b => by_cases h0 : 0 ∈ b <;> simp [pathConv, hv, hb, hf, h0, bind, Except.bind, pure, Except.pure]
  · simp only [osLstat, bind, Except.bind]
    cases pathConv "lstat" a with
    | error e => rfl
    | ok p => obtain ⟨v, b⟩ := p; rfl
  · simp only [osReadlink, bind, Except.bind, pure, Except.pure, Except.map]
    cases pathConv "readlink" a with
    | error e => rfl
    | ok p =>
      obtain ⟨v, b⟩ := p
      simp only
      cases o.readlink b with
      | error n => rfl
      | ok t =>
        cases v.isb <;> simp only [Bool.false_eq_true, if_false, if_true] <;> (try cases fsdec t) <;> rfl

/-! ### One pass of the loop -/

/-- `newpath`, `Lib/posixpath.py:455-458`. -/
def pxNewpath (path name : List Nat) : List Nat :=
  if path = [47] then 47 :: name else path ++ 47 :: name

theorem rfind_last (p q : List Nat) (hq : 47 ∉ q) : rfind 47 (p ++ 47 :: q) = p.length := by
  unfold rfind
  have : (p ++ 47 :: q).reverse.findIdx? (· == 47) = some q.length := by
    rw [List.reverse_append, List.reverse_cons, List.append_assoc, List.findIdx?_append]
    have hn : q.reverse.findIdx? (· == 47) = none := by
      rw [List.findIdx?_eq_none_iff]
      intro c hc
      simp only [beq_eq_false_iff_ne, ne_eq]
      intro e
      subst e
      exact hq (List.mem_reverse.1 hc)
    rw [hn]
    simp [List.findIdx?_cons]
  rw [this]
  simp
  omega

theorem rfind_none (s : List Nat) (h : 47 ∉ s) : rfind 47 s = -1 := by
  unfold rfind
  have : s.reverse.findIdx? (· == 47) = none := by
    rw [List.findIdx?_eq_none_iff]
    intro c hc
    simp only [beq_eq_false_iff_ne, ne_eq]
    intro e
    subst e
    exact h (List.mem_reverse.1 hc)
  rw [this]

/-- One pass of `realpath`'s loop (`Lib/posixpath.py:441-511`), for any state, any mode and any file
system, branch by branch, each in primitive terms: `part_count` zero ends the loop with `path`;
popping an empty stack raises `IndexError`; a `None` marker records the symlink below it as
resolved to `path`; an empty or `.` part is skipped; `..` cuts `path` at its last `/` (`/` if that
leaves nothing; `ValueError` if `path` has none); any other part makes `newpath`, whose `lstat`
error, a non-directory met in strict mode before the last part (or with a trailing `/`), a symlink
seen but not resolved in strict mode, or a `readlink` error goes to the handler `H` (raised unless
`ignored_error` catches it; caught, it is raised again under `ALL_BUT_LAST` when parts are left,
else `path` becomes `newpath`); a non-link moves `path` to `newpath`; a resolved symlink to its
target; an unresolved one, outside strict mode, to `newpath`; a new symlink's target is read and its
parts pushed, above a `None` marker and the symlink, with `path` reset to `/` for an absolute target
and the symlink marked unresolved. -/
def PxRpBodySpec : Prop :=
  ∀ (o : PxOs) (m : RpMode) (isb tr : Bool) (st : RpSt),
    let B := rpBody o m isb tr st
    (st.pc = 0 → B = .done (.ok st.path)) ∧
    (st.pc ≠ 0 → st.rest = [] → B = .done (.error (.indexError "pop from empty list"))) ∧
    (st.pc ≠ 0 → st.rest = [none] → B = .done (.error (.indexError "pop from empty list"))) ∧
    (∀ k r, st.pc ≠ 0 → st.rest = none :: k :: r →
      B = .next { st with rest := r, seen := dictSet st.seen k (some st.path) }) ∧
    (∀ name r, st.pc ≠ 0 → st.rest = some name :: r → (name = [] ∨ name = [46]) →
      B = .next { st with rest := r, pc := st.pc - 1 }) ∧
    (∀ r, st.pc ≠ 0 → st.rest = some [46, 46] :: r → 47 ∉ st.path →
      B = .done (.error (.valueError (if isb then "subsection not found" else "substring not found")))) ∧
    (∀ r p q, st.pc ≠ 0 → st.rest = some [46, 46] :: r → st.path = p ++ 47 :: q → 47 ∉ q →
      B = .next { st with rest := r, pc := st.pc - 1, path := if p = [] then [47] else p }) ∧
    (∀ name r, st.pc ≠ 0 → st.rest = some name :: r → name ≠ [] → name ≠ [46] → name ≠ [46, 46] →
      let pc := st.pc - 1
      let np := pxNewpath st.path name
      let nx (p : List Nat) : RpSt := { st with rest := r, pc, path := p }
      let H (e : PyExc) : RpNext :=
        if m.ign e = true then (if m.abl = true ∧ pc ≠ 0 then .done (.error e) else .next (nx np))
        else .done (.error e)
      (∀ e, osLstat o (.val ⟨isb, np⟩) = .error e → B = H e) ∧
      (∀ s, osLstat o (.val ⟨isb, np⟩) = .ok s → sIsLnk s.mode = false →
        m.strict = true → (pc ≠ 0 ∨ tr = true) → sIsDir s.mode = false → B = H (osErr 20 ⟨isb, np⟩)) ∧
      (∀ s, osLstat o (.val ⟨isb, np⟩) = .ok s → sIsLnk s.mode = false →
        ¬(m.strict = true ∧ (pc ≠ 0 ∨ tr = true) ∧ sIsDir s.mode = false) → B = .next (nx np)) ∧
      (∀ s p, osLstat o (.val ⟨isb, np⟩) = .ok s → sIsLnk s.mode = true →
        dictGet st.seen (some np) = some (some p) → B = .next (nx p)) ∧
      (∀ s, osLstat o (.val ⟨isb, np⟩) = .ok s → sIsLnk s.mode = true →
        dictGet st.seen (some np) = some none → m.strict = true → B = H (osErr 40 ⟨isb, np⟩)) ∧
      (∀ s, osLstat o (.val ⟨isb, np⟩) = .ok s → sIsLnk s.mode = true →
        dictGet st.seen (some np) = some none → m.strict = false → B = .next (nx np)) ∧
      (∀ s e, osLstat o (.val ⟨isb, np⟩) = .ok s → sIsLnk s.mode = true →
        dictGet st.seen (some np) = none → osReadlink o (.val ⟨isb, np⟩) = .error e → B = H e) ∧
      (∀ s t, osLstat o (.val ⟨isb, np⟩) = .ok s → sIsLnk s.mode = true →
        dictGet st.seen (some np) = none → osReadlink o (.val ⟨isb, np⟩) = .ok t →
        B = .next { rest := (t.s.splitOn 47).map some ++ none :: some np :: r,
                    pc := pc + (t.s.splitOn 47).length,
                    path := if t.s.head? = some 47 then [47] else st.path,
                    seen := dictSet st.seen (some np) none }))

theorem pxRpBodySpec_proven : PxRpBodySpec := by
  intro o m isb tr st
  simp only
  have hpc : st.pc ≠ 0 → (st.pc == 0) = false := fun h => by simpa using h
  refine ⟨fun h => by simp [rpBody, h], fun h hr => by simp [rpBody, hpc h, hr],
    fun h hr => by simp [rpBody, hpc h, hr], fun k r h hr => by simp [rpBody, hpc h, hr],
    fun name r h hr hn => ?_, fun r h hr hp => ?_, fun r p q h hr hp hq => ?_,
    fun name r h hr h1 h2 h3 => ?_⟩
  · have : (name.isEmpty || name == [46]) = true := by
      rcases hn with rfl | rfl <;> rfl
    simp [rpBody, hpc h, hr, this]
  · have : rfind 47 st.path < 0 := by rw [rfind_none _ hp]; omega
    simp [rpBody, hpc h, hr, this]
  · have hrf := rfind_last p q hq
    have : ¬rfind 47 st.path < 0 := by rw [hp, hrf]; omega
    have ht : st.path.take (rfind 47 st.path).toNat = p := by
      rw [hp, hrf]; simp
    simp only [rpBody, hpc h, hr, Bool.false_eq_true, if_false, List.isEmpty_nil, Bool.true_or,
      beq_self_eq_true, Bool.or_true, this, ht]
    simp [List.isEmpty_iff]
  · have hc1 : (name.isEmpty || name == [46]) = false := by
      cases name with
      | nil => exact absurd rfl h1
      | cons x t => simpa using h2
    have hc2 : (name == [46, 46]) = false := by simpa using h3
    have hnp : (if (st.path == [47]) = true then st.path ++ name else st.path ++ [47] ++ name) =
        pxNewpath st.path name := by
      unfold pxNewpath
      by_cases hp : st.path = [47] <;> simp [hp]
    have base : rpBody o m isb tr st =
        match rpTry o m isb tr (st.pc - 1) st.seen (pxNewpath st.path name) with
        | .error e =>
          if m.ign e then
            if m.abl && st.pc - 1 != 0 then .done (.error e)
            else .next { st with rest := r, pc := st.pc - 1, path := pxNewpath st.path name }
          else .done (.error e)
        | .ok (.cont p) => .next { st with rest := r, pc := st.pc - 1, path := p }
        | .ok (.link target) =>
          .next { rest := (target.splitOn 47).map some ++ none :: some (pxNewpath st.path name) :: r,
                  pc := st.pc - 1 + (target.splitOn 47).length,
                  path := if startsWithL target [47] then [47] else st.path,
                  seen := dictSet st.seen (some (pxNewpath st.path name)) none } := by
      (simp only [rpBody, hpc h, hr, hc1, hc2, Bool.false_eq_true, if_false, hnp]) <;> rfl
    rw [base]
    have hH : ∀ e, (if m.ign e = true then
          (if (m.abl && st.pc - 1 != 0) = true then RpNext.done (.error e)
           else .next { st with rest := r, pc := st.pc - 1, path := pxNewpath st.path name })
        else .done (.error e)) =
        (if m.ign e = true then (if m.abl = true ∧ st.pc - 1 ≠ 0 then .done (.error e)
          else .next { st with rest := r, pc := st.pc - 1, path := pxNewpath st.path name })
        else .done (.error e)) := by
      intro e
      cases hm : m.abl <;> by_cases hp : st.pc - 1 = 0 <;> simp [hm, hp]
    refine ⟨fun e he => ?_, fun s hs hl hst hpc' hd => ?_, fun s hs hl hn => ?_, fun s p hs hl hg => ?_,
      fun s hs hl hg hst => ?_, fun s hs hl hg hst => ?_, fun s e hs hl hg he => ?_,
      fun s t hs hl hg ht => ?_⟩
    · simp only [rpTry, he, bind, Except.bind]
      exact hH e
    · have : (m.strict && (st.pc - 1 != 0 || tr) && !sIsDir s.mode) = true := by
        simp only [hst, hd, Bool.true_and, Bool.not_false, Bool.and_true, Bool.or_eq_true, bne_iff_ne]
        exact hpc'
      simp only [rpTry, hs, hl, this, bind, Except.bind, Bool.not_false, if_true]
      exact hH _
    · have : (m.strict && (st.pc - 1 != 0 || tr) && !sIsDir s.mode) = false := by
        cases h1 : m.strict <;> cases h2 : sIsDir s.mode <;> simp_all
      simp [rpTry, hs, hl, this, bind, Except.bind, pure, Except.pure]
    · simp [rpTry, hs, hl, hg, bind, Except.bind, pure, Except.pure]
    · simp only [rpTry, hs, hl, hg, hst, bind, Except.bind, Bool.not_true, Bool.false_eq_true, if_false,
        if_true]
      exact hH _
    · simp [rpTry, hs, hl, hg, hst, bind, Except.bind, pure, Except.pure]
    · simp only [rpTry, hs, hl, hg, he, bind, Except.bind, Bool.not_true, Bool.false_eq_true, if_false]
      exact hH e
    · simp [rpTry, hs, hl, hg, ht, bind, Except.bind, pure, Except.pure, startsWith_slash]

/-! ### The loop -/

/-- The loop runs pass after pass: no fuel is the model's limit, never a Python outcome; a pass that
ends gives the result, one that continues hands its state to the next; and more fuel never
changes a result that did not run out of it. -/
def PxRpLoopRun : Prop :=
  ∀ (o : PxOs) (m : RpMode) (isb tr : Bool) (st : RpSt) (n : Nat),
    rpLoop o m isb tr 0 st = .error .modelFuel ∧
    rpLoop o m isb tr (n + 1) st = (match rpBody o m isb tr st with
      | .done r => r
      | .next st' => rpLoop o m isb tr n st') ∧
    (rpLoop o m isb tr n st ≠ .error .modelFuel → ∀ k, rpLoop o m isb tr (n + k) st = rpLoop o m isb tr n st)

theorem rpLoop_mono (o : PxOs) (m : RpMode) (isb tr : Bool) : ∀ n st,
    rpLoop o m isb tr n st ≠ .error .modelFuel → ∀ k, rpLoop o m isb tr (n + k) st = rpLoop o m isb tr n st
  | 0, st, h, _ => absurd rfl h
  | n + 1, st, h, k => by
    rw [show n + 1 + k = (n + k) + 1 by omega]
    simp only [rpLoop] at h ⊢
    cases hb : rpBody o m isb tr st with
    | done r => rfl
    | next st' =>
      rw [hb] at h
      exact rpLoop_mono o m isb tr n st' h k

theorem pxRpLoopRun_proven : PxRpLoopRun := fun o m isb tr st n =>
  ⟨rfl, rfl, rpLoop_mono o m isb tr n st⟩

/-! ### `realpath` -/

theorem rpMode_other_true : rpMode (.other (.ok true)) = .ok ⟨fun _ => false, true, false⟩ := rfl

/-- The `strict` dispatch of `Lib/posixpath.py:403-410`: `ALLOW_MISSING` ignores
`FileNotFoundError`, `ALL_BUT_LAST` too (and re-raises it before the last part), a true `strict`
ignores nothing, a false one every `OSError`; the error of `bool(strict)` is raised. Then
`realpath` passes on the error of `os.fspath`, then of the dispatch, then (for a path not starting
with `/`) of `os.getcwdb()`/`os.getcwd()`, and runs the loop (`PxRpBodySpec`, `PxRpLoopRun`) from
the parts of the path stripped of trailing `/`s, split at `/`, with `path` `/` or the working
directory, `seen` empty, and the trailing-`/` flag. -/
def PxRealpathSpec : Prop :=
  PxPathConvSpec ∧ PxRpBodySpec ∧ PxRpLoopRun ∧
  rpMode .allowMissing = .ok ⟨isFNF, true, false⟩ ∧
  rpMode .allButLast = .ok ⟨isFNF, true, true⟩ ∧
  (∀ e, rpMode (.other (.error e)) = .error e) ∧
  rpMode (.other (.ok true)) = .ok ⟨fun _ => false, true, false⟩ ∧
  rpMode (.other (.ok false)) = .ok ⟨isOSErr, false, false⟩ ∧
  (∀ f p, rpInit f p = RpSt.mk (((rstrip isSepP f).splitOn 47).map some)
    ((rstrip isSepP f).splitOn 47).length p []) ∧
  ∀ (o : PxOs) (a : PathArg) (strict : Strict),
    (∀ e, fspath a = .error e → realpathPx o a strict = .error e) ∧
    (∀ f e, fspath a = .ok f → rpMode strict = .error e → realpathPx o a strict = .error e) ∧
    (∀ f m, fspath a = .ok f → rpMode strict = .ok m → f.s.head? = some 47 →
      realpathPx o a strict =
        (rpLoop o m f.isb (f.s.getLast? == some 47) o.fuel (rpInit f.s [47])).map (⟨f.isb, ·⟩)) ∧
    (∀ f m, fspath a = .ok f → rpMode strict = .ok m → f.s.head? ≠ some 47 → f.isb = true →
      realpathPx o a strict = o.cwdb.bind fun c =>
        (rpLoop o m f.isb (f.s.getLast? == some 47) o.fuel (rpInit f.s c)).map (⟨f.isb, ·⟩)) ∧
    (∀ f m, fspath a = .ok f → rpMode strict = .ok m → f.s.head? ≠ some 47 → f.isb = false →
      realpathPx o a strict = (o.cwdb.bind fsdec).bind fun c =>
        (rpLoop o m f.isb (f.s.getLast? == some 47) o.fuel (rpInit f.s c)).map (⟨f.isb, ·⟩))

theorem pxRealpathSpec_proven : PxRealpathSpec := by
  refine ⟨pxPathConvSpec_proven, pxRpBodySpec_proven, pxRpLoopRun_proven, rfl, rfl, fun e => rfl, rfl,
    rfl, fun f p => rfl, fun o a strict => ⟨fun e h => ?_, fun f e h hm => ?_, fun f m h hm hs => ?_,
    fun f m h hm hs hb => ?_, fun f m h hm hs hb => ?_⟩⟩
  · simp [realpathPx, h, bind, Except.bind]
  · simp [realpathPx, h, hm, bind, Except.bind]
  · have : startsWithL f.s [47] = true := by rw [startsWith_slash]; simp [hs]
    simp only [realpathPx, h, hm, this, bind, Except.bind, if_true, pure, Except.pure, Except.map]
  · have : startsWithL f.s [47] = false := by rw [startsWith_slash]; simp [hs]
    simp only [realpathPx, h, hm, this, bind, Except.bind, Bool.false_eq_true, if_false, cwdOf, hb,
      if_true, pure, Except.pure, Except.map]
  · have : startsWithL f.s [47] = false := by rw [startsWith_slash]; simp [hs]
    simp only [realpathPx, h, hm, this, bind, Except.bind, Bool.false_eq_true, if_false, cwdOf, hb,
      pure, Except.pure, Except.map, getcwd]

/-! ### What the loop does on small file systems

Each statement holds on every file system that answers the named calls as stated, whatever it says
about any other path, for a `str` and a `bytes` argument alike. -/

theorem fsenc_l : fsenc [47, 108] = .ok [47, 108] := by decide +kernel
theorem fsenc_a : fsenc [47, 97] = .ok [47, 97] := by decide +kernel
theorem fsenc_ab : fsenc [47, 97, 47, 98] = .ok [47, 97, 47, 98] := by decide +kernel
theorem fsenc_f : fsenc [47, 102] = .ok [47, 102] := by decide +kernel
theorem fsdec_l : fsdec [108] = .ok [108] := by decide +kernel

theorem lstat_val (o : PxOs) (isb : Bool) (p : List Nat) (hp : fsenc p = .ok p) (h0 : 0 ∉ p) :
    osLstat o (.val ⟨isb, p⟩) = match o.lstat p with
      | .ok s => .ok s
      | .error n => .error (osErr n ⟨isb, p⟩) := by
  cases isb <;> simp [osLstat, pathConv, fspath, hp, h0, bind, Except.bind, pure, Except.pure] <;> rfl

theorem rpInit_l : rpInit [47, 108] [47] = ⟨[some [], some [108]], 2, [47], []⟩ := rfl
theorem rpInit_a : rpInit [47, 97] [47] = ⟨[some [], some [97]], 2, [47], []⟩ := rfl
theorem rpInit_ab : rpInit [47, 97, 47, 98] [47] = ⟨[some [], some [97], some [98]], 3, [47], []⟩ := rfl
theorem rpInit_f : rpInit [47, 102] [47] = ⟨[some [], some [102]], 2, [47], []⟩ := rfl
theorem rpInit_fs : rpInit [47, 102, 47] [47] = ⟨[some [], some [102]], 2, [47], []⟩ := rfl
theorem splitOn_l : [108].splitOn 47 = [[108]] := rfl

theorem realpath_abs (o : PxOs) (isb : Bool) (s : List Nat) (strict : Strict) (m : RpMode)
    (hm : rpMode strict = .ok m) (hs : s.head? = some 47) :
    realpathPx o (.val ⟨isb, s⟩) strict =
      (rpLoop o m isb (s.getLast? == some 47) o.fuel (rpInit s [47])).map (⟨isb, ·⟩) :=
  (pxRealpathSpec_proven.2.2.2.2.2.2.2.2.2 o (.val ⟨isb, s⟩) strict).2.2.1 ⟨isb, s⟩ m rfl hm hs

/-- A symlink to itself (`/l` -> `l`): `realpath('/l')` gives `/l`; `strict=True` and
`ALLOW_MISSING` raise `OSError(ELOOP, ..., '/l')`. -/
def PxRealpathSelfLoop : Prop :=
  ∀ (o : PxOs) (isb : Bool) (s : PxStat), 4 ≤ o.fuel → sIsLnk s.mode = true →
    o.lstat [47, 108] = .ok s → o.readlink [47, 108] = .ok [108] →
    realpathPx o (.val ⟨isb, [47, 108]⟩) (.other (.ok false)) = .ok ⟨isb, [47, 108]⟩ ∧
    realpathPx o (.val ⟨isb, [47, 108]⟩) (.other (.ok true)) = .error (osErr 40 ⟨isb, [47, 108]⟩) ∧
    realpathPx o (.val ⟨isb, [47, 108]⟩) .allowMissing = .error (osErr 40 ⟨isb, [47, 108]⟩)

theorem pxRealpathSelfLoop_proven : PxRealpathSelfLoop := by
  intro o isb s hf hl h1 h2
  obtain ⟨k, hk⟩ : ∃ k, o.fuel = k + 4 := ⟨o.fuel - 4, by omega⟩
  have hls := lstat_val o isb [47, 108] fsenc_l (by decide)
  rw [h1] at hls
  simp only at hls
  have hrl : osReadlink o (.val ⟨isb, [47, 108]⟩) = .ok ⟨isb, [108]⟩ := by
    cases isb <;> simp [osReadlink, pathConv, fspath, fsenc_l, h2, fsdec_l, bind, Except.bind, pure,
      Except.pure]
  refine ⟨?_, ?_, ?_⟩ <;>
  · rw [realpath_abs _ _ _ _ _ rfl rfl, hk]
    simp only [rpInit_l, rpInit_a, rpInit_ab, rpInit_f, rpInit_fs]
    simp (config := { decide := true }) [Except.map, splitOn_l, startsWithL, rpLoop, rpBody, rpTry,
      hls, hrl, hl, dictGet, dictSet, pxNewpath, bind, Except.bind, pure, Except.pure, isFNF, osErr]

/-- `ALL_BUT_LAST` and `ALLOW_MISSING`, with `/a` and `/a/b` missing: `realpath('/a/b')` under
`ALL_BUT_LAST` (and under `strict=True`) raises the `FileNotFoundError` of `/a`; under
`ALLOW_MISSING` it is `/a/b`; and `realpath('/a')` under `ALL_BUT_LAST` is `/a`, the last part being
allowed to be missing. -/
def PxRealpathAllButLast : Prop :=
  ∀ (o : PxOs) (isb : Bool), 4 ≤ o.fuel → o.lstat [47, 97] = .error 2 → o.lstat [47, 97, 47, 98] = .error 2 →
    realpathPx o (.val ⟨isb, [47, 97, 47, 98]⟩) .allButLast = .error (osErr 2 ⟨isb, [47, 97]⟩) ∧
    realpathPx o (.val ⟨isb, [47, 97, 47, 98]⟩) (.other (.ok true)) = .error (osErr 2 ⟨isb, [47, 97]⟩) ∧
    realpathPx o (.val ⟨isb, [47, 97, 47, 98]⟩) .allowMissing = .ok ⟨isb, [47, 97, 47, 98]⟩ ∧
    realpathPx o (.val ⟨isb, [47, 97]⟩) .allButLast = .ok ⟨isb, [47, 97]⟩

theorem pxRealpathAllButLast_proven : PxRealpathAllButLast := by
  intro o isb hf h1 h2
  obtain ⟨k, hk⟩ : ∃ k, o.fuel = k + 4 := ⟨o.fuel - 4, by omega⟩
  have hl1 := lstat_val o isb [47, 97] fsenc_a (by decide)
  have hl2 := lstat_val o isb [47, 97, 47, 98] fsenc_ab (by decide)
  rw [h1] at hl1
  simp only at hl1
  rw [h2] at hl2
  simp only at hl2
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · rw [realpath_abs _ _ _ _ _ rfl rfl, hk]
    simp only [rpInit_l, rpInit_a, rpInit_ab, rpInit_f, rpInit_fs]
    simp (config := { decide := true }) [Except.map, splitOn_l, startsWithL, rpLoop, rpBody, rpTry,
      hl1, hl2, dictGet, dictSet, pxNewpath, bind, Except.bind, pure, Except.pure, isFNF, osErr, errnoCls]

/-- A trailing `/` after a regular file (`/f/`, `S_IFMT` `0o100000`): `strict=True` raises
`NotADirectoryError` for `/f` (new in 3.15), while `realpath('/f/')` is `/f` and
`realpath('/f', strict=True)` is `/f`. -/
def PxRealpathTrailing : Prop :=
  ∀ (o : PxOs) (isb : Bool) (s : PxStat), 3 ≤ o.fuel → fmtBits s.mode = 8 → o.lstat [47, 102] = .ok s →
    realpathPx o (.val ⟨isb, [47, 102, 47]⟩) (.other (.ok true)) = .error (osErr 20 ⟨isb, [47, 102]⟩) ∧
    realpathPx o (.val ⟨isb, [47, 102, 47]⟩) (.other (.ok false)) = .ok ⟨isb, [47, 102]⟩ ∧
    realpathPx o (.val ⟨isb, [47, 102]⟩) (.other (.ok true)) = .ok ⟨isb, [47, 102]⟩

theorem pxRealpathTrailing_proven : PxRealpathTrailing := by
  intro o isb s hf hm h1
  obtain ⟨k, hk⟩ : ∃ k, o.fuel = k + 3 := ⟨o.fuel - 3, by omega⟩
  have hl := lstat_val o isb [47, 102] fsenc_f (by decide)
  rw [h1] at hl
  simp only at hl
  have hn : sIsLnk s.mode = false := by simp [sIsLnk, hm]
  have hd : sIsDir s.mode = false := by simp [sIsDir, hm]
  refine ⟨?_, ?_, ?_⟩ <;>
  · rw [realpath_abs _ _ _ _ _ rfl rfl, hk]
    simp only [rpInit_l, rpInit_a, rpInit_ab, rpInit_f, rpInit_fs]
    simp (config := { decide := true }) [Except.map, splitOn_l, startsWithL, rpLoop, rpBody, rpTry,
      hl, hn, hd, dictGet, dictSet, pxNewpath, bind, Except.bind, pure, Except.pure, osErr]

/-- `realpath` in full: `PxRealpathSpec` and the three small file systems. -/
def PxRealpathFull : Prop :=
  PxRealpathSpec ∧ PxRealpathSelfLoop ∧ PxRealpathAllButLast ∧ PxRealpathTrailing

theorem pxRealpathFull_proven : PxRealpathFull :=
  ⟨pxRealpathSpec_proven, pxRealpathSelfLoop_proven, pxRealpathAllButLast_proven, pxRealpathTrailing_proven⟩

/-! ### `ismount` -/

/-- `join(path, '..')`, `JoinLaw` with a second part not starting with `/`. -/
def pxParent (s : List Nat) : List Nat := pxJoinRel s [46, 46]

/-- `posixpath.ismount(path)`: `os.lstat(path)` (`PxPathConvSpec`) first; its `OSError` or
`ValueError` (including the `ValueError` of a NUL byte and the `UnicodeEncodeError` of a `str`, and
those raised by `__fspath__`) give `False`, any other error (the `TypeError` of a non-path) is
raised; a symlink is not a mount point; else, with `parent` the path joined with `..`, the
`os.lstat` of `parent`, or on its `OSError` of `realpath(parent)` (whose error is raised), with an
`OSError` there giving `False`; the result is whether the two `st_dev` differ or the two `st_ino`
are equal. -/
def PxIsmountSpec : Prop :=
  PxPathConvSpec ∧ PxRealpathSpec ∧
  ∀ (o : PxOs) (a : PathArg),
    (∀ e, osLstat o a = .error e → ismountPx o a = if isOSErr e || isValErr e then .ok false else .error e) ∧
    (∀ s1, osLstat o a = .ok s1 → sIsLnk s1.mode = true → ismountPx o a = .ok false) ∧
    (∀ s1 e, osLstat o a = .ok s1 → sIsLnk s1.mode = false → fspath a = .error e →
      ismountPx o a = .error e) ∧
    (∀ s1 v, osLstat o a = .ok s1 → sIsLnk s1.mode = false → fspath a = .ok v →
      let parent : PV := ⟨v.isb, pxParent v.s⟩
      (∀ s2, osLstat o (.val parent) = .ok s2 → ismountPx o a = .ok (s1.dev != s2.dev || s1.ino == s2.ino)) ∧
      (∀ e, osLstat o (.val parent) = .error e → isOSErr e = false → ismountPx o a = .error e) ∧
      (∀ e, osLstat o (.val parent) = .error e → isOSErr e = true →
        (∀ e', realpathPx o (.val parent) (.other (.ok false)) = .error e' → ismountPx o a = .error e') ∧
        (∀ q, realpathPx o (.val parent) (.other (.ok false)) = .ok q →
          (∀ s2, osLstat o (.val q) = .ok s2 → ismountPx o a = .ok (s1.dev != s2.dev || s1.ino == s2.ino)) ∧
          (∀ e', osLstat o (.val q) = .error e' →
            ismountPx o a = if isOSErr e' then .ok false else .error e'))))

theorem pxIsmountSpec_proven : PxIsmountSpec := by
  refine ⟨pxPathConvSpec_proven, pxRealpathSpec_proven, fun o a => ⟨fun e he => ?_, fun s1 h hl => ?_,
    fun s1 e h hl hf => ?_, fun s1 v h hl hf => ?_⟩⟩
  · simp only [ismountPx, he]
  · simp [ismountPx, h, hl]
  · simp [ismountPx, h, hl, hf, bind, Except.bind]
  · obtain ⟨isb, sv⟩ := v
    have hj : ∀ b, joinP (.val ⟨b, sv⟩) [.val ⟨b, [46, 46]⟩] = .ok ⟨b, pxParent sv⟩ := fun b =>
      join_rel b sv [46, 46] (by simp)
    simp only
    refine ⟨fun s2 h2 => ?_, fun e h2 he => ?_, fun e h2 he => ⟨fun e' hr => ?_, fun q hr => ⟨fun s2 h3 => ?_,
      fun e' h3 => ?_⟩⟩⟩ <;> unfold ismountPx <;> rw [h] <;> simp only [hl, Bool.false_eq_true, if_false]
    · cases isb <;> simp [hf, hj, h2, bind, Except.bind, pure, Except.pure]
    · cases isb <;> simp [hf, hj, h2, he, bind, Except.bind]
    · cases isb <;> simp [hf, hj, h2, he, hr, bind, Except.bind]
    · cases isb <;> simp [hf, hj, h2, he, hr, h3, bind, Except.bind, pure, Except.pure]
    · cases he' : isOSErr e' <;> cases isb <;>
        simp [hf, hj, h2, he, hr, h3, he', bind, Except.bind, pure, Except.pure]

end PyLean.TextLibs.Path
