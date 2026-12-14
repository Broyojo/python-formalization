import PyLean.TextLibs.PathNtSplit

/-! `ntpath._isreservedname`, `isreserved`, `abspath` (the Linux fallback) and `ismount`, whole bodies. -/

namespace PyLean.TextLibs.Path

open PyLean

set_option linter.unusedSimpArgs false

/-! ### `_isreservedname` -/

/-- The DOS device names: `CON`, `PRN`, `AUX`, `NUL`, `CONIN$`, `CONOUT$`, and `COM` and `LPT` with a
digit `1`-`9` or a superscript `¹`, `²`, `³`. -/
def ntDeviceNames : List String :=
  ["CON", "PRN", "AUX", "NUL", "CONIN$", "CONOUT$",
   "COM1", "COM2", "COM3", "COM4", "COM5", "COM6", "COM7", "COM8", "COM9", "COM¹", "COM²", "COM³",
   "LPT1", "LPT2", "LPT3", "LPT4", "LPT5", "LPT6", "LPT7", "LPT8", "LPT9", "LPT¹", "LPT²", "LPT³"]

/-- A reserved character: an ASCII control character (0-31) or one of `"*:<>?|/\`. -/
def ntBadChar (c : Nat) : Prop := c < 32 ∨ c ∈ [34, 42, 58, 60, 62, 63, 124, 47, 92]

/-- `_isreservedname(name)` for every `str`: a name ending in a dot or space is reserved unless it
is `.` or `..`; otherwise one with a reserved character is; otherwise it is reserved when the part
before its first dot, without trailing spaces, upper-cased by `str.upper` (whose error, for a
string too long to exist, it passes on), is a device name. -/
def NtIsreservednameSpec : Prop :=
  ∀ name : List Nat,
    ((name.getLast? = some 46 ∨ name.getLast? = some 32) →
      isreservednameNt name = .ok (decide (name ≠ [46] ∧ name ≠ [46, 46]))) ∧
    (¬(name.getLast? = some 46 ∨ name.getLast? = some 32) → (∃ c ∈ name, ntBadChar c) →
      isreservednameNt name = .ok true) ∧
    (∀ pre post base sp, ¬(name.getLast? = some 46 ∨ name.getLast? = some 32) →
      (∀ c ∈ name, ¬ntBadChar c) →
      name = pre ++ post → 46 ∉ pre → (post = [] ∨ post.head? = some 46) →
      pre = base ++ sp → (∀ c ∈ sp, c = 32) → base.getLast? ≠ some 32 →
      isreservednameNt name =
        (UnicodeObj.unicodeUpper base).map fun u => decide (u ∈ ntDeviceNames.map asc))

theorem reservedChars_iff (c : Nat) : reservedChars.contains c = true ↔ ntBadChar c := by
  simp only [reservedChars, ntBadChar, List.contains_iff_mem, List.mem_append, List.mem_range]

theorem reservedNames_eq : reservedNames = ntDeviceNames.map asc := by decide

theorem takeWhile_pre (pre post : List Nat) (h1 : 46 ∉ pre) (h2 : post = [] ∨ post.head? = some 46) :
    (pre ++ post).takeWhile (· != 46) = pre := by
  rw [List.takeWhile_append_of_pos (by intro a ha; simp only [bne_iff_ne, ne_eq]; intro h; subst h; exact h1 ha)]
  rcases h2 with h | h
  · subst h; simp
  · match post, h with
    | x :: t, h =>
      simp only [List.head?_cons, Option.some.injEq] at h
      subst h
      simp

theorem rstrip_append (q : Nat → Bool) (base sp : List Nat) (h1 : ∀ c ∈ sp, q c = true)
    (h2 : ∀ c, base.getLast? = some c → q c = false) : rstrip q (base ++ sp) = base := by
  unfold rstrip
  rw [List.reverse_append, List.dropWhile_append_of_pos (by intro a ha; exact h1 a (List.mem_reverse.1 ha))]
  cases hb : base.reverse with
  | nil =>
    have : base = [] := by simpa using hb
    simp [this]
  | cons x xs =>
    have hx : base.getLast? = some x := by
      rw [← List.head?_reverse, hb]; rfl
    rw [List.dropWhile_cons_of_neg (by simp [h2 x hx])]
    rw [← hb, List.reverse_reverse]

theorem ntIsreservednameSpec_proven : NtIsreservednameSpec := by
  intro name
  refine ⟨fun h => ?_, fun h hc => ?_, fun pre post base sp h hc e1 h1 h2 e2 h3 h4 => ?_⟩
  · have : (name.getLast? == some 46 || name.getLast? == some 32) = true := by
      rcases h with h | h <;> simp [h]
    simp only [isreservednameNt, this, if_true]
    congr 1
    by_cases a : name = [46] <;> by_cases b : name = [46, 46] <;> simp [a, b]
  · have : (name.getLast? == some 46 || name.getLast? == some 32) = false := by
      simp only [not_or] at h
      simp [h.1, h.2]
    have hany : name.any reservedChars.contains = true := by
      obtain ⟨c, hm, hb⟩ := hc
      exact List.any_eq_true.2 ⟨c, hm, (reservedChars_iff c).2 hb⟩
    simp [isreservednameNt, this, hany]
  · have : (name.getLast? == some 46 || name.getLast? == some 32) = false := by
      simp only [not_or] at h
      simp [h.1, h.2]
    have hany : name.any reservedChars.contains = false := by
      rw [Bool.eq_false_iff]
      intro ha
      obtain ⟨c, hm, hb⟩ := List.any_eq_true.1 ha
      exact hc c hm ((reservedChars_iff c).1 hb)
    have hb : rstrip (· == 32) (name.takeWhile (· != 46)) = base := by
      rw [e1, takeWhile_pre pre post h1 h2, e2]
      apply rstrip_append
      · intro c hc'; simp [h3 c hc']
      · intro c hc'; rw [hc'] at h4; simp only [ne_eq, Option.some.injEq] at h4; simpa using h4
    simp only [isreservednameNt, this, hany, Bool.false_eq_true, if_false, hb, reservedNames_eq]
    cases UnicodeObj.unicodeUpper base <;> simp [bind, Except.bind, pure, Except.pure, Except.map]

/-! ### `isreserved` -/

theorem anyReserved_true (l : List (List Nat)) :
    anyReserved l = .ok true ↔ ∃ pre c post, l = pre ++ c :: post ∧
      (∀ x ∈ pre, isreservednameNt x = .ok false) ∧ isreservednameNt c = .ok true := by
  induction l with
  | nil => simp [anyReserved]
  | cons x r ih =>
    cases hx : isreservednameNt x with
    | error e =>
      simp only [anyReserved, hx, bind, Except.bind, reduceCtorEq, false_iff]
      rintro ⟨pre, c, post, he, hp, hc⟩
      cases pre with
      | nil => simp at he; obtain ⟨rfl, _⟩ := he; rw [hx] at hc; cases hc
      | cons y pre => simp at he; obtain ⟨rfl, _⟩ := he; rw [hp _ (by simp)] at hx; cases hx
    | ok b =>
      cases b with
      | true =>
        simp only [anyReserved, hx, bind, Except.bind, if_true, pure, Except.pure, true_iff]
        exact ⟨[], x, r, rfl, by simp, hx⟩
      | false =>
        simp only [anyReserved, hx, bind, Except.bind, Bool.false_eq_true, if_false]
        rw [ih]
        constructor
        · rintro ⟨pre, c, post, he, hp, hc⟩
          refine ⟨x :: pre, c, post, by simp [he], ?_, hc⟩
          intro y hy
          rcases List.mem_cons.1 hy with rfl | hy
          · exact hx
          · exact hp y hy
        · rintro ⟨pre, c, post, he, hp, hc⟩
          cases pre with
          | nil => simp at he; obtain ⟨rfl, _⟩ := he; rw [hx] at hc; cases hc
          | cons y pre =>
            simp at he
            obtain ⟨rfl, he⟩ := he
            exact ⟨pre, c, post, he, fun z hz => hp z (by simp [hz]), hc⟩

theorem anyReserved_false (l : List (List Nat)) :
    anyReserved l = .ok false ↔ ∀ x ∈ l, isreservednameNt x = .ok false := by
  induction l with
  | nil => simp [anyReserved]
  | cons x r ih =>
    cases hx : isreservednameNt x with
    | error e =>
      simp only [anyReserved, hx, bind, Except.bind, reduceCtorEq, false_iff]
      intro h
      have := h x (by simp)
      rw [hx] at this
      cases this
    | ok b =>
      cases b with
      | true =>
        simp only [anyReserved, hx, bind, Except.bind, if_true, pure, Except.pure]
        simp only [Except.ok.injEq, Bool.true_eq_false, false_iff]
        intro h
        have := h x (by simp)
        rw [hx] at this
        cases this
      | false =>
        simp only [anyReserved, hx, bind, Except.bind, Bool.false_eq_true, if_false]
        rw [ih]
        simp [hx]

theorem anyReserved_error (l : List (List Nat)) (e : PyExc) :
    anyReserved l = .error e ↔ ∃ pre c post, l = pre ++ c :: post ∧
      (∀ x ∈ pre, isreservednameNt x = .ok false) ∧ isreservednameNt c = .error e := by
  induction l with
  | nil => simp [anyReserved]
  | cons x r ih =>
    cases hx : isreservednameNt x with
    | error e' =>
      simp only [anyReserved, hx, bind, Except.bind, Except.error.injEq]
      constructor
      · rintro rfl
        exact ⟨[], x, r, rfl, by simp, hx⟩
      · rintro ⟨pre, c, post, he, hp, hc⟩
        cases pre with
        | nil => simp at he; obtain ⟨rfl, _⟩ := he; rw [hx] at hc; cases hc; rfl
        | cons y pre => simp at he; obtain ⟨rfl, _⟩ := he; rw [hp _ (by simp)] at hx; cases hx
    | ok b =>
      cases b with
      | true =>
        simp only [anyReserved, hx, bind, Except.bind, if_true, pure, Except.pure, reduceCtorEq,
          false_iff]
        rintro ⟨pre, c, post, he, hp, hc⟩
        cases pre with
        | nil => simp at he; obtain ⟨rfl, _⟩ := he; rw [hx] at hc; cases hc
        | cons y pre => simp at he; obtain ⟨rfl, _⟩ := he; rw [hp _ (by simp)] at hx; cases hx
      | false =>
        simp only [anyReserved, hx, bind, Except.bind, Bool.false_eq_true, if_false]
        rw [ih]
        constructor
        · rintro ⟨pre, c, post, he, hp, hc⟩
          refine ⟨x :: pre, c, post, by simp [he], ?_, hc⟩
          intro y hy
          rcases List.mem_cons.1 hy with rfl | hy
          · exact hx
          · exact hp y hy
        · rintro ⟨pre, c, post, he, hp, hc⟩
          cases pre with
          | nil => simp at he; obtain ⟨rfl, _⟩ := he; rw [hx] at hc; cases hc
          | cons y pre =>
            simp at he
            obtain ⟨rfl, he⟩ := he
            exact ⟨pre, c, post, he, fun z hz => hp z (by simp [hz]), hc⟩

/-- `ntpath.isreserved`: the error of `os.fspath`; else the part after the drive and root, decoded
by `os.fsdecode` (whose error it passes on), split at `\` and `/`, is checked by `_isreservedname`
component by component from the last: the result is true at the first reserved one, false if
there is none, and the error of the first check that raises before a reserved one is found. -/
def NtIsreservedSpec : Prop :=
  ∀ a : PathArg,
    (∀ e, fspath a = .error e → isreservedNt a = .error e) ∧
    (∀ v e, fspath a = .ok v → fsdecodeV ⟨v.isb, (splitrootN v.s).2.2⟩ = .error e →
      isreservedNt a = .error e) ∧
    (∀ v s, fspath a = .ok v → fsdecodeV ⟨v.isb, (splitrootN v.s).2.2⟩ = .ok s →
      (isreservedNt a = .ok true ↔ ∃ pre c post, ((toBack s).splitOn 92).reverse = pre ++ c :: post ∧
        (∀ x ∈ pre, isreservednameNt x = .ok false) ∧ isreservednameNt c = .ok true) ∧
      (isreservedNt a = .ok false ↔ ∀ x ∈ ((toBack s).splitOn 92).reverse, isreservednameNt x = .ok false) ∧
      (∀ e, isreservedNt a = .error e ↔ ∃ pre c post, ((toBack s).splitOn 92).reverse = pre ++ c :: post ∧
        (∀ x ∈ pre, isreservednameNt x = .ok false) ∧ isreservednameNt c = .error e))

theorem ntIsreservedSpec_proven : NtIsreservedSpec := by
  intro a
  refine ⟨fun e h => ?_, fun v e h hd => ?_, fun v s h hd => ?_⟩
  · simp [isreservedNt, h, bind, Except.bind]
  · simp only [isreservedNt, h, bind, Except.bind]
    rw [hd]
  · have he : isreservedNt a = anyReserved ((toBack s).splitOn 92).reverse := by
      simp only [isreservedNt, h, bind, Except.bind]
      rw [hd]
    rw [he]
    exact ⟨anyReserved_true _, anyReserved_false _, fun e => anyReserved_error _ e⟩

/-! ### `abspath` on Linux and `ismount` -/

/-- The fallback `abspath` of `Lib/ntpath.py:519-528` on a `str` or `bytes`: an absolute path is
normalized; any other is joined to `os.getcwdb()` (for `bytes`) or `os.getcwd()` (for `str`), whose
error it passes on, and the result normalized. -/
def NtAbspathLinux : Prop :=
  ∀ (o : NtOs) (v : PV),
    (ntAbs v.s = true → abspathNt o (.val v) = .ok ⟨v.isb, normpathN v.s⟩) ∧
    (ntAbs v.s = false → v.isb = true →
      abspathNt o (.val v) = o.cwdb.bind fun c => (joinN (.val ⟨true, c⟩) [.val v]).map normpathV) ∧
    (ntAbs v.s = false → v.isb = false →
      abspathNt o (.val v) = (getcwd o).bind fun c => (joinN (.val ⟨false, c⟩) [.val v]).map normpathV)

theorem isabsN_val (v : PV) : isabsN (.val v) = .ok (ntAbs v.s) := by
  obtain ⟨b, h1, h2⟩ := (ntIsabsSpec_proven (.val v)).2 v rfl
  rw [h1]
  congr 1
  cases b <;> cases hx : ntAbs v.s <;> simp_all [NtAbsShape]

theorem ntAbspathLinux_proven : NtAbspathLinux := by
  intro o v
  refine ⟨fun h => ?_, fun h hb => ?_, fun h hb => ?_⟩
  · simp [abspathNt, fspath, isabsN_val, h, bind, Except.bind, pure, Except.pure, normpathV]
  · simp only [abspathNt, fspath, isabsN_val, h, hb, bind, Except.bind, pure, Except.pure,
      Bool.not_false, if_true]
    cases o.cwdb with
    | error e => rfl
    | ok c =>
      simp only
      cases joinN (.val ⟨true, c⟩) [.val v] <;> rfl
  · simp only [abspathNt, fspath, isabsN_val, h, hb, bind, Except.bind, pure, Except.pure,
      Bool.not_false, if_true, Bool.false_eq_true, if_false]
    cases getcwd o with
    | error e => rfl
    | ok c =>
      simp only
      cases joinN (.val ⟨false, c⟩) [.val v] <;> rfl

/-- Whether a path is a mount point once `abspath` has made it absolute: with a UNC or device drive
(one starting with a separator), when nothing follows the drive and root; otherwise when it has a
root and nothing follows it. A drive-letter root such as `C:\` is one; `C:` alone is not. -/
def ntMountOf (s : List Nat) : Bool :=
  let (d, r, t) := splitrootN s
  if d.head?.map isSepN == some true then t.isEmpty else !r.isEmpty && t.isEmpty

/-- `ntpath.ismount` on Linux: the error of `os.fspath`, or of `abspath` (that is, of
`os.getcwd()`/`os.getcwdb()`), else `ntMountOf` of what `abspath` returns. There is no volume
query (`_getvolumepathname` is `None`), so a path that is neither is not a mount point. -/
def NtIsmountSpec : Prop :=
  ∀ (o : NtOs) (a : PathArg),
    (∀ e, fspath a = .error e → ismountNt o a = .error e) ∧
    (∀ v, fspath a = .ok v → ismountNt o a = (abspathNt o (.val v)).map fun w => ntMountOf w.s)

theorem ntIsmountSpec_proven : NtIsmountSpec := by
  intro o a
  refine ⟨fun e h => by simp [ismountNt, h, bind, Except.bind], fun v h => ?_⟩
  simp only [ismountNt, h, bind, Except.bind]
  cases abspathNt o (.val v) with
  | error e => rfl
  | ok w =>
    simp only [Except.map, ntMountOf, pure, Except.pure]
    obtain ⟨d, r, t⟩ := splitrootN w.s
    simp only
    have hs : (bothseps (.val v)).s = [92, 47] := by
      obtain ⟨isb, s⟩ := v; cases isb <;> rfl
    rw [hs]
    cases d with
    | nil => by_cases hr : r = [] <;> by_cases ht : t = [] <;> simp [hr, ht]
    | cons c d =>
      simp only [List.isEmpty_cons, Bool.not_false, Bool.true_and, List.headD_cons, contains_seps,
        List.head?_cons, Option.map_some]
      by_cases hc : isSepN c = true <;> by_cases hr : r = [] <;> by_cases ht : t = [] <;> simp_all

end PyLean.TextLibs.Path
