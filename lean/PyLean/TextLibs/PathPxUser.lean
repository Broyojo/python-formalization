import PyLean.TextLibs.PathPxSplit
import PyLean.TextLibs.PathNtUser
import PyLean.TextLibs.PathNtVars

/-! `posixpath.expanduser` and `posixpath.expandvars`, whole bodies. -/

namespace PyLean.TextLibs.Path

open PyLean

set_option linter.unusedSimpArgs false

/-! ### `expanduser` -/

theorem fsenc_home : fsenc (asc "HOME") = .ok (asc "HOME") := by decide +kernel

theorem findFrom_user (u rest : List Nat) (hu : 47 ∉ u) (hr : rest = [] ∨ rest.head? = some 47) :
    (findFrom 47 (126 :: u ++ rest) 1).getD (126 :: u ++ rest).length = u.length + 1 := by
  have hf : ∀ c ∈ u, (c == 47) = false := by
    intro c hc
    simp only [beq_eq_false_iff_ne, ne_eq]
    intro e
    subst e
    exact hu hc
  have hidx : (u ++ rest).findIdx? (· == 47) =
      (rest.findIdx? (· == 47)).map (· + u.length) := by
    rw [List.findIdx?_append]
    have : u.findIdx? (· == 47) = none := by
      rw [List.findIdx?_eq_none_iff]
      intro c hc
      exact hf c hc
    rw [this]
    simp
  unfold findFrom
  simp only [List.cons_append, List.drop_succ_cons, List.drop_zero, hidx]
  rcases hr with rfl | hr
  · simp
  · obtain ⟨x, t, rfl⟩ : ∃ x t, rest = x :: t := by
      cases rest with
      | nil => cases hr
      | cons x t => exact ⟨x, t, rfl⟩
    simp only [List.head?_cons, Option.some.injEq] at hr
    subst hr
    simp [List.findIdx?_cons]

/-- The end of `expanduser` (`Lib/posixpath.py:278-281`) for the home `h` (a `str`): encoded with
UTF-8 and `surrogateescape` for a `bytes` path (its error passed on), stripped of trailing `/`,
followed by the rest of the path, or `/` if that is empty. -/
def pxUserFin (isb : Bool) (rest h : List Nat) : Py PV :=
  (if isb then fsenc h else .ok h).map fun uh =>
    ⟨isb, if rstrip isSepP uh ++ rest = [] then [47] else rstrip isSepP uh ++ rest⟩

/-- `posixpath.expanduser(path)` on Linux: the error of `os.fspath`; the path, of its kind, unless it
starts with `~`; else, with `u` the text after `~` up to the first `/` and `rest` what follows:
for `~` alone, `$HOME` (its bytes decoded with UTF-8 and `surrogateescape`) if it is set, else the
`pw_dir` of the current uid's password entry (decoded the same way), or the path unchanged if
there is none; for `~u`, `u` (decoded for `bytes`) is encoded again for `pwd.getpwnam`, whose
`UnicodeEncodeError` and `ValueError('embedded null byte')` are raised, and the path is returned
unchanged when no entry has that name, else the entry's `pw_dir`. The home is then `pxUserFin`. -/
def PxExpanduserSpec : Prop :=
  ∀ (o : PxOs) (a : PathArg),
    (∀ e, fspath a = .error e → expanduserPx o a = .error e) ∧
    (∀ v, fspath a = .ok v → v.s.head? ≠ some 126 → expanduserPx o a = .ok v) ∧
    (∀ v rest, fspath a = .ok v → v.s = 126 :: rest → (rest = [] ∨ rest.head? = some 47) →
      (∀ b, envData o.toNtOs (asc "HOME") = some b →
        expanduserPx o a = (fsdec b).bind (pxUserFin v.isb rest)) ∧
      (envData o.toNtOs (asc "HOME") = none → o.pwuid o.uid = none → expanduserPx o a = .ok v) ∧
      (∀ d, envData o.toNtOs (asc "HOME") = none → o.pwuid o.uid = some d →
        expanduserPx o a = (fsdec d).bind (pxUserFin v.isb rest))) ∧
    (∀ v u rest, fspath a = .ok v → v.s = 126 :: u ++ rest → u ≠ [] → 47 ∉ u →
      (rest = [] ∨ rest.head? = some 47) →
      (∀ e, fsdecodeV ⟨v.isb, u⟩ = .error e → expanduserPx o a = .error e) ∧
      (∀ n e, fsdecodeV ⟨v.isb, u⟩ = .ok n → fsenc n = .error e → expanduserPx o a = .error e) ∧
      (∀ n nb, fsdecodeV ⟨v.isb, u⟩ = .ok n → fsenc n = .ok nb → 0 ∈ nb →
        expanduserPx o a = .error (.valueError "embedded null byte")) ∧
      (∀ n nb, fsdecodeV ⟨v.isb, u⟩ = .ok n → fsenc n = .ok nb → 0 ∉ nb → o.pwnam nb = none →
        expanduserPx o a = .ok v) ∧
      (∀ n nb d, fsdecodeV ⟨v.isb, u⟩ = .ok n → fsenc n = .ok nb → 0 ∉ nb → o.pwnam nb = some d →
        expanduserPx o a = (fsdec d).bind (pxUserFin v.isb rest)))

theorem userFin_eq (isb : Bool) (rest h : List Nat) :
    (do
      let uh ← if isb then fsenc h else pure h
      let uh := rstrip isSepP uh
      let r := uh ++ rest
      return (⟨isb, if r.isEmpty then [47] else r⟩ : PV) : Py PV) = pxUserFin isb rest h := by
  unfold pxUserFin
  cases isb with
  | true =>
    simp only [if_true, bind, Except.bind, Except.map, pure, Except.pure]
    cases fsenc h with
    | error e => rfl
    | ok uh => simp [List.isEmpty_iff]
  | false => simp [Except.map, bind, Except.bind, pure, Except.pure, List.isEmpty_iff]

theorem pxExpanduserSpec_proven : PxExpanduserSpec := by
  intro o a
  have eh := environGet_of o.toNtOs _ fsenc_home
  refine ⟨fun e h => ?_, fun v h hn => ?_, fun v rest h hv hr => ?_, fun v u rest h hv hu hu' hr => ?_⟩
  · simp [expanduserPx, h, bind, Except.bind]
  · have : startsWithL v.s [126] = false := by
      cases hs : v.s with
      | nil => rfl
      | cons x t =>
        rw [hs] at hn
        have : x ≠ 126 := fun e => hn (by simp [e])
        simp [startsWithL, this]
    simp [expanduserPx, h, bind, Except.bind, this, pure, Except.pure]
  · have hi := findFrom_user [] rest (by simp) hr
    simp only [List.cons_append, List.nil_append] at hi
    rw [← hv] at hi
    have hs : startsWithL v.s [126] = true := by simp [hv, startsWithL]
    have hd : v.s.drop 1 = rest := by simp [hv]
    simp only [List.length_nil, Nat.zero_add] at hi
    refine ⟨fun b hb => ?_, fun h1 h2 => ?_, fun d h1 h2 => ?_⟩
    · simp only [expanduserPx, h, hs, hi, bind, Except.bind, Bool.not_true, Bool.false_eq_true,
        if_false, beq_self_eq_true, if_true, eh, hb, environItem]
      cases hf : fsdec b with
      | error e => simp [Except.map]
      | ok hh =>
        simp only [Except.map, Option.isNone_some, Bool.false_eq_true, if_false, pure, Except.pure]
        rw [hd, ← userFin_eq]
        rfl
    · simp [expanduserPx, h, hs, hi, bind, Except.bind, eh, h1, h2, pure, Except.pure]
    · simp only [expanduserPx, h, hs, hi, bind, Except.bind, Bool.not_true, Bool.false_eq_true,
        if_false, beq_self_eq_true, if_true, eh, h1, h2, pure, Except.pure, Option.isNone_none]
      cases hf : fsdec d with
      | error e => rfl
      | ok hh =>
        simp only
        rw [hd, ← userFin_eq]
        rfl
  · have hi := findFrom_user u rest hu' hr
    rw [← hv] at hi
    have hs : startsWithL v.s [126] = true := by simp [hv, startsWithL]
    have hne : (u.length + 1 == 1) = false := by
      cases u with
      | nil => exact absurd rfl hu
      | cons _ _ => simp
    have hname : (v.s.take (u.length + 1)).drop 1 = u := by simp [hv]
    have hd : v.s.drop (u.length + 1) = rest := by simp [hv]
    have base : expanduserPx o a =
        (fsdecodeV ⟨v.isb, u⟩).bind fun n => (getpwnam o n).bind fun
          | none => .ok v
          | some d => (fsdec d).bind (pxUserFin v.isb rest) := by
      simp only [expanduserPx, h, hs, hi, hne, hname, hd, bind, Except.bind, Bool.not_true,
        Bool.false_eq_true, if_false, pure, Except.pure]
      cases fsdecodeV ⟨v.isb, u⟩ with
      | error e => rfl
      | ok n =>
        simp only
        cases getpwnam o n with
        | error e => rfl
        | ok x =>
          cases x with
          | none => rfl
          | some d =>
            simp only
            cases fsdec d with
            | error e => rfl
            | ok hh =>
              simp only
              rw [← userFin_eq]
              rfl
    rw [base]
    refine ⟨fun e he => ?_, fun n e hn he => ?_, fun n nb hn he h0 => ?_, fun n nb hn he h0 hp => ?_,
      fun n nb d hn he h0 hp => ?_⟩
    · simp [he, Except.bind]
    · simp [hn, getpwnam, he, bind, Except.bind]
    · simp [hn, getpwnam, he, h0, bind, Except.bind]
    · simp [hn, getpwnam, he, h0, hp, bind, Except.bind, pure, Except.pure]
    · simp [hn, getpwnam, he, h0, hp, bind, Except.bind, pure, Except.pure]

/-! ### `expandvars` -/

theorem varTokP_len (look : List Nat → Py (Option (List Nat))) (c : Nat) (r rep rest : List Nat)
    (h : varTokP look c r = .ok (rep, rest)) : rest.length ≤ r.length := by
  unfold varTokP at h
  split at h
  · split at h
    · obtain ⟨_, _, h2⟩ := map_ok _ _ _ h
      simp only [Prod.mk.injEq] at h2; obtain ⟨_, rfl⟩ := h2; simp
    · split at h
      · have := braceParts_len r
        dsimp only at h
        split at h
        · simp only [Except.ok.injEq, Prod.mk.injEq] at h; obtain ⟨_, rfl⟩ := h; exact this
        · obtain ⟨_, _, h2⟩ := map_ok _ _ _ h
          simp only [Prod.mk.injEq] at h2; obtain ⟨_, rfl⟩ := h2; exact this
      · simp only [Except.ok.injEq, Prod.mk.injEq] at h; obtain ⟨_, rfl⟩ := h; simp
  · simp only [Except.ok.injEq, Prod.mk.injEq] at h; obtain ⟨_, rfl⟩ := h; simp

theorem varScanP_fuel (look : List Nat → Py (Option (List Nat))) :
    ∀ n m (s : List Nat), s.length < n → s.length < m → varScanP look n s = varScanP look m s
  | 0, _, s, h, _ => absurd h (by omega)
  | _, 0, s, _, h => absurd h (by omega)
  | n + 1, m + 1, [], _, _ => rfl
  | n + 1, m + 1, c :: r, h1, h2 => by
    simp only [varScanP]
    cases ht : varTokP look c r with
    | error e => rfl
    | ok p =>
      obtain ⟨rep, rest⟩ := p
      have := varTokP_len look c r rep rest ht
      simp only [List.length_cons] at h1 h2
      dsimp only
      rw [varScanP_fuel look n m rest (by omega) (by omega)]

/-- `sub(repl, s)` with posixpath's `_varpattern` and the lookup `look`. -/
def varExpandP (look : List Nat → Py (Option (List Nat))) (s : List Nat) : Py (List Nat) :=
  varScanP look (s.length + 1) s

theorem varExpandP_cons (look : List Nat → Py (Option (List Nat))) (c : Nat) (r : List Nat) :
    varExpandP look (c :: r) =
      (varTokP look c r).bind fun p => (varExpandP look p.2).map (p.1 ++ ·) := by
  unfold varExpandP
  simp only [List.length_cons, varScanP]
  cases ht : varTokP look c r with
  | error e => rfl
  | ok p =>
    obtain ⟨rep, rest⟩ := p
    have := varTokP_len look c r rep rest ht
    simp only [Except.bind]
    rw [varScanP_fuel look (r.length + 1) (rest.length + 1) rest (by omega) (by omega)]
    cases varScanP look (rest.length + 1) rest <;> rfl

theorem expandP_nil (look : List Nat → Py (Option (List Nat))) : varExpandP look [] = .ok [] := rfl

/-- The scan of `posixpath.expandvars`, `sub(repl, ·)` with `\$(\w+|\{[^}]*\}?)` under `re.ASCII`, for
any lookup `look` (`none` is a `KeyError`, an error is raised), each clause pinned on what follows:
any character but `$` is copied; `$name` (`name` a maximal run of ASCII `[0-9A-Za-z_]`) and `${q}`
(no `}` in `q`, `q` may be empty) give `L name m0`, the value of the name or `m0` (the whole match)
when it is unset; an unterminated `${q` is copied to the end; a `$` followed by neither a word
character nor `{` is copied. Lookups happen from the left, each before the rest is scanned, so the
first error raised wins. -/
def PxVarScanSpec : Prop :=
  ∀ look : List Nat → Py (Option (List Nat)),
    let E := varExpandP look
    let L (name m0 : List Nat) : Py (List Nat) := (look name).map (·.getD m0)
    E [] = .ok [] ∧
    (∀ c r, c ≠ 36 → E (c :: r) = (E r).map (c :: ·)) ∧
    (∀ g r, g ≠ [] → (∀ c ∈ g, isWordA c = true) → (∀ c, r.head? = some c → isWordA c = false) →
      E (36 :: g ++ r) = (L g (36 :: g)).bind fun x => (E r).map (x ++ ·)) ∧
    (∀ q r, 125 ∉ q →
      E (36 :: 123 :: q ++ 125 :: r) = (L q (36 :: 123 :: q ++ [125])).bind fun x => (E r).map (x ++ ·)) ∧
    (∀ q, 125 ∉ q → E (36 :: 123 :: q) = .ok (36 :: 123 :: q)) ∧
    (∀ d r, d ≠ 123 → isWordA d = false → E (36 :: d :: r) = (E (d :: r)).map (36 :: ·)) ∧
    E [36] = .ok [36]

theorem pxVarScanSpec_proven : PxVarScanSpec := by
  intro look
  simp only
  refine ⟨rfl, ?c1, ?c2, ?c3, ?c4, ?c5, ?c6⟩
  case c1 =>
    intro c r h1
    rw [varExpandP_cons]
    simp [varTokP, h1, Except.bind]
    try (cases varExpandP look r <;> rfl)
  case c2 =>
    intro g r hne hg hr
    rw [List.cons_append, varExpandP_cons]
    obtain ⟨g0, gs, rfl⟩ : ∃ g0 gs, g = g0 :: gs := by
      cases g with
      | nil => exact absurd rfl hne
      | cons a b => exact ⟨a, b, rfl⟩
    have h0 : isWordA g0 = true := hg g0 (by simp)
    have htw : (g0 :: gs ++ r).takeWhile isWordA = g0 :: gs := by
      rw [List.takeWhile_append_of_pos hg]
      cases r with
      | nil => simp
      | cons x t => simp [hr x rfl]
    simp only [List.cons_append] at htw ⊢
    simp only [varTokP, beq_self_eq_true, if_true, List.head?_cons, Option.map_some, h0, htw,
      varLook_eq]
    have hd : (g0 :: (gs ++ r)).drop (g0 :: gs).length = r := by simp
    rw [hd]
    simp [bind_map, Except.bind]
    cases look (g0 :: gs) <;> rfl
  case c3 =>
    intro q r hq
    rw [List.cons_append, List.cons_append, varExpandP_cons]
    have ht : (q ++ 125 :: r).takeWhile (· != 125) = q := tw_stop _ q 125 r (ne_all q 125 hq) (by decide)
    have hb : braceParts (123 :: (q ++ 125 :: r)) = (123 :: q ++ [125], r) := by
      unfold braceParts
      simp [ht]
    have hl : (123 :: (q ++ [125])).getLast? = some 125 := by rw [← List.cons_append, List.getLast?_append]; simp
    have hd : (List.drop 1 (123 :: (q ++ [125]))).dropLast = q := by simp
    simp only [varTokP, hb, varLook_eq]
    simp [isWordA, hl, hd, Except.bind]
    cases look q <;> rfl
  case c4 =>
    intro q hq
    rw [varExpandP_cons]
    have ht : q.takeWhile (· != 125) = q := tw_all _ q (ne_all q 125 hq)
    have hb : braceParts (123 :: q) = (123 :: q, []) := by
      unfold braceParts
      simp [ht]
    have hl : (123 :: q).getLast? ≠ some 125 := by
      intro h
      rcases List.mem_cons.1 (List.mem_of_getLast? h) with h | h
      · cases h
      · exact hq h
    simp only [varTokP, hb]
    simp [isWordA, hl, Except.bind, expandP_nil, Except.map]
  case c5 =>
    intro d r h1 h2
    rw [varExpandP_cons]
    simp [varTokP, h1, h2, Except.bind]
    try (cases varExpandP look (d :: r) <;> rfl)
  case c6 =>
    rw [varExpandP_cons]
    simp [varTokP, Except.bind, expandP_nil, Except.map]

/-- `posixpath.expandvars(path)` on Linux: the error of `os.fspath`; the path itself, of its kind,
when it has no `$`; else the scan of `PxVarScanSpec` over it, kind kept, with the lookup of
`os.environb[name]` for `bytes` (the environment as it is) and `os.environ[name]` for `str`, which
encodes the name with UTF-8 and `surrogateescape` (an error, such as for a lone surrogate, is raised
rather than leaving the reference) and decodes the value the same way. -/
def PxExpandvarsSpec : Prop :=
  PxVarScanSpec ∧
  ∀ (o : PxOs) (a : PathArg),
    (∀ e, fspath a = .error e → expandvarsPx o a = .error e) ∧
    (∀ v, fspath a = .ok v → 36 ∉ v.s → expandvarsPx o a = .ok v) ∧
    (∀ v, fspath a = .ok v → 36 ∈ v.s →
      expandvarsPx o a = (varExpandP (varLookup o.toNtOs v.isb) v.s).map (⟨v.isb, ·⟩)) ∧
    (∀ n, varLookup o.toNtOs true n = .ok (envData o.toNtOs n)) ∧
    (∀ n, varLookup o.toNtOs false n = (fsenc n).bind fun k =>
      match envData o.toNtOs k with
      | none => .ok none
      | some b => (fsdec b).map some)

theorem pxExpandvarsSpec_proven : PxExpandvarsSpec := by
  refine ⟨pxVarScanSpec_proven, fun o a => ⟨fun e h => ?_, fun v h h1 => ?_, fun v h h1 => ?_,
    fun n => rfl, fun n => (ntExpandvarsSpec_proven.2 o.toNtOs a).2.2.2.2 n⟩⟩
  · simp [expandvarsPx, h, bind, Except.bind]
  · simp [expandvarsPx, h, bind, Except.bind, h1, pure, Except.pure]
  · have : (!v.s.contains 36) = false := by simp [h1]
    simp only [expandvarsPx, h, bind, Except.bind, this, Bool.false_eq_true, if_false, varExpandP]
    cases varScanP (varLookup o.toNtOs v.isb) (v.s.length + 1) v.s <;> rfl

end PyLean.TextLibs.Path
