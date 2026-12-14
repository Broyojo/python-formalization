import PyLean.TextLibs.PathNtSplit

/-! `ntpath.expanduser`, whole body. -/

namespace PyLean.TextLibs.Path

open PyLean

set_option linter.unusedSimpArgs false

theorem fsenc_up : fsenc (asc "USERPROFILE") = .ok (asc "USERPROFILE") := by decide +kernel
theorem fsenc_hp : fsenc (asc "HOMEPATH") = .ok (asc "HOMEPATH") := by decide +kernel
theorem fsenc_hd : fsenc (asc "HOMEDRIVE") = .ok (asc "HOMEDRIVE") := by decide +kernel
theorem fsenc_un : fsenc (asc "USERNAME") = .ok (asc "USERNAME") := by decide +kernel

theorem environGet_of (o : NtOs) (k : List Nat) (hk : fsenc k = .ok k) :
    environGet o k = match envData o k with
      | none => (Except.ok none : Py (Option (List Nat)))
      | some b => (fsdec b).map some := by
  simp only [environGet, hk, bind, Except.bind]
  cases envData o k with
  | none => rfl
  | some b => cases fsdec b <;> rfl

/-- `userhome`, `Lib/ntpath.py:362-368`: `%USERPROFILE%` if it is set; nothing (the path is
returned as it is) if `%HOMEPATH%` is not set either; else `join(%HOMEDRIVE% or '', %HOMEPATH%)`.
Values are the environment's bytes decoded with UTF-8 and `surrogateescape`, whose error (none
for a real environment) is passed on, `%HOMEPATH%`'s before `%HOMEDRIVE%`'s. -/
def NtUserhomeSpec (o : NtOs) : Prop :=
  (∀ b, envData o (asc "USERPROFILE") = some b →
    userhomeNt o = (fsdec b).map fun h => some ⟨false, h⟩) ∧
  (envData o (asc "USERPROFILE") = none → envData o (asc "HOMEPATH") = none → userhomeNt o = .ok none) ∧
  (∀ hb, envData o (asc "USERPROFILE") = none → envData o (asc "HOMEPATH") = some hb →
    userhomeNt o = (fsdec hb).bind fun hp =>
      ((match envData o (asc "HOMEDRIVE") with
        | none => (Except.ok [] : Py (List Nat))
        | some db => fsdec db).bind fun d =>
        (joinN (.val ⟨false, d⟩) [.val ⟨false, hp⟩]).map some))

theorem ntUserhomeSpec_proven (o : NtOs) : NtUserhomeSpec o := by
  have eup := environGet_of o _ fsenc_up
  have ehp := environGet_of o _ fsenc_hp
  have ehd := environGet_of o _ fsenc_hd
  refine ⟨fun b hb => ?_, fun h1 h2 => ?_, fun hb h1 h2 => ?_⟩
  · simp only [userhomeNt, environItem, eup, hb, bind, Except.bind]
    cases fsdec b <;> rfl
  · simp [userhomeNt, eup, ehp, h1, h2, bind, Except.bind, pure, Except.pure]
  · simp only [userhomeNt, environItem, eup, ehp, ehd, h1, h2, bind, Except.bind]
    cases hd : fsdec hb with
    | error e => rfl
    | ok hp =>
      simp only [Except.map, Option.isSome_none, Bool.false_eq_true, if_false, Option.isNone_some]
      cases envData o (asc "HOMEDRIVE") with
      | none =>
        simp only [Option.getD_none, hd, pure, Except.pure]
        try (cases joinN (.val ⟨false, []⟩) [.val ⟨false, hp⟩] <;> rfl)
      | some db =>
        cases hdb : fsdec db with
        | error e => simp only [hdb]
        | ok d =>
          simp only [hdb, Option.getD_some, hd, pure, Except.pure]
          try (cases joinN (.val ⟨false, d⟩) [.val ⟨false, hp⟩] <;> rfl)

/-- The `~user` part of `expanduser`, `Lib/ntpath.py:370-384`, for a path, the index `i` after the
user name and the home `H`: with no name, `H`; else the name (decoded for `bytes`) is compared
with `%USERNAME%` (unset is `None`): equal, `H`; different, the guess `join(dirname(H), name)` is
made only when `%USERNAME%` is the last component of `H`, and otherwise the path is returned as
it is (`none`). Decoding errors are passed on. -/
def NtUserGuessSpec (o : NtOs) : Prop :=
  ∀ (path : PV) (i : Nat) (H : PV),
    (i = 1 → userGuessNt o path i H = .ok (some H)) ∧
    (i ≠ 1 → ∀ e, fsdecodeV ⟨path.isb, (path.s.take i).drop 1⟩ = .error e →
      userGuessNt o path i H = .error e) ∧
    (i ≠ 1 → ∀ t, fsdecodeV ⟨path.isb, (path.s.take i).drop 1⟩ = .ok t →
      (∀ b e, envData o (asc "USERNAME") = some b → fsdec b = .error e →
        userGuessNt o path i H = .error e) ∧
      (∀ b, envData o (asc "USERNAME") = some b → fsdec b = .ok t →
        userGuessNt o path i H = .ok (some H)) ∧
      (∀ cur, (envData o (asc "USERNAME") = none ∧ cur = none ∨
          ∃ b c, envData o (asc "USERNAME") = some b ∧ fsdec b = .ok c ∧ cur = some c ∧ c ≠ t) →
        userGuessNt o path i H = (basenameNt (.val H)).bind fun B =>
          if cur ≠ some B.s then .ok none
          else (dirnameNt (.val H)).bind fun D => (joinN (.val D) [.val ⟨false, t⟩]).map some))

theorem ntUserGuessSpec_proven (o : NtOs) : NtUserGuessSpec o := by
  have eun := environGet_of o _ fsenc_un
  intro path i H
  refine ⟨fun h => ?_, fun h e he => ?_, fun h t ht => ⟨fun b e hb he => ?_, fun b hb he => ?_, fun cur hc => ?_⟩⟩
  · subst h
    simp [userGuessNt, pure, Except.pure]
  · have : (i != 1) = true := by simpa using h
    simp only [userGuessNt, this, if_true, bind, Except.bind, he]
  · have : (i != 1) = true := by simpa using h
    simp only [userGuessNt, this, if_true, bind, Except.bind, ht, eun, hb, he, Except.map]
  · have : (i != 1) = true := by simpa using h
    simp only [userGuessNt, this, if_true, bind, Except.bind, ht, eun, hb, he, Except.map]
    simp [pure, Except.pure]
  · have : (i != 1) = true := by simpa using h
    have hcur : environGet o (asc "USERNAME") = .ok cur := by
      rw [eun]
      rcases hc with ⟨h1, rfl⟩ | ⟨b, c, h1, h2, rfl, _⟩
      · rw [h1]
      · rw [h1]; simp [h2, Except.map]
    have hne : (some t != cur) = true := by
      rcases hc with ⟨_, rfl⟩ | ⟨b, c, _, _, rfl, h3⟩
      · simp
      · simp only [bne_iff_ne, ne_eq, Option.some.injEq]; exact fun e => h3 e.symm
    simp only [userGuessNt, this, if_true, bind, Except.bind, ht, hcur, hne]
    cases basenameNt (.val H) with
    | error e => rfl
    | ok B =>
      simp only
      by_cases hb : cur = some B.s
      · subst hb
        simp only [bne_self_eq_false, Bool.false_eq_true, if_false, ne_eq, not_true_eq_false]
        cases dirnameNt (.val H) with
        | error e => rfl
        | ok D => cases joinN (.val D) [.val ⟨false, t⟩] <;> rfl
      · have : (cur != some B.s) = true := by simpa using hb
        simp [this, hb, pure, Except.pure]

theorem userScan_eq (u rest : List Nat) (hu : ∀ c ∈ u, isSepN c = false)
    (hr : ∀ c, rest.head? = some c → isSepN c = true) :
    ∀ (pre : List Nat) fuel, (126 :: pre ++ u ++ rest).length ≤ fuel + pre.length + 1 →
      userScan (126 :: pre ++ u ++ rest) (126 :: pre ++ u ++ rest).length fuel (pre.length + 1) =
        pre.length + 1 + u.length := by
  induction u with
  | nil =>
    intro pre fuel hf
    cases fuel with
    | zero =>
      simp only [userScan]
      simp
    | succ fuel =>
      cases rest with
      | nil => simp [userScan]
      | cons x t =>
        have hx := hr x rfl
        have : [92, 47].contains x = true := by rw [contains_seps]; exact hx
        have hg : (126 :: pre ++ [] ++ x :: t).getD (pre.length + 1) 0 = x := by
          simp [List.getD_eq_getElem?_getD]
        simp only [userScan, hg, this, Bool.not_true, Bool.and_false, Bool.false_eq_true, if_false]
        simp
  | cons y u ih =>
    intro pre fuel hf
    cases fuel with
    | zero => simp at hf; omega
    | succ fuel =>
      have hy := hu y (by simp)
      have hu' : ∀ c ∈ u, isSepN c = false := fun c hc => hu c (by simp [hc])
      have hg : (126 :: pre ++ y :: u ++ rest).getD (pre.length + 1) 0 = y := by
        simp [List.getD_eq_getElem?_getD]
      have hc : [92, 47].contains y = false := by rw [contains_seps]; exact hy
      have hlt : pre.length + 1 < (126 :: pre ++ y :: u ++ rest).length := by simp
      simp only [userScan, hg, hc, Bool.not_false, Bool.and_true, decide_eq_true hlt, if_true]
      have e : 126 :: pre ++ y :: u ++ rest = 126 :: (pre ++ [y]) ++ u ++ rest := by simp
      rw [e]
      have := ih hu' (pre ++ [y]) fuel (by rw [← e]; simp at hf ⊢; omega)
      have hl : (pre ++ [y]).length = pre.length + 1 := by simp
      rw [hl] at this
      simp only [List.length_cons]
      omega

/-- `ntpath.expanduser` on Linux: the error of `os.fspath`; the path, of its kind, unless it starts
with `~`; else, with `u` the text after `~` up to the first separator and `rest` what follows, the
home `H` of `NtUserhomeSpec` (none: the path as it is), then the `~user` guess of
`NtUserGuessSpec` (none: the path as it is), and the result is that home followed by `rest`,
encoded with UTF-8 and `surrogateescape` for a `bytes` path (whose error is passed on). -/
def NtExpanduserSpec : Prop :=
  ∀ o : NtOs, NtUserhomeSpec o ∧ NtUserGuessSpec o ∧
    ∀ a : PathArg,
      (∀ e, fspath a = .error e → expanduserNt o a = .error e) ∧
      (∀ v, fspath a = .ok v → v.s.head? ≠ some 126 → expanduserNt o a = .ok v) ∧
      (∀ v u rest, fspath a = .ok v → v.s = 126 :: u ++ rest → (∀ c ∈ u, isSepN c = false) →
        (∀ c, rest.head? = some c → isSepN c = true) →
        expanduserNt o a = (userhomeNt o).bind fun
          | none => .ok v
          | some H => (userGuessNt o v (u.length + 1) H).bind fun
            | none => .ok v
            | some H' =>
              if v.isb then (fsencodeV H').map fun b => ⟨true, b ++ rest⟩
              else .ok ⟨false, H'.s ++ rest⟩)

theorem ntExpanduserSpec_proven : NtExpanduserSpec := by
  intro o
  refine ⟨ntUserhomeSpec_proven o, ntUserGuessSpec_proven o, fun a =>
    ⟨fun e h => ?_, fun v h hn => ?_, fun v u rest h hv hu hr => ?_⟩⟩
  · simp [expanduserNt, h, bind, Except.bind]
  · have : (v.s.head? != some 126) = true := by simpa using hn
    simp [expanduserNt, h, bind, Except.bind, this, pure, Except.pure]
  · have hi : userScan v.s v.s.length v.s.length 1 = u.length + 1 := by
      have := userScan_eq u rest hu hr [] v.s.length
        (by rw [hv]; simp only [List.length_append, List.length_cons, List.length_nil]; omega)
      rw [hv] at this ⊢
      simp only [List.cons_append, List.nil_append, List.length_cons, List.length_append,
        List.length_nil, Nat.zero_add] at this ⊢
      omega
    have h126 : (v.s.head? != some 126) = false := by simp [hv]
    simp only [expanduserNt, h, bind, Except.bind, h126, Bool.false_eq_true, if_false, hi]
    cases userhomeNt o with
    | error e => rfl
    | ok x =>
      cases x with
      | none => rfl
      | some H =>
        simp only
        cases userGuessNt o v (u.length + 1) H with
        | error e => rfl
        | ok y =>
          cases y with
          | none => rfl
          | some H' =>
            simp only
            have hd : v.s.drop (u.length + 1) = rest := by simp [hv]
            cases hb : v.isb with
            | true =>
              simp only [if_true, hd, pure, Except.pure]
              cases fsencodeV H' <;> rfl
            | false => simp [fsencodeV, hd, pure, Except.pure]

end PyLean.TextLibs.Path
