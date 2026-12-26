import PyLean.TextLibs.ReParse
import PyLean.TextLibs.ReParserEscProps

/-!
`parse_template` (`Lib/re/_parser.py:989-1065`) read by position: `tplStep` says what stands at an index
of the template, `tplRun` goes from one to the next, `assemble` joins the literal text between groups.
-/

namespace PyLean.TextLibs.Re.Psr

open PyLean PyLean.TextLibs.Re
open PyLean.UnicodeObj (unicodeRepr pyUnicodeIsIdentifier)

set_option linter.unusedSimpArgs false

/-- A piece of a template: text, or a group. -/
inductive Piece where
  | text (s : Str)
  | group (g : Nat)
  deriving Repr, DecidableEq

/-- Text of the template's own type: `str` for a `str`, bytes for a bytes-like object. -/
def ownType : Src → Str → Src
  | .str _ => .str
  | _ => .bytes

/-- The items: the text between two groups joined, one text before each group and one at the end, empty
or not; `mk` gives a text its type. -/
def assemble (mk : Str → Src) (lit : Str) : List Piece → List Part
  | [] => [.text (mk lit)]
  | .text s :: r => assemble mk (lit ++ s) r
  | .group g :: r => .text (mk lit) :: .group g :: assemble mk [] r

/-- The items of a bytes-like object are bytes: what every Python bytes-like object is. -/
def Src.Bytes : Src → Prop
  | .bytes b => ∀ c ∈ b, c < 256
  | _ => True

/-- A group number, which must be one of the pattern's; `pos` is where the number or name starts. -/
def groupPiece (t : Tk) (groups g pos j : Nat) : Except Exc (Piece × Nat) :=
  if g > groups then .error (perr t (lit "invalid group reference " ++ dec g) pos) else .ok (.group g, j)

/-- `checkgroupname` on a name that starts at `pos`. -/
def nameCheck (t : Tk) (name : Str) (pos : Int) : Except Exc Unit :=
  if !(t.istext || name.all (· < 128)) then .error (perr t (lit "bad character in group name " ++ asciiEsc (unicodeRepr name)) pos)
  else if !pyUnicodeIsIdentifier name then .error (perr t (lit "bad character in group name " ++ unicodeRepr name) pos)
  else .ok ()

/-- `\g<name>`, `i` the index after the `g`. -/
def tplG (E : Env) (groups : Nat) (groupindex : List (Str × Nat)) (t : Tk) (i : Nat) :
    Except Exc (Piece × Nat) :=
  if tokAt t.dec i ≠ some [60] then .error (perr t (lit "missing <") i)
  else if lone t.dec (i + 1) then .error (badEnd t)
  else match untilSpec 62 (lit "group name") t (i + 1) with
    | .error e => .error e
    | .ok (name, _) =>
      let j := i + 1 + name.length + 1
      if name.all isDigit then
        match intDec E.maxDigits name with
        | .error e => .error e
        | .ok g =>
          if g ≥ MAXGROUPS then .error (perr t (lit "invalid group reference " ++ dec g) (i + 1 : Nat))
          else groupPiece t groups g (i + 1) j
      else match nameCheck t name (i + 1 : Nat) with
        | .error e => .error e
        | .ok () =>
          match groupindex.lookup name with
          | none => .error (.index (lit "unknown group name " ++ unicodeRepr name))
          | some g => groupPiece t groups g (i + 1) j

/-- `\1` to `\9`, `i` the index after the digit `c`. -/
def tplDigit (groups : Nat) (t : Tk) (i c : Nat) : Except Exc (Piece × Nat) :=
  match whileText isDigit 1 (t.dec.drop i) with
  | [] => groupPiece t groups (c - 48) (i - 1) i
  | d :: _ =>
    if lone t.dec (i + 1) then .error (badEnd t)
    else match (if isOct c ∧ isOct d then whileText isOct 1 (t.dec.drop (i + 1)) else []) with
      | [] => groupPiece t groups ((c - 48) * 10 + (d - 48)) (i - 1) (i + 1)
      | e :: _ =>
        if lone t.dec (i + 2) then .error (badEnd t)
        else
          let v := ((c - 48) * 8 + (d - 48)) * 8 + (e - 48)
          if v > 255 then
            .error (perr t (lit "octal escape value " ++ [92, c, d, e] ++ lit " outside of range 0-0o377") ((i : Int) - 2))
          else .ok (.text [v], i + 2)

/-- What stands at `i`, and where it ends. -/
def tplStep (E : Env) (groups : Nat) (groupindex : List (Str × Nat)) (t : Tk) (i : Nat) :
    Except Exc (Piece × Nat) :=
  match t.dec.drop i with
  | [] => .ok (.text [], i)
  | c :: r =>
    if c ≠ 92 then if r = [92] then .error (badEnd t) else .ok (.text [c], i + 1)
    else if lone t.dec (i + 2) then .error (badEnd t)
    else
      let c := r.headD 0
      if c = 103 then tplG E groups groupindex t (i + 2)
      else if c = 48 then
        let d := whileText isOct 2 (t.dec.drop (i + 2))
        if lone t.dec (i + 2 + d.length) then .error (badEnd t) else .ok (.text [intOf 8 d], i + 2 + d.length)
      else if isDigit c then tplDigit groups t (i + 2) c
      else match charEsc.lookup c with
        | some v => .ok (.text [v], i + 2)
        | none =>
          if isLetter c then .error (perr t (lit "bad escape " ++ [92, c]) i) else .ok (.text [92, c], i + 2)

/-- The pieces from `i` to the end of the template, or the first exception. A piece ends after it starts
(`tplStep_lt`), so the last case never happens. -/
def tplRun (E : Env) (groups : Nat) (groupindex : List (Str × Nat)) (t : Tk) (i : Nat) :
    Except Exc (List Piece) :=
  if h : i < t.dec.length then
    match tplStep E groups groupindex t i with
    | .error e => .error e
    | .ok (p, j) => if i < j then (tplRun E groups groupindex t j).map (p :: ·) else .error .fuel
  else .ok []
termination_by t.dec.length - i

/-! ### The proof -/

theorem obs_ttk {α : Type} (m : M Tk α) (s : TSt) :
    obs (ttk m s) = (obs (m s.tk)).map fun r => (r.1, { s with tk := r.2 }) := by
  unfold ttk
  cases m s.tk with
  | mk r t => cases r <;> rfl

theorem obs_terr {α : Type} {s : TSt} {i : Nat} (h : At s.tk i) (msg : Str) (off : Int) :
    obs ((terr msg off : M TSt α) s) = .error (perr s.tk msg (i - off)) := by
  rw [terr, obs_ttk, obs_err h]; rfl

/-- `ownType` by the tokenizer's `istext`. -/
def mkOf (t : Tk) (x : Str) : Src := if t.istext then .str x else .bytes x

/-- In a bytes template, the text and the literal so far hold bytes only. -/
def ByteOk (s : TSt) : Prop := s.tk.istext = false → (∀ c ∈ s.tk.dec, c < 256) ∧ ∀ c ∈ s.literal, c < 256

/-- `encode('latin-1')` gives the text back exactly when it holds no code point past 255. -/
theorem encodeLatin1_iff (s : Str) : encodeLatin1 s = .ok s ↔ ∀ c ∈ s, c < 256 := by
  unfold encodeLatin1
  by_cases h : s.all (· < 256) = true
  · rw [if_pos h]; simpa using h
  · rw [if_neg h]
    exact ⟨fun e => (by cases e), fun e => absurd (by simpa using e) h⟩

theorem addliteral_eq {s : TSt} (h : ByteOk s) :
    addliteral s = (.ok (), { s with result := s.result ++ [.text (mkOf s.tk s.literal)], literal := [] }) := by
  unfold addliteral mkOf
  rw [M.bind_app, M.get_app]
  simp only
  rw [M.bind_app]
  cases hi : s.tk.istext with
  | true => rfl
  | false => rw [(encodeLatin1_iff _).2 (h hi).2]; rfl

/-- The state after a piece, standing at `j`. -/
def addPiece (s : TSt) (j : Nat) : Piece → TSt
  | .text x => { s with tk := stand s.tk j, literal := s.literal ++ x }
  | .group g => { tk := stand s.tk j, result := s.result ++ [.text (mkOf s.tk s.literal)] ++ [.group g], literal := [] }

def stepTo (s : TSt) (r : Except Exc (Piece × Nat)) : Except Exc (Unit × TSt) :=
  r.map fun x => ((), addPiece s x.2 x.1)

theorem addgroup_law (groups g : Nat) (s0 : TSt) {j : Nat} (h : ¬lone s0.tk.dec j) (off : Int) (pos : Nat)
    (hp : (j : Int) - off = pos) (hb : ByteOk s0) :
    obs (addgroup groups g off { s0 with tk := stand s0.tk j }) = stepTo s0 (groupPiece s0.tk groups g pos j) := by
  unfold addgroup groupPiece
  by_cases hg : g > groups
  · rw [if_pos hg, if_pos hg, obs_terr (at_stand s0.tk j h), hp]; rfl
  · rw [if_neg hg, if_neg hg, M.bind_app, addliteral_eq (s := { s0 with tk := stand s0.tk j }) hb]
    rfl

theorem lappend_law (x : Str) (s0 : TSt) (j : Nat) :
    obs (lappend x { s0 with tk := stand s0.tk j }) = stepTo s0 (.ok (.text x, j)) := rfl

theorem obs_tnext (s : TSt) : obs (tnext s) = .ok (s.tk.next, s) := rfl

theorem obs_checkgroupname {t : Tk} {j : Nat} (h : At t j) (name : Str) (off : Int) :
    obs (checkgroupname name off t) = (nameCheck t name ((j : Int) - (name.length + off))).map fun _ => ((), t) := by
  rw [checkgroupname_at h]
  unfold nameCheck asciiRepr
  split
  · rfl
  · split <;> rfl

/-- What `getuntil` reads: the name is not empty and the position after it holds no lone backslash. -/
theorem untilSpec_ok {term : Nat} {msg : Str} {t t' : Tk} {i : Nat} {name : Str}
    (h : untilSpec term msg t i = .ok (name, t')) :
    t' = stand t (i + name.length + 1) ∧ ¬lone t.dec (i + name.length + 1) ∧ name ≠ [] ∧
      i + name.length < t.dec.length := by
  have hsp := (untilSplit_spec term (t.dec.drop i)).1
  simp only [untilSpec] at h
  obtain ⟨⟨r, rest⟩, hr⟩ : ∃ q, untilSplit term (t.dec.drop i) = q := ⟨_, rfl⟩
  rw [hr] at hsp
  simp only [hr] at h
  cases rest with
  | nil => simp only at h; split at h <;> cases h
  | cons c rest =>
    simp only at h
    split at h
    · cases h
    · rename_i hc
      split at h
      · cases h
      · rename_i hne
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have hl := congrArg List.length hsp
        simp only [List.length_append, List.length_cons, List.length_drop] at hl
        refine ⟨rfl, fun hx => hc (.inr ?_), hne, by omega⟩
        have : t.dec.drop (i + (r.length + 1)) = rest := by
          rw [← List.drop_drop, ← hsp]; simp
        rw [← this]; exact hx

theorem templateG_law (E : Env) (groups : Nat) (gi : List (Str × Nat)) (s0 : TSt) {i : Nat}
    (h : ¬lone s0.tk.dec i) (hb : ByteOk s0) :
    obs (templateG E groups gi { s0 with tk := stand s0.tk i }) = stepTo s0 (tplG E groups gi s0.tk i) := by
  have hs := at_stand s0.tk i h
  unfold templateG tplG
  rw [obs_then, obs_ttk, obs_match hs]
  simp only [dec_stand]
  by_cases h1 : tokAt s0.tk.dec i = some [60]
  rotate_left
  · simp only [h1, if_false, ne_eq, not_false_eq_true, if_true, Except.map, andThen]
    rw [if_pos (by rfl), obs_terr hs]
    simp [stepTo, Except.map, perr_stand]
  simp only [h1, if_true, ne_eq, not_true_eq_false, if_false]
  by_cases hl : lone s0.tk.dec (i + 1)
  · simp only [hl, if_true]; rfl
  simp only [hl, if_false, Except.map, andThen]
  rw [if_neg (by simp)]
  have hs1 := at_stand s0.tk _ hl
  rw [obs_then, obs_ttk]
  have hu := getuntil_at 62 (lit "group name") (by decide) hs1
  have hu2 : untilSpec 62 (lit "group name") (stand s0.tk (i + 1)) (i + 1) =
    untilSpec 62 (lit "group name") s0.tk (i + 1) := rfl
  rw [hu2] at hu
  simp only [stand_stand]
  rw [hu]
  cases hq : untilSpec 62 (lit "group name") s0.tk (i + 1) with
  | error e => rfl
  | ok p =>
    obtain ⟨name, t'⟩ := p
    obtain ⟨rfl, hl2, hne, _⟩ := untilSpec_ok hq
    have hs2 := at_stand s0.tk _ hl2
    simp only [Except.map, andThen]
    have epos : ((i + 1 + name.length + 1 : Nat) : Int) - ((name.length : Int) + 1) = (i + 1 : Nat) := by omega
    by_cases hd : name.all isDigit = true
    · rw [if_neg (by simp [hd, hne]), if_pos hd, obs_then]
      show andThen (obs (intDec E.maxDigits name, _)) _ = _
      cases intDec E.maxDigits name with
      | error e => rfl
      | ok g =>
        simp only [obs, andThen]
        by_cases hg : g ≥ MAXGROUPS
        · rw [if_pos hg, if_pos hg]
          have := obs_terr (α := Unit) (s := { s0 with tk := stand s0.tk (i + 1 + name.length + 1) }) hs2
            (lit "invalid group reference " ++ dec g) (name.length + 1)
          rw [epos] at this
          exact this
        · rw [if_neg hg, if_neg hg]
          exact addgroup_law groups g s0 hl2 _ (i + 1) epos hb
    · rw [if_pos (by simp [hd]), if_neg hd, obs_then, obs_ttk]
      simp only
      rw [obs_checkgroupname hs2, epos]
      have hnc : nameCheck (stand s0.tk (i + 1 + name.length + 1)) name (i + 1 : Nat) =
        nameCheck s0.tk name (i + 1 : Nat) := rfl
      rw [hnc]
      cases nameCheck s0.tk name (i + 1 : Nat) with
      | error e => rfl
      | ok u =>
        simp only [Except.map, andThen]
        cases gi.lookup name with
        | none => rfl
        | some g => exact addgroup_law groups g s0 hl2 _ (i + 1) epos hb

theorem templateDigit_law (groups : Nat) (s0 : TSt) {i c : Nat} (hc : isDigit c = true) (hi : 2 ≤ i)
    (h : ¬lone s0.tk.dec i) (hb : ByteOk s0) :
    obs (templateDigit groups [92, c] c { s0 with tk := stand s0.tk i }) =
      stepTo s0 (tplDigit groups s0.tk i c) := by
  have hs := at_stand s0.tk i h
  have e1 : intOf 10 (([92, c] : Str).drop 1) = c - 48 := by simp [intOf, digitVal_dec hc]
  unfold templateDigit tplDigit
  rw [obs_then, obs_tnext]
  simp only [andThen]
  rw [at_next hs, dec_stand]
  rcases inSet_while isDigit h with ⟨h1, d, r, hd, h9, hdig, htok, hw⟩ | ⟨h1, hw⟩
  · simp only [h1, if_true, hw]
    rw [obs_then, obs_ttk]
    simp only
    rw [obs_get_ hs]
    have he : tokEnd s0.tk.dec i = i + 1 := by simp [tokEnd, htok]
    rw [dec_stand, he]
    by_cases hl : lone s0.tk.dec (i + 1)
    · simp only [hl, if_true]; rfl
    have hs1 := at_stand s0.tk _ hl
    simp only [hl, if_false, htok, Option.getD_some, Except.map, andThen, stand_stand]
    rw [obs_then, obs_tnext]
    simp only [andThen]
    rw [at_next hs1, dec_stand]
    simp only [List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero]
    have e2 : intOf 10 (([92, c, d] : Str).drop 1) = (c - 48) * 10 + (d - 48) := by
      simp [intOf, digitVal_dec hc, digitVal_dec hdig]
    have hgrp := addgroup_law groups ((c - 48) * 10 + (d - 48)) s0 hl
      ((([92, c, d] : Str).length : Int) - 1) (i - 1) (by simp; omega) hb
    by_cases h2 : isOct c = true ∧ isOct d = true
    · simp only [h2.1, h2.2, Bool.and_self, Bool.true_and, and_self, if_true]
      rcases inSet_while isOct hl with ⟨h3, e, r', hd', h9', hoct, htok', hw'⟩ | ⟨h3, hw'⟩
      · simp only [h3, if_true, hw']
        rw [obs_then, obs_ttk]
        simp only
        rw [obs_get_ hs1]
        have he' : tokEnd s0.tk.dec (i + 1) = i + 2 := by simp [tokEnd, htok']
        rw [dec_stand, he']
        by_cases hl2 : lone s0.tk.dec (i + 2)
        · simp only [hl2, if_true]; rfl
        have hs2 := at_stand s0.tk _ hl2
        simp only [hl2, if_false, htok', Option.getD_some, stand_stand, List.cons_append, List.nil_append,
          List.drop_succ_cons, List.drop_zero, Except.map, andThen]
        have e3 : intOf 8 [c, d, e] = ((c - 48) * 8 + (d - 48)) * 8 + (e - 48) := by
          simp [intOf, digitVal_dec hc, digitVal_dec hdig, digitVal_dec (isDigit_of_oct hoct)]
        rw [e3]
        by_cases hv : ((c - 48) * 8 + (d - 48)) * 8 + (e - 48) > 255
        · rw [if_pos hv, if_pos hv]
          have := obs_terr (α := Unit) (s := { s0 with tk := stand s0.tk (i + 2) }) hs2
            (lit "octal escape value " ++ [92, c, d, e] ++ lit " outside of range 0-0o377") 4
          rw [show ((i + 2 : Nat) : Int) - 4 = (i : Int) - 2 by omega] at this
          exact this
        · rw [if_neg hv, if_neg hv]; rfl
      · simp only [h3, Bool.false_eq_true, if_false, hw']
        rw [e2]; exact hgrp
    · have h3 : ∀ x, (isOct c && isOct d && x) = false := by
        intro x
        cases h4 : isOct c <;> cases h5 : isOct d <;> simp_all
      simp only [h3, h2, if_false, Bool.false_eq_true]
      rw [e2]; exact hgrp
  · simp only [h1, Bool.false_eq_true, if_false, hw]
    rw [e1]
    exact addgroup_law groups (c - 48) s0 h _ (i - 1) (by simp; omega) hb

theorem oct_lt {c : Nat} (h : isOct c = true) : c - 48 < 8 := by
  simp only [isOct, Bool.and_eq_true, decide_eq_true_eq] at h; omega

theorem while2 (set : Nat → Bool) (s : Str) :
    whileText set 2 s = match whileText set 1 s with
      | [] => []
      | d :: _ => d :: whileText set 1 (s.drop 1) := by
  cases s with
  | nil => rfl
  | cons c r =>
    by_cases hc : (set c && c != 92) = true
    · cases r with
      | nil => simp [whileText, List.takeWhile_cons, hc]
      | cons e r => simp [whileText, List.takeWhile_cons, hc]
    · simp [whileText, List.takeWhile_cons, hc]

theorem templateZero_law (s0 : TSt) {i : Nat} (h : ¬lone s0.tk.dec i) :
    obs (templateZero [92, 48] { s0 with tk := stand s0.tk i }) =
      stepTo s0 (let d := whileText isOct 2 (s0.tk.dec.drop i)
        if lone s0.tk.dec (i + d.length) then .error (badEnd s0.tk) else .ok (.text [intOf 8 d], i + d.length)) := by
  have hs := at_stand s0.tk i h
  have e0 : ∀ x : Str, intOf 8 (48 :: x) = intOf 8 x := by intro x; simp [intOf, digitVal, isDigit]
  have em : ∀ n : Nat, n < 256 → n &&& 0xff = n := fun n hn => by
    rw [show (0xff : Nat) = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_eq_of_lt hn
  unfold templateZero
  rw [obs_then, obs_then, obs_tnext]
  simp only [andThen]
  rw [at_next hs, dec_stand, while2]
  rcases inSet_while isOct h with ⟨h1, d, r, hd, h9, hdig, htok, hw⟩ | ⟨h1, hw⟩
  · simp only [h1, if_true, hw]
    rw [obs_then, obs_ttk]
    simp only
    rw [obs_get_ hs]
    have he : tokEnd s0.tk.dec i = i + 1 := by simp [tokEnd, htok]
    rw [dec_stand, he, List.drop_drop]
    by_cases hl : lone s0.tk.dec (i + 1)
    · have hz : whileText isOct 1 (s0.tk.dec.drop (i + 1)) = [] := by
        rw [show s0.tk.dec.drop (i + 1) = [92] from hl]; rfl
      simp only [hl, if_true, hz, List.length_singleton]; rfl
    have hs1 := at_stand s0.tk _ hl
    simp only [hl, if_false, htok, Option.getD_some, Except.map, andThen, stand_stand]
    rw [obs_then, obs_tnext]
    simp only [andThen]
    rw [at_next hs1, dec_stand]
    have d8 := oct_lt hdig
    rcases inSet_while isOct hl with ⟨h3, e, r', hd', h9', hoct, htok', hw'⟩ | ⟨h3, hw'⟩
    · simp only [h3, if_true, hw']
      rw [obs_then, obs_ttk]
      simp only
      rw [obs_get_ hs1]
      have he' : tokEnd s0.tk.dec (i + 1) = i + 2 := by simp [tokEnd, htok']
      rw [dec_stand, he']
      have e8 := oct_lt hoct
      by_cases hl2 : lone s0.tk.dec (i + 2)
      · simp only [hl2, if_true, List.length_cons, List.length_nil, Nat.zero_add]; rfl
      · simp only [hl2, if_false, htok', Option.getD_some, stand_stand, Except.map, andThen, obs_pure,
          List.cons_append, List.nil_append, List.drop_succ_cons, List.drop_zero, e0, List.length_cons,
          List.length_nil, Nat.zero_add]
        rw [em _ (by simp [intOf, digitVal_dec (isDigit_of_oct hoct), digitVal_dec (isDigit_of_oct hdig)]; omega)]
        rfl
    · simp only [h3, Bool.false_eq_true, if_false, hw', obs_pure, List.length_singleton, hl, List.cons_append,
        List.nil_append, List.drop_succ_cons, List.drop_zero, e0]
      rw [em _ (by simp [intOf, digitVal_dec (isDigit_of_oct hdig)]; omega)]
      rfl
  · simp only [h1, Bool.false_eq_true, if_false, hw, obs_pure, List.length_nil, Nat.add_zero, h,
      List.drop_succ_cons, List.drop_zero, e0]
    rfl

/-- One turn of the loop after `get`. -/
theorem templateTok_law (E : Env) (groups : Nat) (gi : List (Str × Nat)) (s0 : TSt) {i : Nat} (h : At s0.tk i)
    {x : Str} (hx : tokAt s0.tk.dec i = some x) (hb : ByteOk s0) :
    (match obs (get_ s0.tk) with
      | .error e => .error e
      | .ok (_, t') => obs (templateTok E groups gi x { s0 with tk := t' })) =
      stepTo s0 (tplStep E groups gi s0.tk i) := by
  rw [obs_get_ h]
  have hne := (tokAt_some hx)
  unfold tplStep
  obtain ⟨rest, hr⟩ : ∃ rest, s0.tk.dec.drop i = rest := ⟨_, rfl⟩
  rw [hr]
  cases rest with
  | nil => simp [tokAt, hr] at hx
  | cons c r =>
    rcases tok_cons h.1 hr with ⟨hc, ht, he, hlone⟩ | ⟨hc, d, ht, he, hlone⟩
    · rw [ht] at hx; cases hx
      rw [he]
      simp only [ne_eq, hc, not_false_eq_true, if_true]
      by_cases hl : lone s0.tk.dec (i + 1)
      · simp only [hl, if_true, hlone.1 hl]; rfl
      have hrne : ¬r = [92] := fun e => hl (hlone.2 e)
      simp only [hl, hrne, if_false]
      unfold templateTok
      rw [if_neg (by simpa using hc)]
      exact lappend_law [c] s0 (i + 1)
    · subst hc
      rw [ht] at hx; cases hx
      rw [he]
      simp only [ne_eq, not_true_eq_false, if_false]
      by_cases hl : lone s0.tk.dec (i + 2)
      · simp only [hl, if_true]; rfl
      simp only [hl, if_false]
      have hs := at_stand s0.tk _ hl
      have hdr : r.headD 0 = d := by
        cases r with
        | nil => exact absurd hr h.1
        | cons d' r => simp [tokAt, hr] at ht; simp [ht]
      rw [hdr]
      unfold templateTok
      rw [if_pos (by rfl)]
      simp only [List.getD_cons_succ, List.getD_cons_zero]
      by_cases c1 : d = 103
      · rw [if_pos c1, if_pos c1]; exact templateG_law E groups gi s0 hl hb
      rw [if_neg c1, if_neg c1]
      by_cases c2 : d = 48
      · subst c2
        rw [if_pos rfl, if_pos rfl]; exact templateZero_law s0 hl
      rw [if_neg c2, if_neg c2]
      by_cases c3 : isDigit d = true
      · rw [if_pos c3, if_pos c3]; exact templateDigit_law groups s0 c3 (by omega) hl hb
      rw [if_neg c3, if_neg c3, escapesGet_eq]
      cases charEsc.lookup d with
      | some v => exact lappend_law [v] s0 (i + 2)
      | none =>
        simp only
        by_cases c4 : isLetter d = true
        · rw [if_pos c4, if_pos c4]
          have := obs_terr (α := Unit) (s := { s0 with tk := stand s0.tk (i + 2) }) hs (lit "bad escape " ++ [92, d]) 2
          rw [show ((i + 2 : Nat) : Int) - 2 = i by omega] at this
          exact this
        · rw [if_neg c4, if_neg c4]; exact lappend_law [92, d] s0 (i + 2)

theorem groupPiece_ok {t : Tk} {gs g pos j k : Nat} {p : Piece} (h : groupPiece t gs g pos j = .ok (p, k)) :
    k = j := by
  unfold groupPiece at h; split at h <;> cases h; rfl

/-- Every piece ends after it starts, and no lone backslash is there. -/
theorem tplStep_lt {E : Env} {groups : Nat} {gi : List (Str × Nat)} {t : Tk} {i j : Nat} {p : Piece}
    (hi : i < t.dec.length) (h : tplStep E groups gi t i = .ok (p, j)) : i < j ∧ ¬lone t.dec j := by
  unfold tplStep at h
  obtain ⟨rest, hr⟩ : ∃ rest, t.dec.drop i = rest := ⟨_, rfl⟩
  rw [hr] at h
  cases rest with
  | nil => exact absurd (List.drop_eq_nil_iff.1 hr) (by omega)
  | cons c r =>
    have hd := drop_succ hr
    simp only at h
    split at h
    · split at h
      · cases h
      · rename_i hn; cases h; exact ⟨by omega, by rw [lone, hd]; exact hn⟩
    · split at h
      · cases h
      · rename_i hl
        split at h
        · unfold tplG at h
          split at h
          · cases h
          · split at h
            · cases h
            · split at h
              · cases h
              · rename_i name t' hq
                obtain ⟨_, hl2, _, _⟩ := untilSpec_ok hq
                simp only at h
                have fin : j = i + 2 + 1 + name.length + 1 := by
                  split at h
                  · split at h
                    · cases h
                    · split at h
                      · cases h
                      · exact groupPiece_ok h
                  · split at h
                    · cases h
                    · split at h
                      · cases h
                      · exact groupPiece_ok h
                subst fin
                exact ⟨by omega, hl2⟩
        · split at h
          · skip
            split at h
            · cases h
            · rename_i hn; cases h; exact ⟨by omega, hn⟩
          · split at h
            · unfold tplDigit at h
              split at h
              · have := groupPiece_ok h; subst this; exact ⟨by omega, hl⟩
              · split at h
                · cases h
                · rename_i hn
                  split at h
                  · have := groupPiece_ok h; subst this; exact ⟨by omega, hn⟩
                  · split at h
                    · cases h
                    · rename_i hn2
                      simp only at h
                      split at h
                      · cases h
                      · cases h; exact ⟨by omega, hn2⟩
            · split at h
              · cases h; exact ⟨by omega, hl⟩
              · split at h
                · cases h
                · cases h; exact ⟨by omega, hl⟩

theorem groupPiece_text {t : Tk} {gs g pos j k : Nat} {x : Str} (h : groupPiece t gs g pos j = .ok (.text x, k)) :
    False := by
  unfold groupPiece at h; split at h <;> cases h

theorem oct2_lt (s : Str) : intOf 8 (whileText isOct 2 s) < 256 := by
  rw [while2]
  have h1 : ∀ r : Str, whileText isOct 1 r = [] ∨ ∃ d, whileText isOct 1 r = [d] ∧ isOct d = true := by
    intro r
    cases r with
    | nil => exact .inl rfl
    | cons c r =>
      by_cases hc : (isOct c && c != 92) = true
      · exact .inr ⟨c, by simp [whileText, List.takeWhile_cons, hc], (Bool.and_eq_true _ _ ▸ hc).1⟩
      · exact .inl (by simp [whileText, List.takeWhile_cons, hc])
  rcases h1 s with h | ⟨d, h, hd⟩
  · simp [h, intOf]
  · rw [h]
    have d8 := oct_lt hd
    rcases h1 (s.drop 1) with h' | ⟨e, h', he⟩
    · simp only [h']; simp [intOf, digitVal_dec (isDigit_of_oct hd)]; omega
    · have e8 := oct_lt he
      simp only [h']; simp [intOf, digitVal_dec (isDigit_of_oct hd), digitVal_dec (isDigit_of_oct he)]; omega

theorem charEsc_lt {c v : Nat} (h : charEsc.lookup c = some v) : v < 256 := by
  simp only [charEsc, List.lookup] at h
  repeat' split at h
  all_goals first | (cases h; decide) | cases h

/-- The text of a piece holds bytes only when the template does. -/
theorem tplStep_byte {E : Env} {groups : Nat} {gi : List (Str × Nat)} {t : Tk} {i j : Nat} {x : Str}
    (hd : ∀ c ∈ t.dec, c < 256) (h : tplStep E groups gi t i = .ok (.text x, j)) : ∀ c ∈ x, c < 256 := by
  have hm : ∀ c ∈ t.dec.drop i, c < 256 := fun c hc => hd c (List.mem_of_mem_drop hc)
  unfold tplStep at h
  obtain ⟨rest, hr⟩ : ∃ rest, t.dec.drop i = rest := ⟨_, rfl⟩
  rw [hr] at h hm
  cases rest with
  | nil => cases h; intro c hc; cases hc
  | cons c r =>
    simp only at h
    split at h
    · split at h
      · cases h
      · cases h; intro d hx; simp only [List.mem_singleton] at hx; subst hx; exact hm _ (by simp)
    · split at h
      · cases h
      · rename_i hc hl
        split at h
        · exfalso
          unfold tplG at h
          simp only at h
          repeat' split at h
          all_goals first | cases h | exact groupPiece_text h
        · split at h
          · split at h
            · cases h
            · cases h; intro d hx; simp only [List.mem_singleton] at hx; subst hx; exact oct2_lt _
          · split at h
            · unfold tplDigit at h
              split at h
              · exact (groupPiece_text h).elim
              · split at h
                · cases h
                · split at h
                  · exact (groupPiece_text h).elim
                  · split at h
                    · cases h
                    · simp only at h
                      split at h
                      · cases h
                      · cases h; intro d hx; simp only [List.mem_singleton] at hx; subst hx; omega
            · split at h
              · rename_i v hv
                cases h; intro d hx; simp only [List.mem_singleton] at hx; subst hx; exact charEsc_lt hv
              · split at h
                · cases h
                · cases h
                  intro d hx
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                  rcases hx with rfl | rfl
                  · decide
                  · cases r with
                    | nil => decide
                    | cons e r => exact hm _ (by simp)

theorem byteOk_addPiece {E : Env} {groups : Nat} {gi : List (Str × Nat)} {s : TSt} {i j : Nat} {p : Piece}
    (hb : ByteOk s) (h : tplStep E groups gi s.tk i = .ok (p, j)) : ByteOk (addPiece s j p) := by
  intro hi
  cases p with
  | group g => exact ⟨(hb hi).1, fun c hc => by cases hc⟩
  | text x =>
    refine ⟨(hb hi).1, fun c hc => ?_⟩
    rcases List.mem_append.1 hc with hc | hc
    · exact (hb hi).2 c hc
    · exact tplStep_byte (hb hi).1 h c hc

theorem tplStep_stand (E : Env) (groups : Nat) (gi : List (Str × Nat)) (t : Tk) (k i : Nat) :
    tplStep E groups gi (stand t k) i = tplStep E groups gi t i := rfl

theorem tplRun_stand (E : Env) (groups : Nat) (gi : List (Str × Nat)) (t : Tk) (k : Nat) : ∀ i,
    tplRun E groups gi (stand t k) i = tplRun E groups gi t i := by
  have : ∀ n i, t.dec.length - i ≤ n → tplRun E groups gi (stand t k) i = tplRun E groups gi t i := by
    intro n
    induction n with
    | zero =>
      intro i hn
      rw [tplRun, tplRun, dif_neg (by rw [dec_stand]; omega), dif_neg (by omega)]
    | succ n ih =>
      intro i hn
      rw [tplRun, tplRun, tplStep_stand]
      by_cases hi : i < t.dec.length
      · rw [dif_pos (by rw [dec_stand]; exact hi), dif_pos hi]
        cases tplStep E groups gi t i with
        | error e => rfl
        | ok q =>
          obtain ⟨p, j⟩ := q
          simp only
          by_cases hij : i < j
          · rw [if_pos hij, if_pos hij, ih j (by omega)]
          · rw [if_neg hij, if_neg hij]
      · rw [dif_neg (by rw [dec_stand]; exact hi), dif_neg hi]
  exact fun i => this _ i (Nat.le_refl _)

theorem templateLoop_law (E : Env) (groups : Nat) (gi : List (Str × Nat)) : ∀ (fuel : Nat) (s : TSt) (i : Nat),
    At s.tk i → s.tk.dec.length - i < fuel → ByteOk s →
    (match (do templateLoop E groups gi fuel; addliteral : M TSt Unit) s with
      | (.ok (), s) => .ok s.result
      | (.error e, _) => .error e) =
      (tplRun E groups gi s.tk i).map fun ps => s.result ++ assemble (mkOf s.tk) s.literal ps := by
  intro fuel
  have conv : ∀ (m : M TSt Unit) (s : TSt), (match m s with
      | (.ok (), s) => .ok s.result
      | (.error e, _) => (.error e : Except Exc (List Part))) = (obs (m s)).map fun r => r.2.result := by
    intro m s; cases m s with
    | mk r s => cases r <;> rfl
  induction fuel with
  | zero => intro s i _ hf _; omega
  | succ fuel ih =>
    intro s i h hf hb
    rw [conv, obs_then]
    unfold templateLoop
    rw [obs_then, obs_ttk]
    rw [tplRun]
    by_cases hi : i < s.tk.dec.length
    · rw [dif_pos hi]
      cases hx : tokAt s.tk.dec i with
      | none => exact absurd (List.drop_eq_nil_iff.1 (tokAt_none h.1 hx)) (by omega)
      | some x =>
        have key := templateTok_law E groups gi s h hx hb
        rw [obs_get_ h, hx] at key ⊢
        cases hst : tplStep E groups gi s.tk i with
        | error e =>
          rw [hst] at key
          by_cases hl : lone s.tk.dec (tokEnd s.tk.dec i)
          · simp only [hl, if_true, stepTo, Except.map] at key ⊢
            cases key; rfl
          · simp only [hl, if_false, stepTo, Except.map, andThen] at key ⊢
            rw [obs_then, key]; rfl
        | ok q =>
          obtain ⟨p, j⟩ := q
          obtain ⟨hij, hlj⟩ := tplStep_lt hi hst
          rw [hst] at key
          by_cases hl : lone s.tk.dec (tokEnd s.tk.dec i)
          · simp only [hl, if_true, stepTo, Except.map] at key
            cases key
          · simp only [hl, if_false, stepTo, Except.map, andThen] at key ⊢
            rw [obs_then, key]
            simp only [andThen]
            have hA : At (addPiece s j p).tk j := by cases p <;> exact at_stand s.tk j hlj
            have hdec : (addPiece s j p).tk.dec = s.tk.dec := by cases p <;> rfl
            have := ih (addPiece s j p) j hA (by rw [hdec]; omega) (byteOk_addPiece hb hst)
            rw [conv, obs_then] at this
            simp only [Except.map, andThen] at this
            rw [this, if_pos hij]
            have hrun : tplRun E groups gi (addPiece s j p).tk j = tplRun E groups gi s.tk j := by
              have hsw : (addPiece s j p).tk = stand s.tk j := by cases p <;> rfl
              rw [hsw]
              exact tplRun_stand E groups gi s.tk j j
            rw [hrun]
            cases tplRun E groups gi s.tk j with
            | error e => rfl
            | ok ps =>
              have hmk : ∀ k, mkOf (stand s.tk k) = mkOf s.tk := fun _ => rfl
              cases p <;> simp [addPiece, assemble, hmk]
    · rw [dif_neg hi]
      have hd : s.tk.dec.drop i = [] := List.drop_eq_nil_of_le (by omega)
      have hx : tokAt s.tk.dec i = none := by simp [tokAt, hd]
      rw [obs_get_ h, hx, tokEnd_none hx, if_neg h.1]
      have hb' : ByteOk { s with tk := stand s.tk i } := hb
      simp only [Except.map, andThen, obs_pure]
      rw [addliteral_eq hb']
      rfl

/-- `parse_template(source, pattern)`, `Lib/re/_parser.py:989-1065`, for every template (`str` or bytes), every
number of groups and `groupindex`. The template is read piece by piece (`tplRun` over `tplStep`): a character
that is no backslash is itself; `\g<...>` is a group by number or by name; `\0` and up to two more octal digits
a character; `\1` to `\9` a group of one or two digits, or with two more digits, all three octal, a character
(at most 0o377); the escapes of one character; another ASCII letter 'bad escape'; anything else keeps its
backslash. Every exception has its text and position, the first one from the left is raised, and the result
is the pieces with the text between groups joined, one text before each group and one after the last, empty or
not. The texts have the template's own type: `str` for a `str` template, and for a bytes one bytes objects with
the same numbers, so `encode('latin-1')` never raises there. The only hypothesis is that the items of a
bytes-like object are below 256, which is what a byte is. None of it depends on the model's fuel. -/
def TemplateLaw : Prop :=
  (∀ (E : Env) (src : Src) (groups : Nat) (groupindex : List (Str × Nat)), src.Bytes →
    parseTemplate E src groups groupindex =
      match Tk.new src with
      | .error e => .error e
      | .ok t => (tplRun E groups groupindex t 0).map (assemble (ownType src) [])) ∧
  (∀ (E : Env) (src : Src) (groups : Nat) (groupindex : List (Str × Nat)) (r : List Part), src.Bytes →
    parseTemplate E src groups groupindex = .ok r → ∀ x, .text x ∈ r →
      match src with
      | .str _ => ∃ s, x = .str s
      | _ => ∃ b, x = .bytes b ∧ ∀ c ∈ b, c < 256) ∧
  (∀ (E : Env) (groups : Nat) (groupindex : List (Str × Nat)) (t : Tk) (i j : Nat) (p : Piece),
    i < t.dec.length → tplStep E groups groupindex t i = .ok (p, j) → i < j)

theorem new_dec {src : Src} {t : Tk} (h : Tk.new src = .ok t) : t.dec = src.cps := by
  cases src with
  | str s => rw [initLaw_proven.1] at h; split at h <;> cases h; rfl
  | bytes s => rw [initLaw_proven.2.1] at h; split at h <;> cases h; rfl
  | other ty => cases h

theorem new_own {src : Src} {t : Tk} (h : Tk.new src = .ok t) : mkOf t = ownType src := by
  cases src with
  | str s => rw [initLaw_proven.1] at h; split at h <;> cases h; rfl
  | bytes s => rw [initLaw_proven.2.1] at h; split at h <;> cases h; rfl
  | other ty => cases h

theorem parseTemplate_eq (E : Env) (src : Src) (groups : Nat) (gi : List (Str × Nat)) (hs : src.Bytes) :
    parseTemplate E src groups gi =
      match Tk.new src with
      | .error e => .error e
      | .ok t => (tplRun E groups gi t 0).map (assemble (ownType src) []) := by
  unfold parseTemplate
  cases h : Tk.new src with
  | error e => rfl
  | ok t =>
    have hb : ByteOk { tk := t } := by
      intro hi
      refine ⟨?_, fun c hc => by cases hc⟩
      show ∀ c ∈ t.dec, c < 256
      rw [new_dec h]
      cases src with
      | str s => rw [initLaw_proven.1] at h; split at h <;> cases h; cases hi
      | bytes s => exact hs
      | other ty => cases h
    have := templateLoop_law E groups gi (src.cps.length + 2) { tk := t } 0 (initLaw_proven.2.2.2 src t h)
      (by rw [new_dec h]; omega) hb
    simp only [List.nil_append, new_own h] at this
    exact this

/-- Every text of the joined pieces is `mk` of code points that all pass a test the pieces pass. -/
theorem assemble_text (mk : Str → Src) (P : Nat → Prop) : ∀ (ps : List Piece) (l : Str), (∀ c ∈ l, P c) →
    (∀ x, .text x ∈ ps → ∀ c ∈ x, P c) → ∀ y, .text y ∈ assemble mk l ps → ∃ x, y = mk x ∧ ∀ c ∈ x, P c := by
  intro ps
  induction ps with
  | nil =>
    intro l hl _ y hy
    simp only [assemble, List.mem_singleton, Part.text.injEq] at hy
    exact ⟨l, hy, hl⟩
  | cons p r ih =>
    intro l hl hp y hy
    cases p with
    | text s =>
      refine ih (l ++ s) (fun c hc => ?_) (fun x hx => hp x (by simp [hx])) y hy
      rcases List.mem_append.1 hc with hc | hc
      · exact hl c hc
      · exact hp s (by simp) c hc
    | group g =>
      simp only [assemble, List.mem_cons, Part.text.injEq, reduceCtorEq, false_or] at hy
      rcases hy with hy | hy
      · exact ⟨l, hy, hl⟩
      · exact ih [] (fun c hc => by cases hc) (fun x hx => hp x (by simp [hx])) y hy

theorem tplRun_byte {E : Env} {groups : Nat} {gi : List (Str × Nat)} {t : Tk} (hd : ∀ c ∈ t.dec, c < 256) :
    ∀ (n i : Nat) (ps : List Piece), t.dec.length - i ≤ n → tplRun E groups gi t i = .ok ps →
      ∀ x, .text x ∈ ps → ∀ c ∈ x, c < 256 := by
  intro n
  induction n with
  | zero =>
    intro i ps hn h
    rw [tplRun, dif_neg (by omega)] at h
    cases h; intro x hx; cases hx
  | succ n ih =>
    intro i ps hn h
    rw [tplRun] at h
    by_cases hi : i < t.dec.length
    · rw [dif_pos hi] at h
      cases hst : tplStep E groups gi t i with
      | error e => rw [hst] at h; cases h
      | ok q =>
        obtain ⟨p, j⟩ := q
        rw [hst] at h
        have hij := (tplStep_lt hi hst).1
        simp only [if_pos hij] at h
        cases hr : tplRun E groups gi t j with
        | error e => rw [hr] at h; cases h
        | ok qs =>
          rw [hr] at h
          cases h
          intro x hx
          rcases List.mem_cons.1 hx with hx | hx
          · subst hx; exact tplStep_byte hd hst
          · exact ih j qs (by omega) hr x hx
    · rw [dif_neg hi] at h
      cases h; intro x hx; cases hx

theorem templateLaw_proven : TemplateLaw := by
  refine ⟨parseTemplate_eq, fun E src groups gi r hs hr x hx => ?_,
    fun E groups gi t i j p hi h => (tplStep_lt hi h).1⟩
  rw [parseTemplate_eq E src groups gi hs] at hr
  cases h : Tk.new src with
  | error e => rw [h] at hr; cases hr
  | ok t =>
    rw [h] at hr
    simp only at hr
    cases hq : tplRun E groups gi t 0 with
    | error e => rw [hq] at hr; cases hr
    | ok ps =>
      rw [hq] at hr
      cases hr
      cases src with
      | str s =>
        obtain ⟨y, hy, _⟩ := assemble_text _ (fun _ => True) ps [] (fun _ _ => trivial) (fun _ _ _ _ => trivial) x hx
        exact ⟨y, hy⟩
      | bytes b =>
        exact assemble_text _ (· < 256) ps [] (fun c hc => by cases hc)
          (tplRun_byte (by rw [new_dec h]; exact hs) _ 0 ps (Nat.le_refl _) hq) x hx
      | other ty => cases h

end PyLean.TextLibs.Re.Psr
