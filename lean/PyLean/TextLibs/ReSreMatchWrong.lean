import PyLean.TextLibs.ReSreMatch

/-!
Wrong match methods that the statements of `ReSreMatch.lean` reject, at least three for each row, among them every one
that an earlier statement let through. The uniqueness theorems show that nothing but the mirror satisfies a statement, so
running the two in one small world is enough.
-/

namespace PyLean.TextLibs.Re.Sre.Live

open PyLean PyLean.TextLibs.Re PyLean.TextLibs.Re.Sre PyLean.CoreLibs.Functools.Eff

/-- A small world; the state is a log. The objects 1 to 99 have `__index__` with the value one less, except 50, which
raises, and 51, whose value is `2^70`. 100 is a name of group 1, 101 a name with a value that is no `int`, 102 one with
the value `2^70`, 103 unhashable, 104 a name of the group 2; other objects are in no dict. The subject is `'abc'`, or, once
the log holds 9 (written by the object 60), `'a'`. -/
def w0 (buf : Bool) : MWorld (List Nat) where
  none := 0
  zero := 1
  isIndex r _ := decide (1 ≤ r ∧ r < 100)
  index r s := if r = 50 then (.error (.valueError "k"), 5 :: s) else if r = 51 then (.ok (2 ^ 70), 5 :: s)
    else if r = 60 then (.ok 0, 9 :: s) else if r = 1 then (.ok 0, s) else (.ok ((r : Int) - 1), 5 :: s)
  lookup := some fun r s => if r = 100 then (.ok (some 200), s) else if r = 101 then (.ok (some 201), s)
    else if r = 102 then (.ok (some 202), s) else if r = 104 then (.ok (some 203), s)
    else if r = 103 then (.error (.typeError "unhashable"), s) else (.ok none, s)
  intVal r := if r = 200 then some 1 else if r = 202 then some (2 ^ 70) else if r = 203 then some 2 else none
  next i _ := ([100, 104] : List Ref)[i]?.map fun k => (i + 1, k, 7)
  insert d k _ v s := (.ok (d ++ [(k, v)]), s)
  strNone := false
  subject s :=
    let cs := if 9 ∈ s then [97] else [97, 98, 99]
    (if buf then .buf cs .other false "bytearray" else .str cs true "str", s)
  release s := 8 :: s
  zero_isIndex _ := rfl
  zero_index _ := rfl

def m0 : List (Int × Int) := [(0, 3), (1, 2), (-1, -1)]

theorem m0_ok : MarksOK m0 := ⟨by decide, by decide, by decide⟩
theorem m0_len : (3 : Int) ≤ PY_SSIZE_T_MAX := by decide

section
variable {σ : Type}

theorem wrongGetindex :
    -- a missing argument raises, or is -1 made 0 only for the caller; a negative number counts from the end; names not
    -- looked up; a value that is no `int` is a `TypeError`; the error of `__index__` replaced; a huge number an
    -- `OverflowError`
    ¬GetindexIs (fun {_} W g i => if i = none then raise noGroup else getindexE W g i) ∧
    ¬GetindexIs (fun {_} W g i => match i with
      | some o => do
        let n ← indexNumE W o
        if -(g : Int) ≤ n ∧ n < 0 then return (n + g).toNat
        getindexE W g (some o)
      | none => getindexE W g none) ∧
    ¬GetindexIs (fun {_} W g i => getindexE { W with lookup := none } g i) ∧
    ¬GetindexIs (fun {_} W g i => tryE (getindexE W g i) (fun _ => true) (raise noGroup)) ∧
    ¬GetindexIs (fun {_} W g i => match i with
      | some o => do
        if ← ask (W.isIndex o) then
          let n ← W.index o
          let _ ← lift (asSsize n)
          getindexE W g i
        else getindexE W g i
      | none => pure 0) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd (getindex_unique h (w0 false) 3 none [] m0_len) (by decide +kernel)
  · exact absurd (getindex_unique h (w0 false) 3 (some 105) [] m0_len) (by decide +kernel)
  · exact absurd (getindex_unique h (w0 false) 3 (some 100) [] m0_len) (by decide +kernel)
  · exact absurd (getindex_unique h (w0 false) 3 (some 50) [] m0_len) (by decide +kernel)
  · exact absurd (getindex_unique h (w0 false) 3 (some 51) [] m0_len) (by decide +kernel)

theorem wrongSlice :
    -- the default ignored; `''` for a group that did not take part; the subject not read again (no clamp and no release);
    -- the buffer kept; always a copy
    ¬SliceIs (fun {_} W m i _ => getsliceByIndexE W m i W.none) ∧
    ¬SliceIs (fun {_} W m i d => if m.getD i (-1, -1) = (-1, -1) then pure (.val ⟨mkStr [], .fresh⟩) else getsliceByIndexE W m i d) ∧
    ¬SliceIs (fun {_} W m i d => if m.getD i (-1, -1) = (0, 3) then pure (.val ⟨mkStr [97, 98, 99], .fresh⟩) else getsliceByIndexE W m i d) ∧
    ¬SliceIs (fun {_} W m i d => getsliceByIndexE { W with release := id } m i d) ∧
    ¬SliceIs (fun {_} W m i d => do
      match ← getsliceByIndexE W m i d with
      | .val v => return .val ⟨v.o, .fresh⟩
      | x => return x) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd (slice_unique h (w0 false) m0 2 77 [] m0_ok (by decide)) (by decide +kernel)
  · exact absurd (slice_unique h (w0 false) m0 2 77 [] m0_ok (by decide)) (by decide +kernel)
  · exact absurd (slice_unique h (w0 false) m0 0 77 [9] m0_ok (by decide)) (by decide +kernel)
  · exact absurd (slice_unique h (w0 true) m0 0 77 [] m0_ok (by decide)) (by decide +kernel)
  · exact absurd (slice_unique h (w0 false) m0 0 77 [] m0_ok (by decide)) (by decide +kernel)

theorem wrongGetslice :
    -- the default ignored; a bad group gives the default; the subject read before `__index__` ran
    ¬GetsliceIs (fun {_} W m i _ => getsliceE W m i W.none) ∧
    ¬GetsliceIs (fun {_} W m i d => tryE (getsliceE W m i d) (fun e => e = noGroup) (pure (.obj d))) ∧
    ¬GetsliceIs (fun {_} W m i d => do
      let x ← getsliceByIndexE W m 0 d
      let n ← getindexE W m.length i
      if n = 0 then return x else getsliceByIndexE W m n d) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd (getslice_unique h (w0 false) m0 (some 3) 77 []) (by decide +kernel)
  · exact absurd (getslice_unique h (w0 false) m0 (some 4) 77 []) (by decide +kernel)
  · exact absurd (getslice_unique h (w0 false) m0 (some 60) 77 []) (by decide +kernel)

theorem wrongGroup :
    -- only the first item; no argument is an error; one argument gives a 1-tuple; a bad group in a longer call is `None`;
    -- the arguments taken from the last to the first
    ¬GroupIs (fun {_} W m a => groupE W m (a.take 1)) ∧
    ¬GroupIs (fun {_} W m a => if a = [] then raise noGroup else groupE W m a) ∧
    ¬GroupIs (fun {_} W m a => do return .tuple (← mapE (fun a => getsliceE W m (some a) W.none) a)) ∧
    ¬GroupIs (fun {_} W m a => if a.length ≤ 1 then groupE W m a else do
      return .tuple (← mapE (fun a => tryE (getsliceE W m (some a) W.none) (fun _ => true) (pure (.obj W.none))) a)) ∧
    ¬GroupIs (fun {_} W m a => if a.length ≤ 1 then groupE W m a else do
      return .tuple (← mapE (fun a => getsliceE W m (some a) W.none) a.reverse).reverse) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd (group_unique h (w0 false) m0 [1, 2] [] m0_ok) (by decide +kernel)
  · exact absurd (group_unique h (w0 false) m0 [] [] m0_ok) (by decide +kernel)
  · exact absurd (group_unique h (w0 false) m0 [2] [] m0_ok) (by decide +kernel)
  · exact absurd (group_unique h (w0 false) m0 [2, 50] [] m0_ok) (by decide +kernel)
  · exact absurd (group_unique h (w0 false) m0 [50, 103] [] m0_ok) (by decide +kernel)

theorem wrongGroups :
    -- the default ignored; group 0 too; a last `None` left out; an extra one
    ¬GroupsIs (fun {_} W m _ => groupsE W m W.none) ∧
    ¬GroupsIs (fun {_} W m d => mapE (fun i => getsliceByIndexE W m i d) (List.range m.length)) ∧
    ¬GroupsIs (fun {_} W m d => do return (← groupsE W m d).dropLast) ∧
    ¬GroupsIs (fun {_} W m d => do return (← groupsE W m d) ++ [.obj W.none]) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
  exact absurd (groups_unique h (w0 false) m0 77 [] m0_ok) (by decide +kernel)

theorem wrongGroupdict :
    -- the default ignored; the order reversed; groups that did not take part left out; an extra key; a name with a bad
    -- number skipped
    ¬GroupdictIs (fun {_} W n m _ => groupdictE W n m W.none) ∧
    ¬GroupdictIs (fun {_} W n m d => do return (← groupdictE W n m d).reverse) ∧
    ¬GroupdictIs (fun {_} W n m d => do return (← groupdictE W n m d).filter (fun p => p.2 ≠ .obj d)) ∧
    ¬GroupdictIs (fun {_} W n m d => do return (← groupdictE W n m d) ++ [(5, .obj d)]) ∧
    ¬GroupdictIs (fun {_} W n m d => tryE (groupdictE W n m d) (fun e => e = noGroup) (pure [])) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd (groupdict_unique h (w0 false) 9 m0 77 []) (by decide +kernel)
  · exact absurd (groupdict_unique h (w0 false) 9 m0 77 []) (by decide +kernel)
  · exact absurd (groupdict_unique h (w0 false) 9 m0 77 []) (by decide +kernel)
  · exact absurd (groupdict_unique h (w0 false) 9 m0 77 []) (by decide +kernel)
  · exact absurd (groupdict_unique h (w0 false) 9 [(0, 3)] 77 []) (by decide +kernel)

theorem wrongStart :
    -- 0 for a group that did not take part; the end; a missing argument refused; a bad group gives -1
    ¬StartIs (fun {_} W m g => do return max 0 (← startE W m g)) ∧
    ¬StartIs (fun {_} W m g => endE W m g) ∧
    ¬StartIs (fun {_} W m g => if g = none then raise noGroup else startE W m g) ∧
    ¬StartIs (fun {_} W m g => tryE (startE W m g) (fun _ => true) (pure (-1))) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd (start_unique h (w0 false) m0 (some 3) [] m0_ok) (by decide +kernel)
  · exact absurd (start_unique h (w0 false) m0 (some 2) [] m0_ok) (by decide +kernel)
  · exact absurd (start_unique h (w0 false) m0 none [] m0_ok) (by decide +kernel)
  · exact absurd (start_unique h (w0 false) m0 (some 50) [] m0_ok) (by decide +kernel)

theorem wrongEnd :
    -- always 0; the start; the end cut to the present subject; the length of the slice
    ¬EndIs (fun {_} W m g => do let _ ← endE W m g; return 0) ∧
    ¬EndIs (fun {_} W m g => startE W m g) ∧
    ¬EndIs (fun {_} W m g => do
      let e ← endE W m g
      let (x, _) ← getstringE W
      return min e x.length) ∧
    ¬EndIs (fun {_} W m g => do let p ← spanE W m g; return p.2 - p.1) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd (end_unique h (w0 false) m0 (some 2) [] m0_ok) (by decide +kernel)
  · exact absurd (end_unique h (w0 false) m0 (some 2) [] m0_ok) (by decide +kernel)
  · exact absurd (end_unique h (w0 false) m0 none [9] m0_ok) (by decide +kernel)
  · exact absurd (end_unique h (w0 false) m0 (some 2) [] m0_ok) (by decide +kernel)

theorem wrongSpan :
    -- (0, 0) always; swapped; `None`-like (0, 0) for a group that did not take part; `__index__` run twice, as
    -- `(m.start(g), m.end(g))` does
    ¬SpanIs (fun {_} W m g => do let _ ← spanE W m g; return (0, 0)) ∧
    ¬SpanIs (fun {_} W m g => do let p ← spanE W m g; return (p.2, p.1)) ∧
    ¬SpanIs (fun {_} W m g => do let p ← spanE W m g; return if p.1 < 0 then (0, 0) else p) ∧
    ¬SpanIs (fun {_} W m g => do return (← startE W m g, ← endE W m g)) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd (span_unique h (w0 false) m0 (some 2) [] m0_ok) (by decide +kernel)
  · exact absurd (span_unique h (w0 false) m0 (some 2) [] m0_ok) (by decide +kernel)
  · exact absurd (span_unique h (w0 false) m0 (some 3) [] m0_ok) (by decide +kernel)
  · exact absurd (span_unique h (w0 false) m0 (some 2) [] m0_ok) (by decide +kernel)

/-- The hypotheses of `MatchPlain` hold of that world. -/
theorem plain_w0 : Plain (w0 false) m0 (.str [97, 98, 99] true "str") [(100, 1), (104, 2)] [] where
  marks := m0_ok
  str := rfl
  subject := rfl
  good := .inl rfl
  noIndex := by decide
  lookup := ⟨_, rfl, by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨200, rfl, rfl⟩
    · exact ⟨203, rfl, rfl⟩⟩
  small := by decide
  next i := ⟨7, by
    match i with
    | 0 | 1 => rfl
    | i + 2 => rfl⟩
  distinct := by decide
  insert _ _ _ _ _ := rfl

end

end PyLean.TextLibs.Re.Sre.Live
