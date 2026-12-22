import PyLean.TextLibs.ReSreLoops

/-!
The loops of `Modules/_sre/sre.c` (`findall`, `split`, `pattern_subx`), CPython 3.15.2, stated
exactly over the sequence of matches the engine oracle finds.

`Hits eng env G k st ms stE` says: starting with engine call `k` from loop state `st`, the loop
condition `G` held and the searches `k, k+1, ...` each succeeded, leaving the states `ms` (one per
match: `start`/`ptr` its span, the marks its groups), and the loop state is then `stE`. Each search
starts from `searchIn st`, the state `state_reset` and `state.ptr = state.start` leave (written out
field by field, not through `stateReset`), and after each match the next loop state is `nextFrom`:
`must_advance = (ptr == start)`, `start = ptr` (the empty-match advance rule).

`Forward` is what `sre_search` (`Modules/_sre/sre_lib.h`) guarantees and the only assumption on the
oracle: a match lies in `[state->start, endpos]` and, under `must_advance`, ends past
`state->start`. It bounds the number of matches by `2 * endpos + 1` (`hits_length`), so the loops'
fuel never runs out.
-/

namespace PyLean.TextLibs.Re.Sre

open PyLean PyLean.TextLibs.Re

/-- The state each loop hands `sre_search`: `state_reset` (`lastmark`, `lastindex` `-1`, no repeat,
no data stack, the marks kept), then `state.ptr = state.start`. -/
def searchIn (st : SSt) : SSt :=
  { st with ptr := st.start, lastmark := -1, lastindex := -1, repeat_ := none, reps := #[] }

/-- The loop state after a match `(start, ptr)`: `state.must_advance = (state.ptr == state.start);
state.start = state.ptr;` (`sre.c:988-989`, `:1142-1143`, `:1368-1369`). -/
def nextFrom (st : SSt) : SSt := { st with mustAdvance := st.ptr == st.start, start := st.ptr }

theorem reset_eq (st : SSt) : stateReset { st with ptr := st.start } = searchIn st := rfl

/-- The successful searches of a loop, from call `k` and loop state `st`. -/
inductive Hits (eng : Eng) (env : Env) (G : Nat → SSt → Prop) : Nat → SSt → List SSt → SSt → Prop
  | nil (k : Nat) (st : SSt) : Hits eng env G k st [] st
  | cons (k : Nat) (st : SSt) (status : Int) (st' : SSt) (ms : List SSt) (stE : SSt) :
      G k st → eng k true env (searchIn st) = .done status st' → 0 < status →
      Hits eng env G (k + 1) (nextFrom st') ms stE → Hits eng env G k st (st' :: ms) stE

/-- What `sre_search` guarantees of a match it reports. -/
def Forward (eng : Eng) (env : Env) (endpos : Nat) : Prop :=
  ∀ k st status st', eng k true env (searchIn st) = .done status st' → 0 < status →
    st.start ≤ st'.start ∧ st'.start ≤ st'.ptr ∧ st'.ptr ≤ endpos ∧
    (st.mustAdvance = true → st.start < st'.ptr)

def phi (st : SSt) : Nat := 2 * st.start + (if st.mustAdvance then 1 else 0)

theorem hits_phi {eng : Eng} {env : Env} {G : Nat → SSt → Prop} {endpos : Nat} (hF : Forward eng env endpos)
    {k : Nat} {st : SSt} {ms : List SSt} {stE : SSt} (h : Hits eng env G k st ms stE) :
    phi st + ms.length ≤ phi stE ∧ (ms = [] → stE = st) ∧ (ms ≠ [] → phi stE ≤ 2 * endpos + 1) := by
  induction h with
  | nil => simp
  | cons k st status st' ms stE hg he hpos hr ih =>
    obtain ⟨h1, h2, h3, h4⟩ := hF k st status st' he hpos
    have hstep : phi st + 1 ≤ phi (nextFrom st') ∧ phi (nextFrom st') ≤ 2 * endpos + 1 := by
      unfold phi nextFrom
      dsimp only
      cases hm : st.mustAdvance <;> by_cases hp : st'.ptr = st'.start <;> simp [hm, hp] at h4 ⊢ <;> omega
    obtain ⟨i1, i2, i3⟩ := ih
    refine ⟨?_, by simp, fun _ => ?_⟩
    · simp only [List.length_cons]; omega
    · by_cases hms : ms = []
      · rw [i2 hms]; exact hstep.2
      · exact i3 hms

theorem hits_length {eng : Eng} {env : Env} {G : Nat → SSt → Prop} {endpos : Nat} (hF : Forward eng env endpos)
    {k : Nat} {st : SSt} {ms : List SSt} {stE : SSt} (h : Hits eng env G k st ms stE) :
    ms.length ≤ 2 * endpos + 1 := by
  obtain ⟨h1, -, h3⟩ := hits_phi hF h
  by_cases hms : ms = []
  · simp [hms]
  · have := h3 hms; omega

/-- With `endpos ≤ len`, the matches leave the loops fuel for the call that ends them. -/
theorem hits_fuel {eng : Eng} {p : PatO} {s : State} {G : Nat → SSt → Prop}
    (hF : Forward eng (s.env p) s.endpos) (hle : s.endpos ≤ s.g.length)
    {k : Nat} {st : SSt} {ms : List SSt} {stE : SSt} (h : Hits eng (s.env p) G k st ms stE) :
    ms.length < loopFuel s := by
  have := hits_length hF h
  unfold loopFuel; omega

theorem clamp_le (n : Int) (len : Nat) : clamp n len ≤ len := by
  unfold clamp; split
  · omega
  · split
    · omega
    · omega

theorem stateInit_endpos {p : PatO} {o : SObj} {a b : Int} {s : State} (h : stateInit p o a b = .ok s) :
    s.endpos ≤ s.g.length := by
  rw [(stateInit_ok h).2.2.2.2.2.2]; exact clamp_le _ _

/-! ### `findall` -/

/-- A group's text in `findall`: `state_getslice(state, index, string, 1)`, i.e. its slice, or the
empty slice `''`/`b''` of the subject when the group is unset (`sre.c:663-668`). -/
def groupText (s : State) (st : SSt) (index : Nat) : Py Val :=
  let i : Nat := (index - 1) * 2
  if (i : Int) ≥ st.lastmark ∨ markAt st i = none ∨ markAt st (i + 1) = none then
    getslice s.g.isbytes s.g.data s.string 0 0
  else
    let a := (markAt st i).getD 0
    let b := (markAt st (i + 1)).getD 0
    if a > b then .error wrongSpan else getslice s.g.isbytes s.g.data s.string a b

theorem stateGetslice_true (s : State) (st : SSt) (index : Nat) :
    stateGetslice s st index true = some <$> groupText s st index := by
  unfold stateGetslice groupText
  dsimp only
  have e1 : ((markAt st ((index - 1) * 2)).isNone = true) ↔ markAt st ((index - 1) * 2) = none :=
    Option.isNone_iff_eq_none
  have e2 : ((markAt st ((index - 1) * 2 + 1)).isNone = true) ↔ markAt st ((index - 1) * 2 + 1) = none :=
    Option.isNone_iff_eq_none
  by_cases c : (((index - 1) * 2 : Nat) : Int) ≥ st.lastmark ∨ markAt st ((index - 1) * 2) = none ∨
      markAt st ((index - 1) * 2 + 1) = none
  · rw [if_pos (by rw [e1, e2]; exact c), if_pos c]
    rfl
  · rw [if_neg (by rw [e1, e2]; exact c), if_neg c]
    split
    · rfl
    · rfl

theorem mapM_some {α β : Type} (g : α → Py β) :
    ∀ l : List α, l.mapM (fun x => some <$> g x) = (fun xs => xs.map some) <$> l.mapM g
  | [] => rfl
  | x :: xs => by
    rw [List.mapM_cons, List.mapM_cons, mapM_some g xs]
    cases g x <;> cases xs.mapM g <;> rfl

/-- The item `findall` appends for one match (`sre.c:954-981`). -/
theorem findItem_eq (p : PatO) (s : State) (st : SSt) :
    (p.groups = 0 → findItem p s st = FItem.one <$> getslice s.g.isbytes s.g.data s.string st.start st.ptr) ∧
    (p.groups = 1 → findItem p s st = FItem.one <$> groupText s st 1) ∧
    (2 ≤ p.groups → findItem p s st =
      FItem.tuple <$> (List.range p.groups).mapM (fun i => groupText s st (i + 1))) := by
  refine ⟨fun h => by simp [findItem, h], fun h => ?_, fun h => ?_⟩
  · rw [findItem, if_neg (by omega), if_pos h, stateGetslice_true]
    cases groupText s st 1 <;> rfl
  · simp only [findItem, show p.groups ≠ 0 by omega, show p.groups ≠ 1 by omega, ↓reduceIte,
      stateGetslice_true, mapM_some]
    cases (List.range p.groups).mapM (fun i => groupText s st (i + 1)) with
    | error e => rfl
    | ok vs =>
      show Except.ok (FItem.tuple ((vs.map some).map (·.getD default))) = Except.ok (FItem.tuple vs)
      simp [Function.comp_def]

theorem findallLoop_hits (eng : Eng) (p : PatO) (s : State) {k : Nat} {st : SSt} {ms : List SSt} {stE : SSt}
    (h : Hits eng (s.env p) (fun _ st => st.start ≤ s.endpos) k st ms stE) :
    ∀ fuel, ms.length < fuel →
      findallLoop eng p s fuel k st = (do
        let xs ← ms.mapM (findItem p s)
        let r ← findallLoop eng p s (fuel - ms.length) (k + ms.length) stE
        pure (xs ++ r)) := by
  induction h with
  | nil k st =>
    intro fuel _
    simp only [List.mapM_nil, List.length_nil, Nat.sub_zero, Nat.add_zero]
    cases findallLoop eng p s fuel k st <;> rfl
  | cons k st status st' ms stE hg he hpos hr ih =>
    intro fuel hfuel
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp at hfuel; omega⟩
    have hf : f + 1 - (st' :: ms).length = f - ms.length := by simp
    have hk : k + (st' :: ms).length = k + 1 + ms.length := by simp; omega
    rw [hf, hk]
    rw [findallLoop.eq_2]
    rw [if_neg (Nat.not_lt.mpr hg), reset_eq, he]
    dsimp only
    rw [if_neg (by omega)]
    rw [show ({ st' with mustAdvance := st'.ptr == st'.start, start := st'.ptr } : SSt) = nextFrom st' from rfl,
      ih f (by simp at hfuel; omega), List.mapM_cons]
    cases findItem p s st' <;> cases ms.mapM (findItem p s) <;>
      cases findallLoop eng p s (f - ms.length) (k + 1 + ms.length) stE <;> rfl

theorem findall_eq {eng : Eng} {p : PatO} {o : SObj} {pos endpos : IArg} {a b : Int} {s : State}
    (h1 : ssizeArg pos = .ok a) (h2 : ssizeArg endpos = .ok b) (h3 : stateInit p o a b = .ok s) :
    findall eng p o pos endpos = findallLoop eng p s (loopFuel s) 0 s.st := by
  simp [findall, h1, h2, h3, bind, Except.bind]

/-- `Pattern.findall` (`_sre_SRE_Pattern_findall_impl`, `Modules/_sre/sre.c:916-1000`) over the
matches `ms` the engine finds from `pos` while `start <= endpos` (`:934`), each search from the reset
state (`:938-942`) and the next from the end of the last, with `must_advance` after an empty one
(`:988-989`): when the loop then ends (`start` past `endpos`, or a search that finds nothing,
`:946-948`), the list is exactly one item per match, in order, and the first failing item's error;
an engine exception or negative status at the next search comes after the items' errors. The item
is the whole match `string[start:end]` for a pattern without groups, group 1's text for one
group, and the tuple of every group's text for more, an unset group being `''` or `b''`
(`:954-981`). The engine is assumed `Forward`. Previous statement (`FindallSpec`): the argument
order and the errors of the first search. -/
def FindallRunSpec : Prop :=
  (∀ (eng : Eng) (p : PatO) (o : SObj) (pos endpos : IArg) (a b : Int) (s : State),
    ssizeArg pos = .ok a → ssizeArg endpos = .ok b → stateInit p o a b = .ok s →
    Forward eng (s.env p) s.endpos →
    ∀ ms stE, Hits eng (s.env p) (fun _ st => st.start ≤ s.endpos) 0 s.st ms stE →
      ((s.endpos < stE.start ∨ ∃ st, eng ms.length true (s.env p) (searchIn stE) = .done 0 st) →
        findall eng p o pos endpos = ms.mapM (findItem p s)) ∧
      (stE.start ≤ s.endpos → ∀ e st, eng ms.length true (s.env p) (searchIn stE) = .exc e st →
        findall eng p o pos endpos = (ms.mapM (findItem p s) >>= fun _ => .error e)) ∧
      (stE.start ≤ s.endpos → ∀ status st, status < 0 →
        eng ms.length true (s.env p) (searchIn stE) = .done status st →
        findall eng p o pos endpos = (ms.mapM (findItem p s) >>= fun _ => .error (patternError status)))) ∧
  (∀ (p : PatO) (s : State) (st : SSt),
    (p.groups = 0 → findItem p s st = FItem.one <$> getslice s.g.isbytes s.g.data s.string st.start st.ptr) ∧
    (p.groups = 1 → findItem p s st = FItem.one <$> groupText s st 1) ∧
    (2 ≤ p.groups → findItem p s st =
      FItem.tuple <$> (List.range p.groups).mapM (fun i => groupText s st (i + 1)))) ∧
  (∀ (s : State) (st : SSt) (index : Nat), let i : Nat := (index - 1) * 2
    ((i : Int) ≥ st.lastmark ∨ markAt st i = none ∨ markAt st (i + 1) = none) →
      groupText s st index = getslice s.g.isbytes s.g.data s.string 0 0)

theorem findallRun_proven : FindallRunSpec := by
  refine ⟨fun eng p o pos endpos a b s h1 h2 h3 hF ms stE hh => ?_, fun p s st => findItem_eq p s st,
    fun s st index hc => by simp only [groupText]; rw [if_pos hc]⟩
  have hfuel := hits_fuel hF (stateInit_endpos h3) hh
  have hl := findallLoop_hits eng p s hh (loopFuel s) hfuel
  rw [Nat.zero_add] at hl
  obtain ⟨r, hr⟩ : ∃ r, loopFuel s - ms.length = r + 1 := ⟨loopFuel s - ms.length - 1, by omega⟩
  rw [findall_eq h1 h2 h3, hl, hr]
  refine ⟨fun hend => ?_, fun hle e st he => ?_, fun hle status st hneg he => ?_⟩
  · have : findallLoop eng p s (r + 1) ms.length stE = .ok [] := by
      unfold findallLoop
      rcases hend with hlt | ⟨st, he⟩
      · rw [if_pos hlt]
      · by_cases hlt : stE.start > s.endpos
        · rw [if_pos hlt]
        · rw [if_neg hlt, reset_eq, he]; rfl
    rw [this]
    cases ms.mapM (findItem p s) <;> simp [bind, Except.bind, pure, Except.pure]
  · have : findallLoop eng p s (r + 1) ms.length stE = .error e := by
      unfold findallLoop
      rw [if_neg (by omega), reset_eq, he]
    rw [this]
    cases ms.mapM (findItem p s) <;> rfl
  · have : findallLoop eng p s (r + 1) ms.length stE = .error (patternError status) := by
      unfold findallLoop
      rw [if_neg (by omega), reset_eq, he]
      dsimp only
      rw [if_pos (by omega), if_neg (by omega)]
    rw [this]
    cases ms.mapM (findItem p s) <;> rfl

/-! ### `split` -/

/-- The items `split` appends for the matches `ms`, from `last` (`sre.c:1117-1139`): per match the
segment `string[last:start]` before it, then each group (`state_getslice(.., 0)`: `None` when
unset); `last` becomes the end of the match. -/
def splitPieces (s : State) (groups : Nat) : Nat → List SSt → Py (List (Option Val))
  | _, [] => pure []
  | last, st :: ms => do
    let seg ← getslice s.g.isbytes s.g.data s.string last st.start
    let gs ← (List.range groups).mapM fun i => stateGetslice s st (i + 1) false
    let rest ← splitPieces s groups st.ptr ms
    pure (some seg :: gs ++ rest)

/-- The end of the last match, or `last` when there is none. -/
def endOf : Nat → List SSt → Nat
  | last, [] => last
  | _, st :: ms => endOf st.ptr ms

theorem splitLoop_hits (eng : Eng) (p : PatO) (s : State) (m : Int) {k : Nat} {st : SSt} {ms : List SSt}
    {stE : SSt} (h : Hits eng (s.env p) (fun k _ => m = 0 ∨ (k : Int) < m) k st ms stE) :
    ∀ fuel last, ms.length < fuel →
      splitLoop eng p s m fuel k (k : Int) last st = (do
        let xs ← splitPieces s p.groups last ms
        let r ← splitLoop eng p s m (fuel - ms.length) (k + ms.length) ((k + ms.length : Nat) : Int)
          (endOf last ms) stE
        pure (xs ++ r.1, r.2)) := by
  induction h with
  | nil k st =>
    intro fuel last _
    simp only [splitPieces, endOf, List.length_nil, Nat.sub_zero, Nat.add_zero]
    rcases splitLoop eng p s m fuel k (k : Int) last st with _ | ⟨_, _⟩ <;> rfl
  | cons k st status st' ms stE hg he hpos hr ih =>
    intro fuel last hfuel
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp at hfuel; omega⟩
    have hf : f + 1 - (st' :: ms).length = f - ms.length := by simp
    have hk : k + (st' :: ms).length = k + 1 + ms.length := by simp; omega
    rw [hf, hk]
    rw [splitLoop.eq_2]
    rw [if_neg (fun hn => hn hg), reset_eq, he]
    dsimp only
    rw [if_neg (by omega)]
    rw [show ({ st' with mustAdvance := st'.ptr == st'.start, start := st'.ptr } : SSt) = nextFrom st' from rfl,
      show (k : Int) + 1 = ((k + 1 : Nat) : Int) by omega, ih f st'.ptr (by simp at hfuel; omega)]
    simp only [splitPieces, endOf]
    cases getslice s.g.isbytes s.g.data s.string last st'.start <;>
      cases (List.range p.groups).mapM (fun i => stateGetslice s st' (i + 1) false) <;>
      cases splitPieces s p.groups st'.ptr ms <;>
      rcases splitLoop eng p s m (f - ms.length) (k + 1 + ms.length) ((k + 1 + ms.length : Nat) : Int)
        (endOf st'.ptr ms) stE with _ | ⟨_, _⟩ <;> simp [bind, Except.bind, pure, Except.pure]

theorem split_eq {eng : Eng} {p : PatO} {o : SObj} {maxsplit : IArg} {m : Int} {s : State}
    (h1 : ssizeArg maxsplit = .ok m) (h2 : stateInit p o 0 PY_SSIZE_T_MAX = .ok s) :
    split eng p o maxsplit = (do
      let r ← splitLoop eng p s m (loopFuel s) 0 ((0 : Nat) : Int) 0 s.st
      let tail ← getslice s.g.isbytes s.g.data s.string r.2 s.endpos
      pure (r.1 ++ [some tail])) := by
  have hs := stateInit_ok h2
  have hf := stateInit_full h2
  simp only [split, h1, h2, bind, Except.bind, hf.2.1]
  rfl

/-- `Pattern.split` (`_sre_SRE_Pattern_split_impl`, `Modules/_sre/sre.c:1075-1166`) over the
matches `ms` the engine finds while `!maxsplit || n < maxsplit` (`:1101`), each search from the
reset state (`:1103-1107`) and the next from the end of the last, with `must_advance` after an
empty one (`:1141-1143`): when the loop then ends (`maxsplit` reached, or a search that finds
nothing, `:1111-1113`), the list is, for each match in order, the segment from the end of the
previous match (from 0 for the first) to its start, then its groups (`None` for an unset one), and
finally the rest of the subject from the end of the last match to `endpos` (`:1147-1156`, even when
empty); an engine exception or negative status at the next search comes after those slices'
errors. The engine is assumed `Forward`. Previous statement (`SplitSpec`): the argument order, the
errors of the first search, the negative-`maxsplit` and no-match results (the subject itself for an
exact `str` or `bytes`). -/
def SplitRunSpec : Prop := ∀ (eng : Eng) (p : PatO) (o : SObj) (maxsplit : IArg) (m : Int) (s : State),
  ssizeArg maxsplit = .ok m → stateInit p o 0 PY_SSIZE_T_MAX = .ok s → Forward eng (s.env p) s.endpos →
  ∀ ms stE, Hits eng (s.env p) (fun k _ => m = 0 ∨ (k : Int) < m) 0 s.st ms stE →
    ((¬ (m = 0 ∨ (ms.length : Int) < m) ∨ ∃ st, eng ms.length true (s.env p) (searchIn stE) = .done 0 st) →
      split eng p o maxsplit = (do
        let xs ← splitPieces s p.groups 0 ms
        let tail ← getslice s.g.isbytes s.g.data s.string (endOf 0 ms) s.endpos
        pure (xs ++ [some tail]))) ∧
    ((m = 0 ∨ (ms.length : Int) < m) → ∀ e st, eng ms.length true (s.env p) (searchIn stE) = .exc e st →
      split eng p o maxsplit = (splitPieces s p.groups 0 ms >>= fun _ => .error e)) ∧
    ((m = 0 ∨ (ms.length : Int) < m) → ∀ status st, status < 0 →
      eng ms.length true (s.env p) (searchIn stE) = .done status st →
      split eng p o maxsplit = (splitPieces s p.groups 0 ms >>= fun _ => .error (patternError status)))

theorem splitRun_proven : SplitRunSpec := by
  intro eng p o maxsplit m s h1 h2 hF ms stE hh
  have hfuel := hits_fuel hF (stateInit_endpos h2) hh
  have hl := splitLoop_hits eng p s m hh (loopFuel s) 0 hfuel
  simp only [Nat.zero_add] at hl
  obtain ⟨r, hr⟩ : ∃ r, loopFuel s - ms.length = r + 1 := ⟨loopFuel s - ms.length - 1, by omega⟩
  rw [split_eq h1 h2, hl, hr]
  refine ⟨fun hend => ?_, fun hg e st he => ?_, fun hg status st hneg he => ?_⟩
  · have : splitLoop eng p s m (r + 1) ms.length (ms.length : Int) (endOf 0 ms) stE = .ok ([], endOf 0 ms) := by
      rw [splitLoop.eq_2]
      by_cases hg : m = 0 ∨ (ms.length : Int) < m
      · rcases hend with hn | ⟨st, he⟩
        · exact absurd hg hn
        · rw [if_neg (fun hn => hn hg), reset_eq, he]; rfl
      · rw [if_pos hg]
    rw [this]
    cases splitPieces s p.groups 0 ms with
    | error e => rfl
    | ok xs =>
      cases hg : getslice s.g.isbytes s.g.data s.string (endOf 0 ms) s.endpos <;>
        simp [hg, bind, Except.bind, pure, Except.pure]
  · have : splitLoop eng p s m (r + 1) ms.length (ms.length : Int) (endOf 0 ms) stE = .error e := by
      rw [splitLoop.eq_2, if_neg (fun hn => hn hg), reset_eq, he]
    rw [this]
    cases splitPieces s p.groups 0 ms <;> rfl
  · have : splitLoop eng p s m (r + 1) ms.length (ms.length : Int) (endOf 0 ms) stE =
        .error (patternError status) := by
      rw [splitLoop.eq_2, if_neg (fun hn => hn hg), reset_eq, he]
      dsimp only
      rw [if_pos (by omega), if_neg (by omega)]
    rw [this]
    cases splitPieces s p.groups 0 ms <;> rfl

/-! ### `sub`, `subn`, `pattern_subx` -/

/-- What `pattern_subx` appends for the matches `ms`, from `i` with `c` calls of a callable made
(`sre.c:1321-1366`): per match the segment `string[i:start]` when `i < start` (`subPre`), then the
replacement (`subItem`, left out when it is `None`); `i` becomes the end of the match. Also the
number of callable calls. -/
def subPieces (p : PatO) (s : State) (f : Filter) : Nat → Nat → List SSt → Py (List Val × Nat)
  | c, _, [] => pure ([], c)
  | c, i, st :: ms => do
    let pre ← subPre s i st.start
    let r ← subItem p s f c st
    let rest ← subPieces p s f r.2 st.ptr ms
    pure (pre ++ r.1.toList ++ rest.1, rest.2)

theorem subLoop_hits (eng : Eng) (p : PatO) (s : State) (f : Filter) (count : Int) {k : Nat} {st : SSt}
    {ms : List SSt} {stE : SSt} (h : Hits eng (s.env p) (fun k _ => count = 0 ∨ (k : Int) < count) k st ms stE) :
    ∀ fuel c i, ms.length < fuel →
      subLoop eng p s f count fuel k c i (k : Int) st = (do
        let xs ← subPieces p s f c i ms
        let r ← subLoop eng p s f count (fuel - ms.length) (k + ms.length) xs.2 (endOf i ms)
          ((k + ms.length : Nat) : Int) stE
        pure (xs.1 ++ r.1, r.2.1, r.2.2)) := by
  induction h with
  | nil k st =>
    intro fuel c i _
    simp only [subPieces, endOf, List.length_nil, Nat.sub_zero, Nat.add_zero, pure, Except.pure, bind,
      Except.bind]
    rcases subLoop eng p s f count fuel k c i (k : Int) st with _ | ⟨_, _, _⟩ <;> rfl
  | cons k st status st' ms stE hg he hpos hr ih =>
    intro fuel c i hfuel
    obtain ⟨fu, rfl⟩ : ∃ fu, fuel = fu + 1 := ⟨fuel - 1, by simp at hfuel; omega⟩
    have hf : fu + 1 - (st' :: ms).length = fu - ms.length := by simp
    have hk : k + (st' :: ms).length = k + 1 + ms.length := by simp; omega
    rw [hf, hk]
    rw [subLoop.eq_2]
    rw [if_neg (fun hn => hn hg), reset_eq, he]
    dsimp only
    rw [if_neg (by omega)]
    simp only [subPieces, endOf]
    cases subPre s i st'.start with
    | error e => rfl
    | ok pre =>
      rcases hi : subItem p s f c st' with _ | ⟨item, c'⟩
      · simp [bind, Except.bind]
      · simp only [bind, Except.bind]
        rw [show ({ st' with mustAdvance := st'.ptr == st'.start, start := st'.ptr } : SSt) = nextFrom st'
          from rfl, show (k : Int) + 1 = ((k + 1 : Nat) : Int) by omega, ih fu c' st'.ptr (by simp at hfuel; omega)]
        rcases subPieces p s f c' st'.ptr ms with _ | ⟨xs1, xs2⟩
        · rfl
        · simp only [bind, Except.bind, pure, Except.pure]
          rcases subLoop eng p s f count (fu - ms.length) (k + 1 + ms.length) xs2 (endOf st'.ptr ms)
            ((k + 1 + ms.length : Nat) : Int) stE with _ | ⟨_, _, _⟩ <;> simp

theorem subn_eq {eng : Eng} {ct : SObj → Py CTOut} {p : PatO} {repl : Repl} {o : SObj} {count : IArg}
    {c : Int} {f : Filter} {s : State} (h1 : ssizeArg count = .ok c) (h2 : subFilter ct repl = .ok f)
    (h3 : stateInit p o 0 PY_SSIZE_T_MAX = .ok s) :
    subn eng ct p repl o count = (do
      let r ← subLoop eng p s f c (loopFuel s) 0 0 0 ((0 : Nat) : Int) s.st
      let v ← subxFinish s r.1 r.2.1
      pure (v, r.2.2)) := by
  simp only [subn, subx, h1, h2, h3, bind, Except.bind]
  rfl

/-- `Pattern.sub`/`subn` (`Modules/_sre/sre.c:1436-1443`, `:1459-1467`) through `pattern_subx`
(`:1228-1420`) over the matches `ms` the engine finds while `!count || n < count` (`:1304`), each
search from the reset state (`:1306-1310`) and the next from the end of the last, with
`must_advance` after an empty one (`:1367-1369`): when the loop then ends (`count` reached, or a
search that finds nothing, `:1314-1316`), the result is the concatenation (`PyUnicode_Join` /
`PyBytes_Join` with the empty slice as joiner, the joiner itself when there is nothing) of, per
match in order, the segment of the subject from the end of the previous match (from 0) to its start
when not empty, and the replacement: the literal `repl` itself, the template expanded on the match
object `pattern_new_match` makes, or the callable's result on that match object (the `k`th call for
the `k`th match; `None` adds nothing); then the rest of the subject after the last match when not
empty (`:1372-1407`); `subn` pairs it with the number of matches. An engine exception or negative
status at the next search comes after the errors of those pieces. The engine is assumed `Forward`.
Previous statement (`SubSpec`): the argument order, the filter choice, the first search's errors,
and the subject itself when nothing is replaced. -/
def SubRunSpec : Prop :=
  (∀ (eng : Eng) (ct : SObj → Py CTOut) (p : PatO) (repl : Repl) (o : SObj) (count : IArg) (c : Int)
    (f : Filter) (s : State),
    ssizeArg count = .ok c → subFilter ct repl = .ok f → stateInit p o 0 PY_SSIZE_T_MAX = .ok s →
    Forward eng (s.env p) s.endpos →
    ∀ ms stE, Hits eng (s.env p) (fun k _ => c = 0 ∨ (k : Int) < c) 0 s.st ms stE →
      ((¬ (c = 0 ∨ (ms.length : Int) < c) ∨ ∃ st, eng ms.length true (s.env p) (searchIn stE) = .done 0 st) →
        subn eng ct p repl o count = (do
          let xs ← subPieces p s f 0 0 ms
          let v ← (do
            let tail ← if ((endOf 0 ms : Nat) : Int) < s.endpos then
                (fun v => [v]) <$> getslice s.g.isbytes s.g.data s.string (endOf 0 ms) s.endpos
              else pure []
            let list := xs.1 ++ tail
            let joiner ← getslice s.g.isbytes s.g.data s.string 0 0
            if list.isEmpty then pure joiner else if s.g.isbytes then bytesJoin list else unicodeJoin list)
          pure (v, (ms.length : Int))) ∧
        sub eng ct p repl o count = Prod.fst <$> subn eng ct p repl o count) ∧
      ((c = 0 ∨ (ms.length : Int) < c) → ∀ e st, eng ms.length true (s.env p) (searchIn stE) = .exc e st →
        subn eng ct p repl o count = (subPieces p s f 0 0 ms >>= fun _ => .error e)) ∧
      ((c = 0 ∨ (ms.length : Int) < c) → ∀ status st, status < 0 →
        eng ms.length true (s.env p) (searchIn stE) = .done status st →
        subn eng ct p repl o count = (subPieces p s f 0 0 ms >>= fun _ => .error (patternError status)))) ∧
  (∀ (s : State) (i b : Nat), i < b → subPre s i b = (fun v => [v]) <$> getslice s.g.isbytes s.g.data s.string i b) ∧
  (∀ (s : State) (i b : Nat), b ≤ i → subPre s i b = .ok []) ∧
  (∀ (p : PatO) (s : State) (v : Val) (c : Nat) (st : SSt), subItem p s (.literal v) c st = .ok (some v, c)) ∧
  (∀ (p : PatO) (s : State) (t : TplO) (c : Nat) (st : SSt) (m : MObj), newMatch p s 1 st = .ok (some m) →
    subItem p s (.template t) c st = (fun v => (some v, c)) <$> expandTemplate t m) ∧
  (∀ (p : PatO) (s : State) g (c : Nat) (st : SSt) (m : MObj), newMatch p s 1 st = .ok (some m) →
    subItem p s (.callable g) c st = (fun r => (r.map (fun o => (⟨o, .ret c⟩ : Val)), c + 1)) <$> g c m) ∧
  (∀ (p : PatO) (s : State) (f : Filter) (c : Nat) (st : SSt) (e : PyExc), newMatch p s 1 st = .error e →
    (∀ v, f ≠ .literal v) → subItem p s f c st = .error e)

theorem subRun_proven : SubRunSpec := by
  refine ⟨fun eng ct p repl o count c f s h1 h2 h3 hF ms stE hh => ?_, fun s i b h => ?_, fun s i b h => ?_,
    fun p s v c st => rfl, fun p s t c st m hm => ?_, fun p s g c st m hm => ?_, fun p s f c st e hm hf => ?_⟩
  · have hfuel := hits_fuel hF (stateInit_endpos h3) hh
    have hl := subLoop_hits eng p s f c hh (loopFuel s) 0 0 hfuel
    simp only [Nat.zero_add] at hl
    obtain ⟨r, hr⟩ : ∃ r, loopFuel s - ms.length = r + 1 := ⟨loopFuel s - ms.length - 1, by omega⟩
    refine ⟨fun hend => ⟨?_, rfl⟩, fun hg e st he => ?_, fun hg status st hneg he => ?_⟩ <;>
      rw [subn_eq h1 h2 h3, hl, hr]
    · have : ∀ c', subLoop eng p s f c (r + 1) ms.length c' (endOf 0 ms) (ms.length : Int) stE =
          .ok ([], endOf 0 ms, (ms.length : Int)) := by
        intro c'
        rw [subLoop.eq_2]
        by_cases hg : c = 0 ∨ (ms.length : Int) < c
        · rcases hend with hn | ⟨st, he⟩
          · exact absurd hg hn
          · rw [if_neg (fun hn => hn hg), reset_eq, he]; rfl
        · rw [if_pos hg]
      cases hp : subPieces p s f 0 0 ms with
      | error e => rfl
      | ok xs =>
        simp only [bind, Except.bind, this, pure, Except.pure, List.append_nil, subxFinish]
    · have : ∀ c', subLoop eng p s f c (r + 1) ms.length c' (endOf 0 ms) (ms.length : Int) stE = .error e := by
        intro c'
        rw [subLoop.eq_2, if_neg (fun hn => hn hg), reset_eq, he]
      cases hp : subPieces p s f 0 0 ms with
      | error e => rfl
      | ok xs => simp only [bind, Except.bind, this]
    · have : ∀ c', subLoop eng p s f c (r + 1) ms.length c' (endOf 0 ms) (ms.length : Int) stE =
          .error (patternError status) := by
        intro c'
        rw [subLoop.eq_2, if_neg (fun hn => hn hg), reset_eq, he]
        dsimp only
        rw [if_pos (by omega), if_neg (by omega)]
      cases hp : subPieces p s f 0 0 ms with
      | error e => rfl
      | ok xs => simp only [bind, Except.bind, this]
  · simp [subPre, h]
  · simp [subPre, show ¬ i < b by omega, pure, Except.pure]
  · simp only [subItem, hm, bind, Except.bind, Option.getD_some]
    cases expandTemplate t m <;> rfl
  · simp only [subItem, hm, bind, Except.bind, Option.getD_some]
    cases g c m <;> rfl
  · cases f with
    | literal v => exact absurd rfl (hf v)
    | template t => simp [subItem, hm, bind, Except.bind]
    | callable g => simp [subItem, hm, bind, Except.bind]

/-! ### The entries -/

/-- `findall`: the argument and first-search statement and the run over all matches. -/
def FindallFullSpec : Prop := FindallSpec ∧ FindallRunSpec
theorem findallFull_proven : FindallFullSpec := ⟨findall_proven, findallRun_proven⟩

/-- `split`: the argument and first-search statement and the run over all matches. -/
def SplitFullSpec : Prop := SplitSpec ∧ SplitRunSpec
theorem splitFull_proven : SplitFullSpec := ⟨split_proven, splitRun_proven⟩

/-- `sub`/`subn`: the argument, filter and first-search statement and the run over all matches. -/
def SubFullSpec : Prop := SubSpec ∧ SubRunSpec
theorem subFull_proven : SubFullSpec := ⟨sub_proven, subRun_proven⟩

end PyLean.TextLibs.Re.Sre
