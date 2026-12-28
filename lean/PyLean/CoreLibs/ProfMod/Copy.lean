import PyLean.CoreLibs.ProfMod.MainWay

/-! Lib/profile.py: whose dict of callers the stats have, and a command that is a code object. -/

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace PyLean.CoreLibs.ProfMod
open PyLean.Binary64 PyLean.CoreLibs.PstatsMod

/-! ### snapshot_stats with dicts that are objects -/

/-- `(cc, ns, tt, ct, callers)` and `(cc, nc, tt, ct, callers)`; the dict of callers is an object, known by its address. -/
structure Tuple where
  cc : Int
  n : Int
  tt : Num
  ct : Num
  callers : Nat
  deriving DecidableEq, Repr
/-- The two attributes; the dicts by their addresses, those from `next` on not used yet -/
structure Held where
  timings : Dict Func Tuple
  stats : Option (Dict Func Tuple)
  mem : Nat → Dict Func Int
  next : Nat
/-- One round of :413-418: `callers.copy()` is a new dict; the calls are added up over it. -/
def copyStep (r : Dict Func Tuple × (Nat → Dict Func Int) × Nat) (p : Func × Tuple) : Dict Func Tuple × (Nat → Dict Func Int) × Nat :=
  let callers := r.2.1 p.2.callers
  (r.1.set p.1 ⟨p.2.cc, callers.foldl (fun nc q => nc + q.2) 0, p.2.tt, p.2.ct, r.2.2⟩, (fun a => if a = r.2.2 then callers else r.2.1 a), r.2.2 + 1)
/-- `snapshot_stats`, :411-418 -/
def snapshotHeld (s : Held) : Held :=
  let r := s.timings.foldl copyStep ([], s.mem, s.next)
  { s with stats := some r.1, mem := r.2.1, next := r.2.2 }
/-- The stats have the functions of the timings in their order, each with its numbers, the sum of its calls, and a dict of callers of its own: a new one with the same items. Nothing that was there before changes, `timings` and its dicts least of all. So what the profiler adds to its dicts later is not seen in stats that were made before. -/
def CopyLaw (f : Held → Held) : Prop := ∀ s, s.timings.keys.Nodup → (∀ p ∈ s.timings, p.2.callers < s.next) →
  (f s).timings = s.timings ∧ (∀ a < s.next, (f s).mem a = s.mem a) ∧ ∃ st, (f s).stats = some st ∧ st.keys = s.timings.keys ∧
  (∀ k e, s.timings.get k = some e → ∃ x, st.get k = some x ∧ x.cc = e.cc ∧ x.n = ((s.mem e.callers).map (·.2)).sum ∧ x.tt = e.tt ∧ x.ct = e.ct ∧ (f s).mem x.callers = s.mem e.callers ∧ s.next ≤ x.callers) ∧
  (st.map (·.2.callers)).Nodup
theorem calls_sum (d : Dict Func Int) (n : Int) : d.foldl (fun nc q => nc + q.2) n = n + (d.map (·.2)).sum := by
  induction d generalizing n with
  | nil => simp
  | cons p d ih => rw [List.foldl_cons, ih, List.map_cons, List.sum_cons]; omega
theorem set_new {K V : Type} [DecidableEq K] (d : Dict K V) (k : K) (v : V) (h : k ∉ d.keys) : d.set k v = d ++ [(k, v)] := by
  induction d with
  | nil => rfl
  | cons p d ih =>
    simp only [Dict.keys, List.map_cons, List.mem_cons, not_or] at h
    have := ih h.2
    unfold Dict.set; rw [if_neg (Ne.symm h.1), this]; rfl
theorem copy_loop (mem : Nat → Dict Func Int) (n : Nat) (l : Dict Func Tuple) (hl : ∀ p ∈ l, p.2.callers < n) : ∀ (d : Dict Func Tuple) (m : Nat → Dict Func Int) (a : Nat),
    n ≤ a → (∀ i < n, m i = mem i) → (d.keys ++ Dict.keys l).Nodup → ∃ e : Dict Func Tuple, l.foldl copyStep (d, m, a) = (d ++ e, (l.foldl copyStep (d, m, a)).2.1, a + l.length) ∧
      (∀ i < a, (l.foldl copyStep (d, m, a)).2.1 i = m i) ∧ e.keys = Dict.keys l ∧ e.map (·.2.callers) = List.range' a l.length ∧
      ∀ j (h : j < l.length), ∃ x : Tuple, e[j]? = some (l[j].1, x) ∧ x.cc = l[j].2.cc ∧ x.n = ((mem l[j].2.callers).map (·.2)).sum ∧ x.tt = l[j].2.tt ∧ x.ct = l[j].2.ct ∧ x.callers = a + j ∧
        (l.foldl copyStep (d, m, a)).2.1 (a + j) = mem l[j].2.callers := by
  induction l with
  | nil => intro d m a _ _ _; exact ⟨[], by simp, fun _ _ => rfl, rfl, rfl, fun j h => absurd h (by simp)⟩
  | cons p l ih =>
    intro d m a ha hm hd
    have hp := hl p (by simp)
    have hk : p.1 ∉ d.keys := by
      intro h; have := (List.nodup_append.1 hd).2.2 _ h p.1 (by simp [Dict.keys]); exact this rfl
    have hs : copyStep (d, m, a) p = (d ++ [(p.1, ⟨p.2.cc, ((mem p.2.callers).map (·.2)).sum, p.2.tt, p.2.ct, a⟩)], (fun i => if i = a then mem p.2.callers else m i), a + 1) := by
      unfold copyStep; dsimp only; rw [hm _ hp, calls_sum, set_new _ _ _ hk]; simp
    rw [List.foldl_cons, hs]
    obtain ⟨e, h1, h2, h3, h4, h5⟩ := ih (fun q hq => hl q (by simp [hq])) (d ++ [(p.1, ⟨p.2.cc, ((mem p.2.callers).map (·.2)).sum, p.2.tt, p.2.ct, a⟩)]) (fun i => if i = a then mem p.2.callers else m i) (a + 1) (by omega)
      (fun i hi => by rw [if_neg (by omega)]; exact hm i hi) (by simpa [Dict.keys, List.append_assoc] using hd)
    refine ⟨(p.1, ⟨p.2.cc, ((mem p.2.callers).map (·.2)).sum, p.2.tt, p.2.ct, a⟩) :: e, ?_, ?_, ?_, ?_, ?_⟩
    · rw [h1]; simp [Nat.add_assoc, Nat.add_comm 1]
    · intro i hi; rw [h2 i (by omega), if_neg (by omega)]
    · simp only [Dict.keys, List.map_cons] at h3 ⊢; rw [h3]
    · rw [List.map_cons, h4, List.length_cons, List.range'_succ]
    · intro j hj
      cases j with
      | zero => exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, by have := h2 a (by omega); rw [if_pos rfl] at this; exact this⟩
      | succ j =>
        obtain ⟨x, g1, g2, g3, g4, g5, g6, g7⟩ := h5 j (by simpa using hj)
        exact ⟨x, g1, g2, g3, g4, g5, by omega, by rw [show a + (j + 1) = a + 1 + j by omega]; exact g7⟩
theorem get_at {V : Type} (d : Dict Func V) (hd : d.keys.Nodup) (j : Nat) (k : Func) (v : V) (h : d[j]? = some (k, v)) : d.get k = some v := by
  induction d generalizing j with
  | nil => simp at h
  | cons p d ih =>
    simp only [Dict.keys, List.map_cons, List.nodup_cons] at hd
    cases j with
    | zero => simp at h; subst h; simp [Dict.get]
    | succ j =>
      have hm : (k, v) ∈ d := List.mem_of_getElem? (by simpa using h)
      have hp : p.1 ≠ k := fun e => hd.1 (List.mem_map.2 ⟨_, hm, e.symm⟩)
      unfold Dict.get; rw [if_neg hp]; exact ih hd.2 j (by simpa using h)
theorem at_get {V : Type} (d : Dict Func V) (k : Func) (v : V) (h : d.get k = some v) : ∃ j, ∃ hj : j < d.length, d[j] = (k, v) := by
  induction d with
  | nil => cases h
  | cons p d ih =>
    unfold Dict.get at h; split at h
    · next hp => cases h; exact ⟨0, by simp, Prod.ext hp rfl⟩
    · obtain ⟨j, hj, he⟩ := ih h; exact ⟨j + 1, by simpa using hj, by simpa using he⟩
theorem copy_law : CopyLaw snapshotHeld := by
  intro s hk hn
  obtain ⟨e, h1, h2, h3, h4, h5⟩ := copy_loop s.mem s.next s.timings hn [] s.mem s.next (Nat.le_refl _) (fun _ _ => rfl) (by simpa [Dict.keys] using hk)
  unfold snapshotHeld; dsimp only
  refine ⟨rfl, h2, e, by rw [h1]; rfl, h3, fun k t ht => ?_, by rw [h4]; exact List.nodup_range'⟩
  obtain ⟨j, hj, he⟩ := at_get _ _ _ ht
  obtain ⟨x, g1, g2, g3, g4, g5, g6, g7⟩ := h5 j hj
  rw [he] at g1 g2 g3 g4 g5 g7
  exact ⟨x, get_at _ (h3 ▸ hk) j _ _ g1, g2, g3, g4, g5, by rw [g6]; exact g7, by omega⟩
/-- Without `callers = callers.copy()` -/
def wHe1 (s : Held) : Held := { s with stats := some (s.timings.map fun p => (p.1, { p.2 with n := ((s.mem p.2.callers).map (·.2)).sum })) }
/-- One new dict for all -/
def wHe2 (s : Held) : Held := { snapshotHeld s with stats := (snapshotHeld s).stats.map fun st => st.map fun p => (p.1, { p.2 with callers := s.next }) }
/-- The copies go into `timings`, and the stats have the old dicts. -/
def wHe3 (s : Held) : Held := { snapshotHeld s with timings := s.timings.zipIdx.map fun p => (p.1.1, { p.1.2 with callers := s.next + p.2 }), stats := (wHe1 s).stats }
def hh : Held := ⟨[(fa, ⟨1, 0, .i 1, .i 1, 0⟩), (fc, ⟨1, 0, .i 1, .i 1, 1⟩)], none, fun a => if a = 0 then [(fb, 2)] else [(fb, 3)], 2⟩
theorem wHe1_no : ¬CopyLaw wHe1 := fun h => by
  obtain ⟨_, _, st, h1, _, h2, _⟩ := h hh (by decide) (by decide)
  cases h1
  obtain ⟨x, h3, _, _, _, _, _, h4⟩ := h2 fa ⟨1, 0, .i 1, .i 1, 0⟩ (by decide)
  have : x.callers = 0 := by have := congrArg (·.map Tuple.callers) h3; revert this; simp [Dict.get, hh, fa]; exact fun h => h.symm
  rw [this] at h4; exact absurd h4 (by decide)
theorem wHe2_no : ¬CopyLaw wHe2 := fun h => by
  obtain ⟨_, _, st, h1, _, _, h2⟩ := h hh (by decide) (by decide)
  cases h1; revert h2; decide
theorem wHe3_no : ¬CopyLaw wHe3 := fun h => absurd (h hh (by decide) (by decide)).1 (by decide)

/-! ### A script: the command is a code object -/

/-- A name of a function in the stats: a text, or the code object that `set_cmd` was given, :353-356, with its repr -/
inductive Name where
  | text (t : Txt) | code (id : Nat) (repr : Txt)
  deriving DecidableEq, Repr
def Name.str : Name → Txt | .text t => t | .code _ r => r
/-- An item of the stats: file, line, name, numbers -/
structure Item where
  file : Txt
  line : Int
  name : Name
  entry : Entry
  deriving DecidableEq, Repr
/-- An item with the text of the code object in place of it -/
def Item.plain (p : Item) : Func × Entry := (⟨p.file, p.line, p.name.str⟩, p.entry)
/-- `l < r` or `l > r` (`op`) in the column `i` of the tuples of Lib/pstats.py:264-266: a code object has no order (Objects/object.c). -/
def less (op : String) (i : Nat) (l r : Item) : R Bool :=
  let ty : Name → Option String := fun | .text _ => none | .code .. => some "code"
  if i = 6 ∧ (ty l.name ≠ none ∨ ty r.name ≠ none) then
    .error (.typeError (tx ("'" ++ op ++ "' not supported between instances of '" ++ (ty l.name).getD "str" ++ "' and '" ++ (ty r.name).getD "str" ++ "'")))
  else .ok (if op = "<" then (cell l.plain i).lt (cell r.plain i) else (cell r.plain i).lt (cell l.plain i))
/-- `TupleComp.compare`, Lib/pstats.py:567-575 -/
def compareItems (l r : Item) : List (Nat × Int) → R Int
  | [] => .ok 0
  | (i, d) :: sel => match less "<" i l r with
    | .error e => .error e
    | .ok true => .ok (-d)
    | .ok false => match less ">" i l r with
      | .error e => .error e
      | .ok true => .ok d
      | .ok false => compareItems l r sel
/-- One more item into a sorted list, from behind: it goes over those that are greater. -/
def insertItem (sel : List (Nat × Int)) (a : Item) : List Item → R (List Item)
  | [] => .ok [a]
  | b :: l => match compareItems a b sel with
    | .error e => .error e
    | .ok n => if n < 0 then match insertItem sel a l with
        | .error e => .error e
        | .ok l => .ok (b :: l)
      else .ok (a :: b :: l)
/-- `stats_list.sort(...)`: stable, and an exception of a comparison ends it. The first comparison of `list.sort` is that of the second item with the first (Objects/listobject.c, `count_run`), as here; `done` is the sorted part, the greatest first. -/
def sortItems (sel : List (Nat × Int)) : List Item → List Item → R (List Item)
  | done, [] => .ok done.reverse
  | done, a :: l => match insertItem sel a done with
    | .error e => .error e
    | .ok done => sortItems sel done l
/-- `python -m profile -s word script.py`, or `runctx` with a code object and `sort=word`: the stats begin with the made-up function `profiler` of `__init__` and that of the script. -/
def scriptStats (id : Nat) (repr : Txt) (e e' : Entry) (rest : List Item) : List Item := ⟨tx "profile", 0, .text (tx "profiler"), e⟩ :: ⟨tx "profile", 0, .code id repr, e'⟩ :: rest
/-- Every word of `Stats.sort_arg_dict_default` sorts the stats of a script. -/
def ScriptSorts : Prop := ∀ word sel ty id repr e e' rest, (word, sel, ty) ∈ sortDefault → ∃ r, sortItems sel [] (scriptStats id repr e e' rest) = .ok r
/-- What is true: `name` and `nfl` always end in the TypeError at the first comparison, and every other word sorts. -/
def ScriptSortsBut : Prop := ∀ word sel ty id repr e e' rest, (word, sel, ty) ∈ sortDefault →
  (word ∈ [tx "name", tx "nfl"] → sortItems sel [] (scriptStats id repr e e' rest) = .error (.typeError (tx "'<' not supported between instances of 'code' and 'str'"))) ∧
  (word ∉ [tx "name", tx "nfl"] → ∃ r, sortItems sel [] (scriptStats id repr e e' rest) = .ok r)
theorem less_fine (op : String) (i : Nat) (hi : i ≠ 6) (l r : Item) : ∃ b, less op i l r = .ok b := ⟨_, if_neg fun h => hi h.1⟩
theorem compare_fine (l r : Item) (sel : List (Nat × Int)) (h : ∀ p ∈ sel, p.1 ≠ 6) : ∃ n, compareItems l r sel = .ok n := by
  induction sel with
  | nil => exact ⟨_, rfl⟩
  | cons p sel ih =>
    obtain ⟨i, d⟩ := p
    have hi : i ≠ 6 := h (i, d) (by simp)
    obtain ⟨n, hn⟩ := ih fun q hq => h q (by simp [hq])
    obtain ⟨b, hb⟩ := less_fine "<" i hi l r
    obtain ⟨c, hc⟩ := less_fine ">" i hi l r
    unfold compareItems; rw [hb, hc]
    cases b <;> cases c <;> first | exact ⟨_, rfl⟩ | exact ⟨n, hn⟩
theorem insert_fine (sel : List (Nat × Int)) (h : ∀ p ∈ sel, p.1 ≠ 6) (a : Item) (l : List Item) : ∃ r, insertItem sel a l = .ok r := by
  induction l with
  | nil => exact ⟨_, rfl⟩
  | cons b l ih =>
    obtain ⟨n, hn⟩ := compare_fine a b sel h
    obtain ⟨r, hr⟩ := ih
    unfold insertItem; rw [hn, hr]; dsimp only; split <;> exact ⟨_, rfl⟩
theorem sort_fine (sel : List (Nat × Int)) (h : ∀ p ∈ sel, p.1 ≠ 6) (l : List Item) : ∀ done, ∃ r, sortItems sel done l = .ok r := by
  induction l with
  | nil => intro done; exact ⟨_, rfl⟩
  | cons a l ih => intro done; obtain ⟨r, hr⟩ := insert_fine sel h a done; unfold sortItems; rw [hr]; exact ih r
theorem scriptSortsBut_proven : ScriptSortsBut := by
  intro word sel ty id repr e e' rest h
  have key : ∀ p ∈ sortDefault, (p.1 ∈ [tx "name", tx "nfl"] → ∃ d l, p.2.1 = (6, d) :: l) ∧ (p.1 ∉ [tx "name", tx "nfl"] → ∀ q ∈ p.2.1, q.1 ≠ 6) := by
    intro p hp
    have h1 : ∀ p ∈ sortDefault, (p.1 ∈ [tx "name", tx "nfl"] → (p.2.1.head?.map (·.1)) = some 6) ∧ (p.1 ∉ [tx "name", tx "nfl"] → ∀ q ∈ p.2.1, q.1 ≠ 6) := by decide +kernel
    refine ⟨fun h2 => ?_, (h1 p hp).2⟩
    have := (h1 p hp).1 h2
    rcases h3 : p.2.1 with _ | ⟨⟨i, d⟩, l⟩ <;> rw [h3] at this <;> simp at this
    exact ⟨d, l, by rw [this]⟩
  refine ⟨fun h1 => ?_, fun h1 => sort_fine sel ((key _ h).2 h1) _ _⟩
  obtain ⟨d, l, h2⟩ := (key _ h).1 h1
  dsimp only at h2; subst h2
  rfl
theorem scriptSorts_refuted : ¬ScriptSorts := fun h => by
  obtain ⟨r, h1⟩ := h (tx "name") [(6, 1)] (tx "function name") 0 [] (en 1 1 []) (en 1 1 []) [] (by decide)
  rw [(scriptSortsBut_proven (tx "name") [(6, 1)] (tx "function name") 0 [] (en 1 1 []) (en 1 1 []) [] (by decide)).1 (by decide)] at h1
  cases h1
/-- With texts alone the comparison is that of pstats. -/
theorem compare_texts (l r : Item) (hl : ∃ t, l.name = .text t) (hr : ∃ t, r.name = .text t) (sel : List (Nat × Int)) : compareItems l r sel = .ok (PstatsMod.compare Cell.lt sel (cell l.plain) (cell r.plain)) := by
  obtain ⟨a, ha⟩ := hl; obtain ⟨b, hb⟩ := hr
  induction sel with
  | nil => rfl
  | cons p sel ih =>
    obtain ⟨i, d⟩ := p
    unfold compareItems less PstatsMod.compare
    simp only [ha, hb, ne_eq, not_true_eq_false, or_self, and_false, if_false, ih]
    rcases (cell l.plain i).lt (cell r.plain i) <;> rcases (cell r.plain i).lt (cell l.plain i) <;> rfl
end PyLean.CoreLibs.ProfMod
