import PyLean.ImportSys.MetaFix6

/-!
Complete characterisations of six `importlib.metadata` rows (CPython 3.15.2): `RawPolicy.fold`
(`_adapters.py:10-17`), `Message.__iter__` (`_adapters.py:87-88`), `Distribution.files`
(`__init__.py:583-624`), `_read_files_egginfo_installed` (`:633-659`), `packages_distributions`
(`:1147-1161`) and `_top_level_inferred` (`:1200-1206`).

Each property states, for every input, (a) the success result as an explicit equation (the whole
list or dictionary, not one step), through a trace of the external calls: a recursive `Prop`
listing what each call returned and the state after it; (b) every raising call's propagation
(here or in `RawFoldRules`, `MessageIterRules`, `FilesRules`, `FilesErrRules`, `EggPathErrRules`,
`PkgDistRules`, `PkgErrRules`); (c) the end of every loop and generator.
-/

namespace PyLean.ImportSys.Meta

open PyLean.ImportSys.Rsrc PyLean.ImportSys.CachePath

variable {S O : Type}

/-! ### Iterator traces -/

/-- `next(it)` called until the end: the items `xs` in order, then the end (`None`, or a
`StopIteration`, which `list()`/`for` read as the end, `PyIter_Next`). -/
def NextTrace (d : D S O) (it : V O) : S → List (V O) → S → Prop
  | s, [], s' => d.next it s = (s', .ok none) ∨ ∃ e : PE O, d.next it s = (s', .error e) ∧ e.isA "StopIteration" = true
  | s, x :: xs, s' => ∃ s1, d.next it s = (s1, .ok (some x)) ∧ NextTrace d it s1 xs s'

theorem drainIt_trace (d : D S O) (it : V O) : ∀ (xs : List (V O)) (n : Nat) (acc : List (V O)) (s s' : S),
    NextTrace d it s xs s' → xs.length < n → drainIt d n it acc s = (s', .ok (acc ++ xs))
  | [], 0, _, _, _, _, h => by simp at h
  | [], n + 1, acc, s, s', h, _ => by
    rcases h with h | ⟨e, h, he⟩
    · simp [drainIt, pyNext, catchC, h]
    · simp [drainIt, pyNext, catchC, h, he]
  | x :: xs, 0, _, _, _, _, h => by simp at h
  | x :: xs, n + 1, acc, s, s', ⟨s1, h1, h2⟩, hl => by
    have ih := drainIt_trace d it xs n (acc ++ [x]) s1 s' h2 (by simp at hl; omega)
    simp [drainIt, pyNext, catchC, h1, ih]

/-! ### `RawPolicy.fold` -/

theorem fmtS_str (d : D S O) (t : UStr) (s : S) : fmtS d (.str t) s = (s, .ok t) := rfl

theorem intercalate_nil' {α : Type} : ∀ L : List (List α), ([] : List α).intercalate L = L.flatten
  | [] => rfl
  | [a] => by simp [List.intercalate]
  | a :: b :: r => by
    have ih := intercalate_nil' (b :: r)
    simp only [List.intercalate, List.intersperse_cons_cons, List.flatten_cons, List.nil_append] at ih ⊢
    rw [ih]

theorem joinStrs_go_eight (M : MM S O) : ∀ (xs : List (V O)) (cs : List UStr) (i : Nat) (s : S),
    xs.map (strCodes M) = cs.map some →
    joinStrs.go M i (xs.flatMap fun l => [.str eight, l]) s = (s, .ok (cs.flatMap fun c => [eight, c]))
  | [], [], i, s, _ => by simp [joinStrs.go]
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | x :: r, c :: cs, i, s, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    have ih := joinStrs_go_eight M r cs (i + 1 + 1) s h.2
    have he : strCodes M (V.str eight) = some eight := rfl
    simp only [joinStrs.go, he, h.1, RE.bind_apply, ih, RE.pure_apply, List.flatMap_cons, List.cons_append,
      List.nil_append]

theorem flatten_eight : ∀ cs : List UStr, (cs.flatMap fun c => [eight, c]).flatten = cs.flatMap (eight ++ ·)
  | [] => rfl
  | c :: cs => by simp [flatten_eight cs]

theorem joinStrs_eight (M : MM S O) (xs : List (V O)) (cs : List UStr) (s : S) (h : xs.map (strCodes M) = cs.map some) :
    joinStrs M [] (xs.flatMap fun l => [.str eight, l]) s = (s, .ok (cs.flatMap (eight ++ ·))) := by
  simp only [joinStrs, RE.bind_apply, joinStrs_go_eight M xs cs 0 s h, RE.pure_apply, intercalate_nil']
  rw [flatten_eight]

/-- `RawPolicy.fold(self, name, value)` (`_adapters.py:10-17`), complete for every value type and
every `linesep` (the raising calls `RawFoldRules` does not already give are 7-15).

`textwrap.indent(value, ' ' * 8, predicate=lambda line: True)` (`twIndentV`): a `str` value is
`twIndentAll` (1); any other value is `''.join` of 8 spaces before each item of
`value.splitlines(True)` drained (`next()` until the end, `NextTrace`), when every item is a `str`
(2). The result, for every value whose indent succeeds with text `ind` and every name: with a
`str` `linesep` `l` it is `name: ` + `l.join(ind.lstrip().splitlines())` + the second read of
`linesep` formatted (3); with any other `linesep` it is `name: ` + `format(linesep.join(lines))` +
the second read formatted, the `join` called on the list of those same lines (4). For a
non-`str` value with a `str` linesep, both combined (5): the `lstrip` applies to the 8-space
prefix built from the value's own lines. Every raising call: a `str` linesep: the indent (6), the
name's `format` (7), the second read (8), its `format` (9); another linesep: the indent (10), the
`join` call (11), the name's `format` (12), the join result's `format` (13), the second read
(14), its `format` (15). A `str` subclass is not an exact `str` (`exactStr` is `none`), so its
own `splitlines(True)` is what runs (`textwrap.py:465` looks the method up on the value): when it
returns lines `cs` the indent is built from `cs`, whatever the subclass's text is (16), and when
it raises the indent raises (17). A fold that skips `.lstrip()` (or the 8-space prefix) only for a
non-`str` value fails 2 and 5; one joining with the second read of `linesep` fails 3; one using
the `join` result unformatted fails 4; one indenting a `str` subclass's text with `str.splitlines`,
ignoring an override, fails 16 (an override returning other lines) and 17 (one raising). -/
def FoldFullRules : Prop :=
  ∀ (d : D S O) (M : MM S O) (fuel : Nat) (self name value : V O),
  (∀ (s : S) v, exactStr value = some v → twIndentV d M fuel value s = (s, .ok (twIndentAll eight v))) ∧
  (∀ (s s1 s2 s3 : S) lsv it (xs : List (V O)) (cs : List UStr), exactStr value = none →
    callm d value "splitlines" [.bool true] [] s = (s1, .ok lsv) → d.iter lsv s1 = (s2, .ok it) →
    NextTrace d it s2 xs s3 → xs.length < fuel → xs.map (strCodes M) = cs.map some →
    twIndentV d M fuel value s = (s3, .ok (cs.flatMap (eight ++ ·)))) ∧
  (∀ (s s1 s2 s3 s4 s5 : S) l ind n ls2 l2, d.getattr self "linesep" s = (s1, .ok (.str l)) →
    twIndentV d M fuel value s1 = (s2, .ok ind) → fmtS d name s2 = (s3, .ok n) →
    d.getattr self "linesep" s3 = (s4, .ok ls2) → fmtS d ls2 s4 = (s5, .ok l2) →
    rawFold d M fuel self name value s =
      (s5, .ok (.str (n ++ u ": " ++ l.intercalate (splitlinesS (ind.dropWhile isSp)) ++ l2)))) ∧
  (∀ (s s1 s2 s3 s4 s5 s6 s7 s8 : S) ls f ind fo n fs ls2 l2, d.getattr self "linesep" s = (s1, .ok ls) →
    (∀ l, ls ≠ .str l) → d.getattr ls "join" s1 = (s2, .ok f) → twIndentV d M fuel value s2 = (s3, .ok ind) →
    d.call f [.tup ((splitlinesS (ind.dropWhile isSp)).map .str)] [] s3 = (s4, .ok fo) →
    fmtS d name s4 = (s5, .ok n) → fmtS d fo s5 = (s6, .ok fs) → d.getattr self "linesep" s6 = (s7, .ok ls2) →
    fmtS d ls2 s7 = (s8, .ok l2) → rawFold d M fuel self name value s = (s8, .ok (.str (n ++ u ": " ++ fs ++ l2)))) ∧
  (∀ (s s1 s2 s3 s4 s5 s6 s7 : S) l lsv it (xs : List (V O)) (cs : List UStr) n ls2 l2, d.getattr self "linesep" s = (s1, .ok (.str l)) →
    exactStr value = none → callm d value "splitlines" [.bool true] [] s1 = (s2, .ok lsv) →
    d.iter lsv s2 = (s3, .ok it) → NextTrace d it s3 xs s4 → xs.length < fuel → xs.map (strCodes M) = cs.map some →
    fmtS d name s4 = (s5, .ok n) → d.getattr self "linesep" s5 = (s6, .ok ls2) → fmtS d ls2 s6 = (s7, .ok l2) →
    rawFold d M fuel self name value s =
      (s7, .ok (.str (n ++ u ": " ++ l.intercalate (splitlinesS ((cs.flatMap (eight ++ ·)).dropWhile isSp)) ++ l2)))) ∧
  (∀ (s s1 s2 : S) l e, d.getattr self "linesep" s = (s1, .ok (.str l)) → twIndentV d M fuel value s1 = (s2, .error e) →
    rawFold d M fuel self name value s = (s2, .error e)) ∧
  (∀ (s s1 s2 s3 : S) l ind e, d.getattr self "linesep" s = (s1, .ok (.str l)) → twIndentV d M fuel value s1 = (s2, .ok ind) →
    fmtS d name s2 = (s3, .error e) → rawFold d M fuel self name value s = (s3, .error e)) ∧
  (∀ (s s1 s2 s3 s4 : S) l ind n e, d.getattr self "linesep" s = (s1, .ok (.str l)) →
    twIndentV d M fuel value s1 = (s2, .ok ind) → fmtS d name s2 = (s3, .ok n) →
    d.getattr self "linesep" s3 = (s4, .error e) → rawFold d M fuel self name value s = (s4, .error e)) ∧
  (∀ (s s1 s2 s3 s4 s5 : S) l ind n ls2 e, d.getattr self "linesep" s = (s1, .ok (.str l)) →
    twIndentV d M fuel value s1 = (s2, .ok ind) → fmtS d name s2 = (s3, .ok n) →
    d.getattr self "linesep" s3 = (s4, .ok ls2) → fmtS d ls2 s4 = (s5, .error e) → rawFold d M fuel self name value s = (s5, .error e)) ∧
  (∀ (s s1 s2 s3 : S) ls f e, d.getattr self "linesep" s = (s1, .ok ls) → (∀ l, ls ≠ .str l) →
    d.getattr ls "join" s1 = (s2, .ok f) → twIndentV d M fuel value s2 = (s3, .error e) →
    rawFold d M fuel self name value s = (s3, .error e)) ∧
  (∀ (s s1 s2 s3 s4 : S) ls f ind e, d.getattr self "linesep" s = (s1, .ok ls) → (∀ l, ls ≠ .str l) →
    d.getattr ls "join" s1 = (s2, .ok f) → twIndentV d M fuel value s2 = (s3, .ok ind) →
    d.call f [.tup ((splitlinesS (ind.dropWhile isSp)).map .str)] [] s3 = (s4, .error e) →
    rawFold d M fuel self name value s = (s4, .error e)) ∧
  (∀ (s s1 s2 s3 s4 s5 : S) ls f ind fo e, d.getattr self "linesep" s = (s1, .ok ls) → (∀ l, ls ≠ .str l) →
    d.getattr ls "join" s1 = (s2, .ok f) → twIndentV d M fuel value s2 = (s3, .ok ind) →
    d.call f [.tup ((splitlinesS (ind.dropWhile isSp)).map .str)] [] s3 = (s4, .ok fo) →
    fmtS d name s4 = (s5, .error e) → rawFold d M fuel self name value s = (s5, .error e)) ∧
  (∀ (s s1 s2 s3 s4 s5 s6 : S) ls f ind fo n e, d.getattr self "linesep" s = (s1, .ok ls) → (∀ l, ls ≠ .str l) →
    d.getattr ls "join" s1 = (s2, .ok f) → twIndentV d M fuel value s2 = (s3, .ok ind) →
    d.call f [.tup ((splitlinesS (ind.dropWhile isSp)).map .str)] [] s3 = (s4, .ok fo) →
    fmtS d name s4 = (s5, .ok n) → fmtS d fo s5 = (s6, .error e) → rawFold d M fuel self name value s = (s6, .error e)) ∧
  (∀ (s s1 s2 s3 s4 s5 s6 s7 : S) ls f ind fo n fs e, d.getattr self "linesep" s = (s1, .ok ls) → (∀ l, ls ≠ .str l) →
    d.getattr ls "join" s1 = (s2, .ok f) → twIndentV d M fuel value s2 = (s3, .ok ind) →
    d.call f [.tup ((splitlinesS (ind.dropWhile isSp)).map .str)] [] s3 = (s4, .ok fo) →
    fmtS d name s4 = (s5, .ok n) → fmtS d fo s5 = (s6, .ok fs) → d.getattr self "linesep" s6 = (s7, .error e) →
    rawFold d M fuel self name value s = (s7, .error e)) ∧
  (∀ (s s1 s2 s3 s4 s5 s6 s7 s8 : S) ls f ind fo n fs ls2 e, d.getattr self "linesep" s = (s1, .ok ls) → (∀ l, ls ≠ .str l) →
    d.getattr ls "join" s1 = (s2, .ok f) → twIndentV d M fuel value s2 = (s3, .ok ind) →
    d.call f [.tup ((splitlinesS (ind.dropWhile isSp)).map .str)] [] s3 = (s4, .ok fo) →
    fmtS d name s4 = (s5, .ok n) → fmtS d fo s5 = (s6, .ok fs) → d.getattr self "linesep" s6 = (s7, .ok ls2) →
    fmtS d ls2 s7 = (s8, .error e) → rawFold d M fuel self name value s = (s8, .error e)) ∧
  (∀ (o : O) (t : UStr) (s s1 s2 s3 : S) lsv it (xs : List (V O)) (cs : List UStr), M.strSub o = some t →
    callm d (.obj o) "splitlines" [.bool true] [] s = (s1, .ok lsv) → d.iter lsv s1 = (s2, .ok it) →
    NextTrace d it s2 xs s3 → xs.length < fuel → xs.map (strCodes M) = cs.map some →
    twIndentV d M fuel (.obj o) s = (s3, .ok (cs.flatMap (eight ++ ·)))) ∧
  (∀ (o : O) (t : UStr) (s s1 : S) e, M.strSub o = some t →
    callm d (.obj o) "splitlines" [.bool true] [] s = (s1, .error e) → twIndentV d M fuel (.obj o) s = (s1, .error e))

theorem twIndentV_obj (d : D S O) (M : MM S O) (fuel : Nat) (value : V O) (s s1 s2 s3 : S) (lsv it : V O)
    (xs : List (V O)) (cs : List UStr) (hv : exactStr value = none)
    (h1 : callm d value "splitlines" [.bool true] [] s = (s1, .ok lsv)) (h2 : d.iter lsv s1 = (s2, .ok it))
    (h3 : NextTrace d it s2 xs s3) (hl : xs.length < fuel) (hc : xs.map (strCodes M) = cs.map some) :
    twIndentV d M fuel value s = (s3, .ok (cs.flatMap (eight ++ ·))) := by
  have hd := drainIt_trace d it xs fuel [] s2 s3 h3 hl
  simp only [List.nil_append] at hd
  simp [twIndentV, hv, h1, h2, hd, joinStrs_eight M xs cs s3 hc]

set_option maxHeartbeats 1000000 in
theorem foldFullRules_proven : FoldFullRules (S := S) (O := O) := by
  intro d M fuel self name value
  have hstr : ∀ (s s1 s2 s3 s4 s5 : S) l ind n ls2 l2, d.getattr self "linesep" s = (s1, .ok (.str l)) →
      twIndentV d M fuel value s1 = (s2, .ok ind) → fmtS d name s2 = (s3, .ok n) →
      d.getattr self "linesep" s3 = (s4, .ok ls2) → fmtS d ls2 s4 = (s5, .ok l2) →
      rawFold d M fuel self name value s =
        (s5, .ok (.str (n ++ u ": " ++ l.intercalate (splitlinesS (ind.dropWhile isSp)) ++ l2))) := by
    intro s s1 s2 s3 s4 s5 l ind n ls2 l2 h h2 h3 h4 h5
    simp [rawFold, h, h2, h3, fmtS_str, h4, h5]
  refine ⟨fun s v hv => by simp [twIndentV, hv],
    fun s s1 s2 s3 lsv it xs cs hv h1 h2 h3 hl hc => twIndentV_obj d M fuel value s s1 s2 s3 lsv it xs cs hv h1 h2 h3 hl hc,
    hstr,
    fun s s1 s2 s3 s4 s5 s6 s7 s8 ls f ind fo n fs ls2 l2 h hl h2 h3 h4 h5 h6 h7 h8 => ?_,
    fun s s1 s2 s3 s4 s5 s6 s7 l lsv it xs cs n ls2 l2 h hv h1 h2 h3 hl hc h5 h6 h7 =>
      hstr s s1 s4 s5 s6 s7 l _ n ls2 l2 h (twIndentV_obj d M fuel value s1 s2 s3 s4 lsv it xs cs hv h1 h2 h3 hl hc) h5 h6 h7,
    fun s s1 s2 l e h h2 => by simp [rawFold, h, h2],
    fun s s1 s2 s3 l ind e h h2 h3 => by simp [rawFold, h, h2, h3],
    fun s s1 s2 s3 s4 l ind n e h h2 h3 h4 => by simp [rawFold, h, h2, h3, fmtS_str, h4],
    fun s s1 s2 s3 s4 s5 l ind n ls2 e h h2 h3 h4 h5 => by simp [rawFold, h, h2, h3, fmtS_str, h4, h5],
    fun s s1 s2 s3 ls f e h hl h2 h3 => ?_,
    fun s s1 s2 s3 s4 ls f ind e h hl h2 h3 h4 => ?_,
    fun s s1 s2 s3 s4 s5 ls f ind fo e h hl h2 h3 h4 h5 => ?_,
    fun s s1 s2 s3 s4 s5 s6 ls f ind fo n e h hl h2 h3 h4 h5 h6 => ?_,
    fun s s1 s2 s3 s4 s5 s6 s7 ls f ind fo n fs e h hl h2 h3 h4 h5 h6 h7 => ?_,
    fun s s1 s2 s3 s4 s5 s6 s7 s8 ls f ind fo n fs ls2 e h hl h2 h3 h4 h5 h6 h7 h8 => ?_,
    fun o t s s1 s2 s3 lsv it xs cs _ h1 h2 h3 hl hc =>
      twIndentV_obj d M fuel (.obj o) s s1 s2 s3 lsv it xs cs rfl h1 h2 h3 hl hc,
    fun o t s s1 e _ h1 => by simp [twIndentV, exactStr, h1]⟩
  · cases ls with
    | str l => exact absurd rfl (hl l)
    | _ => simp [rawFold, h, h2, h3, h4, h5, h6, h7, h8]
  · cases ls with
    | str l => exact absurd rfl (hl l)
    | _ => simp [rawFold, h, h2, h3]
  · cases ls with
    | str l => exact absurd rfl (hl l)
    | _ => simp [rawFold, h, h2, h3, h4]
  · cases ls with
    | str l => exact absurd rfl (hl l)
    | _ => simp [rawFold, h, h2, h3, h4, h5]
  · cases ls with
    | str l => exact absurd rfl (hl l)
    | _ => simp [rawFold, h, h2, h3, h4, h5, h6]
  · cases ls with
    | str l => exact absurd rfl (hl l)
    | _ => simp [rawFold, h, h2, h3, h4, h5, h6, h7]
  · cases ls with
    | str l => exact absurd rfl (hl l)
    | _ => simp [rawFold, h, h2, h3, h4, h5, h6, h7, h8]

theorem joinStrs_go_bad (M : MM S O) (x : V O) (post : List (V O)) (hx : strCodes M x = none) :
    ∀ (pre : List (V O)) (cs : List UStr) (i : Nat) (s : S), pre.map (strCodes M) = cs.map some →
    joinStrs.go M i ((pre ++ x :: post).flatMap fun l => [.str eight, l]) s =
      (s, .error (mkE "TypeError" s!"~sequence item {i + 2 * pre.length + 1}: expected str instance, {match x with | .obj o => M.tpName o | v => v.tname} found"))
  | [], [], i, s, _ => by
    have he : strCodes M (V.str eight) = some eight := rfl
    simp only [List.nil_append, List.flatMap_cons, List.cons_append, joinStrs.go, he, hx, RE.bind_apply, RE.raise_apply]
    rfl
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | y :: r, c :: cs, i, s, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    have ih := joinStrs_go_bad M x post hx r cs (i + 1 + 1) s h.2
    have he : strCodes M (V.str eight) = some eight := rfl
    have e : i + 2 * (y :: r).length + 1 = i + 1 + 1 + 2 * r.length + 1 := by simp; omega
    rw [e]
    simp only [List.cons_append, List.flatMap_cons, List.cons_append, List.nil_append] at ih ⊢
    simp only [joinStrs.go, he, h.1, RE.bind_apply, ih]

/-- `textwrap.indent` on a non-`str` value (`twIndentV`), its failure paths, and the drain it
uses (`drainIt`, `list`'s `for`). `value.splitlines(True)` raising propagates (1), `iter()` of its
result (2), the drain (3); a drained item that is not a `str`, after `str` items `pre`, is
`''.join`'s `TypeError` naming its index `2 * len(pre) + 1` (each line follows its prefix) (4).
The drain: `next()` raising other than `StopIteration` propagates (5), an item is appended and the
drain goes on (6), the end (`None` or `StopIteration`) gives the items so far (7). A drain that
ends on any exception fails 5; an indent that skips a non-`str` line fails 4. -/
def TwIndentRules : Prop :=
  ∀ (d : D S O) (M : MM S O) (fuel : Nat) (value : V O),
  (∀ (s s1 : S) e, exactStr value = none → callm d value "splitlines" [.bool true] [] s = (s1, .error e) →
    twIndentV d M fuel value s = (s1, .error e)) ∧
  (∀ (s s1 s2 : S) lsv e, exactStr value = none → callm d value "splitlines" [.bool true] [] s = (s1, .ok lsv) →
    d.iter lsv s1 = (s2, .error e) → twIndentV d M fuel value s = (s2, .error e)) ∧
  (∀ (s s1 s2 s3 : S) lsv it e, exactStr value = none → callm d value "splitlines" [.bool true] [] s = (s1, .ok lsv) →
    d.iter lsv s1 = (s2, .ok it) → drainIt d fuel it [] s2 = (s3, .error e) → twIndentV d M fuel value s = (s3, .error e)) ∧
  (∀ (s s1 s2 s3 : S) lsv it pre x post (cs : List UStr), exactStr value = none →
    callm d value "splitlines" [.bool true] [] s = (s1, .ok lsv) → d.iter lsv s1 = (s2, .ok it) →
    NextTrace d it s2 (pre ++ x :: post) s3 → (pre ++ x :: post).length < fuel →
    pre.map (strCodes M) = cs.map some → strCodes M x = none →
    twIndentV d M fuel value s = (s3, .error (mkE "TypeError"
      s!"~sequence item {0 + 2 * pre.length + 1}: expected str instance, {match x with | .obj o => M.tpName o | v => v.tname} found"))) ∧
  (∀ (s s1 : S) it n acc e, d.next it s = (s1, .error e) → e.isA "StopIteration" = false →
    drainIt d (n + 1) it acc s = (s1, .error e)) ∧
  (∀ (s s1 : S) it n acc x, d.next it s = (s1, .ok (some x)) → drainIt d (n + 1) it acc s = drainIt d n it (acc ++ [x]) s1) ∧
  (∀ (s s1 : S) it n acc, (d.next it s = (s1, .ok none) ∨ ∃ e : PE O, d.next it s = (s1, .error e) ∧ e.isA "StopIteration" = true) →
    drainIt d (n + 1) it acc s = (s1, .ok acc))

theorem twIndentRules_proven : TwIndentRules (S := S) (O := O) := by
  intro d M fuel value
  refine ⟨fun s s1 e hv h => by simp [twIndentV, hv, h],
    fun s s1 s2 lsv e hv h h2 => by simp [twIndentV, hv, h, h2],
    fun s s1 s2 s3 lsv it e hv h h2 h3 => by simp [twIndentV, hv, h, h2, h3],
    fun s s1 s2 s3 lsv it pre x post cs hv h h2 h3 hl hc hx => ?_,
    fun s s1 it n acc e h he => by simp [drainIt, pyNext, catchC, h, he],
    fun s s1 it n acc x h => by simp [drainIt, pyNext, catchC, h],
    fun s s1 it n acc h => ?_⟩
  · have hd := drainIt_trace d it _ fuel [] s2 s3 h3 hl
    simp only [List.nil_append] at hd
    have hj := joinStrs_go_bad M x post hx pre cs 0 s3 hc
    simp only [twIndentV, hv, RE.bind_apply, h, h2, hd, joinStrs, hj]
  · rcases h with h | ⟨e, h, he⟩
    · simp [drainIt, pyNext, catchC, h]
    · simp [drainIt, pyNext, catchC, h, he]

/-! ### `Message.__iter__` -/

/-- Each item of a list or tuple unpacked in turn (`unpack2`: a 2-tuple, or any other object's own
iteration), giving the names `ks`. -/
def UnpackTrace (X : MX5 S O) : List (V O) → S → List (V O) → S → Prop
  | [], s, ks, s' => ks = [] ∧ s' = s
  | x :: r, s, ks, s' => ∃ k v s1 ks', unpack2 X x s = (s1, .ok (k, v)) ∧ ks = k :: ks' ∧ UnpackTrace X r s1 ks' s'

/-- `next()` of a non-list `_headers` iterator, each item unpacked, giving the names `ks`, then
its end. -/
def ObjIterTrace (d : D S O) (X : MX5 S O) (it : V O) : S → List (V O) → S → Prop
  | s, [], s' => d.next it s = (s', .ok none) ∨ ∃ e : PE O, d.next it s = (s', .error e) ∧ e.isA "StopIteration" = true
  | s, k :: ks, s' => ∃ item v s1 s2, d.next it s = (s1, .ok (some item)) ∧ unpack2 X item s1 = (s2, .ok (k, v)) ∧
      ObjIterTrace d X it s2 ks s'

theorem msgIterLoop_trace (X : MX5 S O) : ∀ (xs ks acc : List (V O)) (s s' : S),
    UnpackTrace X xs s ks s' → msgIterLoop X xs acc s = (s', .ok (acc ++ ks))
  | [], ks, acc, s, s', ⟨hk, hs⟩ => by subst hk hs; simp [msgIterLoop]
  | x :: r, ks, acc, s, s', ⟨k, v, s1, ks', h1, hk, h2⟩ => by
    subst hk
    have ih := msgIterLoop_trace X r ks' (acc ++ [k]) s1 s' h2
    simp [msgIterLoop, genGuard, catchC, h1, ih]

theorem msgIterObj_trace (d : D S O) (X : MX5 S O) (it : V O) : ∀ (ks : List (V O)) (n : Nat) (acc : List (V O)) (s s' : S),
    ObjIterTrace d X it s ks s' → ks.length < n → msgIterObj d X it n acc s = (s', .ok (acc ++ ks))
  | [], 0, _, _, _, _, h => by simp at h
  | [], n + 1, acc, s, s', h, _ => by
    rcases h with h | ⟨e, h, he⟩
    · simp [msgIterObj, pyNext, catchC, h]
    · simp [msgIterObj, pyNext, catchC, h, he]
  | k :: ks, 0, _, _, _, _, h => by simp at h
  | k :: ks, n + 1, acc, s, s', ⟨item, v, s1, s2, h1, h2, h3⟩, hl => by
    have ih := msgIterObj_trace d X it ks n (acc ++ [k]) s2 s' h3 (by simp at hl; omega)
    simp [msgIterObj, pyNext, catchC, genGuard, h1, h2, ih]

/-- `Message.__iter__` (`_adapters.py:87-88`, the generator `email.message.Message.__iter__`,
`Lib/email/message.py:470-472`, drained), complete. The unpacking `k, v = item` (`unpack2`): a
2-tuple built here gives its items (1); a tuple of another length its `ValueError` (2); EVERY other
object is unpacked by its own iteration (`X.unpack2`: a pair stored by `email`'s `__setitem__`, a
list, any iterable), whatever it gives (3). The loop over a list `_headers`: for EVERY item that
unpacks to `(k, v)` the name `k` is yielded and the loop goes on (4); an item whose unpacking
raises stops it with that exception (a `StopIteration` as `RuntimeError`) (5); the list's end ends
it (6). Over a non-list `_headers`, `next()` then the same per item (7, 8). End to end: a list
whose items unpack to names `ks` (`UnpackTrace`, any item shapes) yields exactly `ks` in order
(9); a non-list whose `iter()` succeeds and whose `next()` gives items unpacking to names `ks`,
then its end, yields exactly `ks` (10). With `MessageIterRules` (no `_headers`; `iter()` and
`next()` raising) every case is stated. An `__iter__` yielding the value (the second item) for
an object item fails 3-4 and 9; one stopping early or dropping a name fails 9-10; one skipping an
item whose unpacking raises fails 5 and 8. -/
def MsgIterFullRules : Prop :=
  ∀ (d : D S O) (X : MX5 S O) (MD : V O → Lens S (List (String × V O))) (fuel : Nat),
  (∀ (s : S) k v, unpack2 X (.tup [k, v]) s = (s, .ok (k, v))) ∧
  (∀ (s : S) ys, ys.length ≠ 2 → unpack2 X (.tup ys) s = (s, .error (if ys.length < 2
      then mkE "ValueError" s!"not enough values to unpack (expected 2, got {ys.length})"
      else mkE "ValueError" s!"too many values to unpack (expected 2, got {ys.length})"))) ∧
  (∀ (s : S) item, (∀ ys, item ≠ .tup ys) → unpack2 X item s = X.unpack2 item s) ∧
  (∀ (s s1 : S) item r acc k v, unpack2 X item s = (s1, .ok (k, v)) →
    msgIterLoop X (item :: r) acc s = msgIterLoop X r (acc ++ [k]) s1) ∧
  (∀ (s s1 : S) item r acc e, unpack2 X item s = (s1, .error e) →
    msgIterLoop X (item :: r) acc s = (s1, .error (ggE e))) ∧
  (∀ (s : S) acc, msgIterLoop X [] acc s = (s, .ok acc)) ∧
  (∀ (s s1 s2 : S) it n acc item k v, d.next it s = (s1, .ok (some item)) → unpack2 X item s1 = (s2, .ok (k, v)) →
    msgIterObj d X it (n + 1) acc s = msgIterObj d X it n (acc ++ [k]) s2) ∧
  (∀ (s s1 s2 : S) it n acc item e, d.next it s = (s1, .ok (some item)) → unpack2 X item s1 = (s2, .error e) →
    msgIterObj d X it (n + 1) acc s = (s2, .error (ggE e))) ∧
  (∀ (s s' : S) self xs ks, ((MD self).get s).lookup "_headers" = some (.tup xs) → UnpackTrace X xs s ks s' →
    msgIterDrain d X MD self fuel s = (s', .ok ks)) ∧
  (∀ (s s1 s' : S) self h it ks, ((MD self).get s).lookup "_headers" = some h → (∀ xs, h ≠ .tup xs) →
    d.iter h s = (s1, .ok it) → ObjIterTrace d X it s1 ks s' → ks.length < fuel →
    msgIterDrain d X MD self fuel s = (s', .ok ks))

theorem msgIterFullRules_proven : MsgIterFullRules (S := S) (O := O) := by
  intro d X MD fuel
  refine ⟨fun s k v => rfl, fun s ys hy => ?_, fun s item hi => ?_,
    fun s s1 item r acc k v h => by simp [msgIterLoop, genGuard, catchC, h],
    fun s s1 item r acc e h => ?_,
    fun s acc => rfl,
    fun s s1 s2 it n acc item k v h h2 => by simp [msgIterObj, pyNext, catchC, genGuard, h, h2],
    fun s s1 s2 it n acc item e h h2 => ?_,
    fun s s' self xs ks h ht => ?_,
    fun s s1 s' self hv it ks h hn h2 ht hl => ?_⟩
  · rcases ys with _ | ⟨a, _ | ⟨b, _ | ⟨c, r⟩⟩⟩
    · rfl
    · rfl
    · simp at hy
    · have h3 : ¬ (r.length + 1 + 1 + 1 < 2) := by omega
      simp [unpack2, h3]
  · cases item with
    | tup ys => exact absurd rfl (hi ys)
    | _ => rfl
  · by_cases he : e.isA "StopIteration" = true
    · simp [msgIterLoop, genGuard, catchC, h, he, ggE]
    · simp [msgIterLoop, genGuard, catchC, h, he, ggE]
  · by_cases he : e.isA "StopIteration" = true
    · simp [msgIterObj, pyNext, catchC, genGuard, h, h2, he, ggE]
    · simp [msgIterObj, pyNext, catchC, genGuard, h, h2, he, ggE]
  · have := msgIterLoop_trace X xs ks [] s s' ht
    simp only [List.nil_append] at this
    simp [msgIterDrain, rdL, h, this]
  · have := msgIterObj_trace d X it ks fuel [] s1 s' ht hl
    simp only [List.nil_append] at this
    cases hv with
    | tup xs => exact absurd rfl (hn xs)
    | _ => simp [msgIterDrain, rdL, h, genGuard, catchC, h2, this]

/-! ### `Distribution.files` -/

/-- `make_file(*row)` for a `csv` record (`starmap`'s call, bound to `make_file`'s signature). -/
def mkRow (d : D S O) (X : MX6 S O) (self : V O) (row : List UStr) : R S O (V O) :=
  callBound sigMakeFile (row.map V.str) [] (fun b =>
    makeFile d X self (b.pos.getD 0 .none) (b.pos.getD 1 .none) (b.pos.getD 2 .none))

/-- The reading of `files`'s pipeline: per `csv` record `row`, `make_file(*row)` gives `r`, and
`r.locate().exists()`'s truth is `b`; after the last record `csv.reader`'s end. -/
def FilesTrace {σ : Type} (d : D S O) (M : MM S O) (T : Ext S O) (X : MX6 S O) (C : CsvM σ O) (self : V O)
    (fuel : Nat) : S → LSrc O → σ → List (List UStr × V O × Bool) → S → Prop
  | s, src, cs, [], s' => ∃ src' cs', csvRow d M T C fuel src cs s = (s', .ok (none, src', cs'))
  | s, src, cs, (row, r, b) :: tr, s' => ∃ s1 s2 s3 s4 s5 src1 cs1 loc ex,
      csvRow d M T C fuel src cs s = (s1, .ok (some row, src1, cs1)) ∧ mkRow d X self row s1 = (s2, .ok r) ∧
      ppLocate d r s2 = (s3, .ok loc) ∧ callm d loc "exists" [] [] s3 = (s4, .ok ex) ∧ d.truth ex s4 = (s5, .ok b) ∧
      FilesTrace d M T X C self fuel s5 src1 cs1 tr s'

/-- The files kept: every record's file whose `exists()` was true, in order. -/
def keptFiles (tr : List (List UStr × V O × Bool)) : List (V O) := (tr.filter (·.2.2)).map (·.2.1)

theorem filesStep_trace {σ : Type} (d : D S O) (M : MM S O) (T : Ext S O) (X : MX6 S O) (C : CsvM σ O) (self : V O)
    (fuel : Nat) : ∀ (tr : List (List UStr × V O × Bool)) (k : Nat) (s s' : S) src (cs : σ),
    FilesTrace d M T X C self fuel s src cs tr s' → tr.length < k →
    (keptFiles tr = [] ∧ ∃ src' cs', filesStep d M T X C self fuel k src cs s = (s', .ok (none, src', cs'))) ∨
    (∃ r rest s1 src1 cs1, keptFiles tr = r :: keptFiles rest ∧ rest.length < tr.length ∧
      filesStep d M T X C self fuel k src cs s = (s1, .ok (some r, src1, cs1)) ∧
      FilesTrace d M T X C self fuel s1 src1 cs1 rest s')
  | [], 0, _, _, _, _, _, h => by simp at h
  | [], k + 1, s, s', src, cs, ⟨src', cs', h⟩, _ => by
    left; exact ⟨rfl, src', cs', by simp [filesStep, h]⟩
  | _ :: _, 0, _, _, _, _, _, h => by simp at h
  | (row, r, b) :: tr, k + 1, s, s', src, cs, ⟨s1, s2, s3, s4, s5, src1, cs1, loc, ex, h1, h2, h3, h4, h5, h6⟩, hl => by
    simp only [mkRow] at h2
    simp at h2
    cases b with
    | true =>
      right
      exact ⟨r, tr, s5, src1, cs1, by simp [keptFiles], by simp, by simp [filesStep, h1, h2, h3, h4, h5], h6⟩
    | false =>
      have hstep : filesStep d M T X C self fuel (k + 1) src cs s = filesStep d M T X C self fuel k src1 cs1 s5 := by
        simp [filesStep, h1, h2, h3, h4, h5]
      have hk : keptFiles ((row, r, false) :: tr) = keptFiles tr := by simp [keptFiles]
      rcases filesStep_trace d M T X C self fuel tr k s5 s' src1 cs1 h6 (by simp at hl; omega) with
        ⟨hkept, src', cs', hs⟩ | ⟨r', rest, s6, src2, cs2, hkept, hlen, hs, ht⟩
      · left; exact ⟨by rw [hk, hkept], src', cs', by rw [hstep, hs]⟩
      · right
        exact ⟨r', rest, s6, src2, cs2, by rw [hk, hkept], by simp; omega, by rw [hstep, hs], ht⟩

theorem filesDrain_trace {σ : Type} (d : D S O) (M : MM S O) (T : Ext S O) (X : MX6 S O) (C : CsvM σ O) (self : V O)
    (fuel : Nat) : ∀ (n : Nat) (tr : List (List UStr × V O × Bool)) (s s' : S) src (cs : σ) acc,
    FilesTrace d M T X C self fuel s src cs tr s' → tr.length < fuel → tr.length < n →
    filesDrain d M T X C self fuel n src cs acc s = (s', .ok (acc ++ keptFiles tr))
  | 0, _, _, _, _, _, _, _, _, h => by simp at h
  | n + 1, tr, s, s', src, cs, acc, ht, hf, hn => by
    rcases filesStep_trace d M T X C self fuel tr fuel s s' src cs ht hf with
      ⟨hkept, src', cs', hs⟩ | ⟨r, rest, s1, src1, cs1, hkept, hlen, hs, ht'⟩
    · simp [filesDrain, catchC, hs, hkept]
    · have ih := filesDrain_trace d M T X C self fuel n rest s1 s' src1 cs1 (acc ++ [r]) ht' (by omega) (by omega)
      simp [filesDrain, catchC, hs, ih, hkept]

/-- `PyIter_Next` on `csv.reader`'s line source (`srcPull`): a list of lines gives its next line
and then the end, with no call (1, 2); another iterable's `next()`: its end or `StopIteration` is
the end (3), an item is the next line (4), another exception propagates (5). The `.egg` source is
`EggGenRules` 3-4 and `FilesRules` 6-7. -/
def SrcPullRules : Prop :=
  ∀ (d : D S O) (T : Ext S O),
  (∀ (s : S), srcPull d T (.lines []) s = (s, .ok none)) ∧
  (∀ (s : S) l r, srcPull d T (.lines (l :: r)) s = (s, .ok (some (.str l, .lines r)))) ∧
  (∀ (s s1 : S) it, (d.next it s = (s1, .ok none) ∨ ∃ e : PE O, d.next it s = (s1, .error e) ∧ e.isA "StopIteration" = true) →
    srcPull d T (.obj it) s = (s1, .ok none)) ∧
  (∀ (s s1 : S) it x, d.next it s = (s1, .ok (some x)) → srcPull d T (.obj it) s = (s1, .ok (some (x, .obj it)))) ∧
  (∀ (s s1 : S) it e, d.next it s = (s1, .error e) → e.isA "StopIteration" = false → srcPull d T (.obj it) s = (s1, .error e))

theorem srcPullRules_proven : SrcPullRules (S := S) (O := O) := by
  intro d T
  refine ⟨fun s => rfl, fun s l r => rfl, fun s s1 it h => ?_,
    fun s s1 it x h => by simp [srcPull, pyNext, catchC, h],
    fun s s1 it e h he => by simp [srcPull, pyNext, catchC, h, he]⟩
  rcases h with h | ⟨e, h, he⟩
  · simp [srcPull, pyNext, catchC, h]
  · simp [srcPull, pyNext, catchC, h, he]

/-- `Distribution.files` (`__init__.py:583-624`), complete. Its result for every source, as an
explicit list: `FilesTrace` lists, for each `csv` record in order, the file `make_file(*row)` made
and the truth of its `locate().exists()`; `files` is then the list of EVERY made file whose truth
was true, in record order (`keptFiles`), after `csv.reader`'s end (1-7): from RECORD's lines
(1), installed-files.txt's lazy map (2), SOURCES.txt's lines (3), a `str` result read character
by character (4: `csv.reader` iterates the string) or another object's `iter()` (5), and a true
non-list result of `_read_files_distinfo` read the same way (6, 7). A `None` result of the chain
is `None` without `import csv` (8, and `FilesRules` 11). `make_file(name, hash=None,
size_str=None)` bound: a 1-, 2- or 3-field record passes its fields positionally, the rest `None`
(9-11); `make_file` itself (12): `PackagePath(name)`, then `hash` `None` for `None`/`''` (no
call) and `FileHash(hash)` otherwise, stored; `size` `None` for `None`/`''` and `int(size_str)`
otherwise, stored; then `dist`; the result is the `PackagePath`. The per-record steps,
`csv.reader`'s, the drain's `StopIteration` and every raising call are `FilesRules` 13-21 and
`FilesErrRules` 1-22. A `files` returning only the first kept file, `[]` when the drain succeeds,
the files in another order, or the dropped ones fails 1; one reading the sources in another
order fails 2-3; a `make_file` padding with `''` fails 9-10. -/
def FilesFullRules : Prop :=
  ∀ {σ : Type} (d : D S O) (M : MM S O) (T : Ext S O) (X : MX6 S O) (C : CsvM σ O) (self : V O) (fuel : Nat),
  (∀ (s s1 s2 s3 : S) ls tr, readFilesDistinfo d M self s = (s1, .ok (.inr ls)) → ls ≠ [] → X.impCsv s1 = (s2, .ok ()) →
    FilesTrace d M T X C self fuel s2 (.lines ls) C.start tr s3 → tr.length < fuel →
    distFiles d M T X C self fuel s = (s3, .ok (.tup (keptFiles tr)))) ∧
  (∀ (s s1 s2 s3 s4 s5 : S) a sub ls tr, readFilesDistinfo d M self s = (s1, .ok a) → srcTruth d a s1 = (s2, .ok false) →
    egginfoInstalled d M self s2 = (s3, .ok (some (sub, ls))) → X.impCsv s3 = (s4, .ok ()) →
    FilesTrace d M T X C self fuel s4 (.egg self sub ls) C.start tr s5 → tr.length < fuel →
    distFiles d M T X C self fuel s = (s5, .ok (.tup (keptFiles tr)))) ∧
  (∀ (s s1 s2 s3 s4 s5 s6 : S) a ls tr, readFilesDistinfo d M self s = (s1, .ok a) → srcTruth d a s1 = (s2, .ok false) →
    egginfoInstalled d M self s2 = (s3, .ok none) → readFilesSources d M self s3 = (s4, .ok (.inr ls)) →
    X.impCsv s4 = (s5, .ok ()) → FilesTrace d M T X C self fuel s5 (.lines ls) C.start tr s6 → tr.length < fuel →
    distFiles d M T X C self fuel s = (s6, .ok (.tup (keptFiles tr)))) ∧
  (∀ (s s1 s2 s3 s4 s5 s6 : S) a t tr, readFilesDistinfo d M self s = (s1, .ok a) → srcTruth d a s1 = (s2, .ok false) →
    egginfoInstalled d M self s2 = (s3, .ok none) → readFilesSources d M self s3 = (s4, .ok (.inl (.str t))) →
    X.impCsv s4 = (s5, .ok ()) → FilesTrace d M T X C self fuel s5 (.lines (t.map fun c => [c])) C.start tr s6 →
    tr.length < fuel → distFiles d M T X C self fuel s = (s6, .ok (.tup (keptFiles tr)))) ∧
  (∀ (s s1 s2 s3 s4 s5 s6 s7 : S) a v it tr, readFilesDistinfo d M self s = (s1, .ok a) → srcTruth d a s1 = (s2, .ok false) →
    egginfoInstalled d M self s2 = (s3, .ok none) → readFilesSources d M self s3 = (s4, .ok (.inl v)) →
    v ≠ .none → (∀ t, v ≠ .str t) → X.impCsv s4 = (s5, .ok ()) → d.iter v s5 = (s6, .ok it) →
    FilesTrace d M T X C self fuel s6 (.obj it) C.start tr s7 → tr.length < fuel →
    distFiles d M T X C self fuel s = (s7, .ok (.tup (keptFiles tr)))) ∧
  (∀ (s s1 s2 s3 s4 : S) t tr, readFilesDistinfo d M self s = (s1, .ok (.inl (.str t))) → d.truth (.str t) s1 = (s2, .ok true) →
    X.impCsv s2 = (s3, .ok ()) → FilesTrace d M T X C self fuel s3 (.lines (t.map fun c => [c])) C.start tr s4 →
    tr.length < fuel → distFiles d M T X C self fuel s = (s4, .ok (.tup (keptFiles tr)))) ∧
  (∀ (s s1 s2 s3 s4 s5 : S) v it tr, readFilesDistinfo d M self s = (s1, .ok (.inl v)) → d.truth v s1 = (s2, .ok true) →
    v ≠ .none → (∀ t, v ≠ .str t) → X.impCsv s2 = (s3, .ok ()) → d.iter v s3 = (s4, .ok it) →
    FilesTrace d M T X C self fuel s4 (.obj it) C.start tr s5 → tr.length < fuel →
    distFiles d M T X C self fuel s = (s5, .ok (.tup (keptFiles tr)))) ∧
  (∀ (s s1 s2 : S), readFilesDistinfo d M self s = (s1, .ok (.inl .none)) → d.truth .none s1 = (s2, .ok true) →
    distFiles d M T X C self fuel s = (s2, .ok .none)) ∧
  (∀ (s : S) a, mkRow d X self [a] s = makeFile d X self (.str a) .none .none s) ∧
  (∀ (s : S) a b, mkRow d X self [a, b] s = makeFile d X self (.str a) (.str b) .none s) ∧
  (∀ (s : S) a b c, mkRow d X self [a, b, c] s = makeFile d X self (.str a) (.str b) (.str c) s) ∧
  (∀ (s s1 s2 s3 s4 s5 s6 : S) name hash size r hv sz, X.mkPP (.str name) s = (s1, .ok r) →
    (((hash = .none ∨ hash = .str []) ∧ hv = .none ∧ s2 = s1) ∨
      ∃ h, hash = .str h ∧ h ≠ [] ∧ X.mkFH (fileHash h).1 (fileHash h).2 s1 = (s2, .ok hv)) →
    X.setattr r "hash" hv s2 = (s3, .ok ()) →
    (((size = .none ∨ size = .str []) ∧ sz = .none ∧ s4 = s3) ∨
      ∃ t, size = .str t ∧ t ≠ [] ∧ X.intOf (.str t) s3 = (s4, .ok sz)) →
    X.setattr r "size" sz s4 = (s5, .ok ()) → X.setattr r "dist" self s5 = (s6, .ok ()) →
    makeFile d X self (.str name) hash size s = (s6, .ok r))

theorem filesFullRules_proven : FilesFullRules (S := S) (O := O) := by
  intro σ d M T X C self fuel
  have hD : ∀ (s s' : S) src tr, FilesTrace d M T X C self fuel s src C.start tr s' → tr.length < fuel →
      filesDrain d M T X C self fuel fuel src C.start [] s = (s', .ok (keptFiles tr)) := by
    intro s s' src tr ht hl
    have := filesDrain_trace d M T X C self fuel fuel tr s s' src C.start [] ht hl hl
    simpa using this
  refine ⟨fun s s1 s2 s3 ls tr h hl h2 ht hf => ?_,
    fun s s1 s2 s3 s4 s5 a sub ls tr h h2 h3 h4 ht hf => ?_,
    fun s s1 s2 s3 s4 s5 s6 a ls tr h h2 h3 h4 h5 ht hf => ?_,
    fun s s1 s2 s3 s4 s5 s6 a t tr h h2 h3 h4 h5 ht hf => ?_,
    fun s s1 s2 s3 s4 s5 s6 s7 a v it tr h h2 h3 h4 hn hs h5 h6 ht hf => ?_,
    fun s s1 s2 s3 s4 t tr h h2 h3 ht hf => ?_,
    fun s s1 s2 s3 s4 s5 v it tr h h2 hn hs h3 h4 ht hf => ?_,
    fun s s1 s2 h h2 => by simp [distFiles, srcTruth, h, h2, ofSum],
    fun s a => by simp [mkRow, callBound, bindArgs, sigMakeFile, kwLoop],
    fun s a b => by simp [mkRow, callBound, bindArgs, sigMakeFile, kwLoop],
    fun s a b c => by simp [mkRow, callBound, bindArgs, sigMakeFile, kwLoop],
    fun s s1 s2 s3 s4 s5 s6 name hash size r hv sz h1 hh h2 hz h3 h4 => ?_⟩
  · simp [distFiles, srcTruth, h, hl, ofSum, h2, hD _ _ _ _ ht hf]
  · simp [distFiles, h, h2, h3, h4, hD _ _ _ _ ht hf]
  · simp [distFiles, h, h2, h3, h4, ofSum, h5, hD _ _ _ _ ht hf]
  · simp [distFiles, h, h2, h3, h4, ofSum, h5, hD _ _ _ _ ht hf]
  · cases v with
    | none => exact absurd rfl hn
    | str t => exact absurd rfl (hs t)
    | _ => simp [distFiles, h, h2, h3, h4, ofSum, h5, h6, hD _ _ _ _ ht hf]
  · simp [distFiles, srcTruth, h, h2, ofSum, h3, hD _ _ _ _ ht hf]
  · cases v with
    | none => exact absurd rfl hn
    | str t => exact absurd rfl (hs t)
    | _ => simp [distFiles, srcTruth, h, h2, ofSum, h3, h4, hD _ _ _ _ ht hf]
  · rcases hh with ⟨hh, rfl, rfl⟩ | ⟨h, rfl, hh, hfh⟩ <;> rcases hz with ⟨hz, rfl, rfl⟩ | ⟨t, rfl, hz, hiv⟩
    · rcases hh with rfl | rfl <;> rcases hz with rfl | rfl <;> simp [makeFile, truthV, h1, h2, h3, h4]
    · rcases hh with rfl | rfl <;> simp [makeFile, truthV, h1, h2, hz, hiv, h3, h4]
    · rcases hz with rfl | rfl <;> simp [makeFile, truthV, h1, hh, hfh, h2, h3, h4]
    · simp [makeFile, truthV, h1, hh, hfh, h2, hz, hiv, h3, h4]

/-! ### `_read_files_egginfo_installed` -/

/-- `list()` of a line source (`PyIter_Next` until the end). -/
def pullAll (d : D S O) (T : Ext S O) : Nat → LSrc O → List (V O) → R S O (List (V O))
  | 0, _, _ => RE.raise fuelE
  | n + 1, src, acc => do
    match ← srcPull d T src with
    | none => pure acc
    | some (x, src') => pullAll d T n src' (acc ++ [x])

/-- The generator over `text.splitlines()`: per name, the path (`eggPath`) and its `format()`
`q`, in order. -/
def EggTrace (d : D S O) (T : Ext S O) (self sub : V O) : List UStr → S → List UStr → S → Prop
  | [], s, qs, s' => qs = [] ∧ s' = s
  | n :: r, s, qs, s' => ∃ p q s1 s2 qs', eggPath d T self sub n s = (s1, .ok p) ∧ fmtS d p s1 = (s2, .ok q) ∧
      qs = q :: qs' ∧ EggTrace d T self sub r s2 qs' s'

theorem pullAll_egg (d : D S O) (T : Ext S O) (self sub : V O) : ∀ (names qs : List UStr) (n : Nat) (acc : List (V O)) (s s' : S),
    EggTrace d T self sub names s qs s' → names.length < n →
    pullAll d T n (.egg self sub names) acc s = (s', .ok (acc ++ qs.map fun q => .str ([34] ++ q ++ [34])))
  | _, _, 0, _, _, _, _, h => by simp at h
  | [], qs, n + 1, acc, s, s', ⟨hq, hs⟩, _ => by subst hq hs; simp [pullAll, srcPull]
  | nm :: r, qs, n + 1, acc, s, s', ⟨p, q, s1, s2, qs', h1, h2, hq, h3⟩, hl => by
    subst hq
    have ih := pullAll_egg d T self sub r qs' n (acc ++ [.str ([34] ++ q ++ [34])]) s2 s' h3 (by simp at hl; omega)
    simp [pullAll, srcPull, h1, h2]
    simpa using ih

/-- `_read_files_egginfo_installed()` (`__init__.py:633-659`), complete. When `read_text` gives a
non-`str` true text its lines are `MM.linesOther` (1), raising propagating (2), with the `str`
case in `FilesRules` 5. The map over the generator: after the last name the generator ENDS:
`next()` gives the end, with no item, no exception (no `RuntimeError`) and no call (3); the
item's `format()` raising propagates as it is, outside the generator (4); `FilesRules` 6-7 and
`EggPathErrRules` 1-7 give each item and every raising call of the generator body. End to end
(5): `list()` of the map over names `names` whose paths format to `qs` (`EggTrace`) is exactly
`['"q"' for q in qs]` in order, nothing more. A generator that ends with `RuntimeError`, or
yields an extra item, fails 3 and 5; one dropping or reordering names fails 5. -/
def EggGenRules : Prop :=
  ∀ (d : D S O) (M : MM S O) (T : Ext S O) (self : V O),
  (∀ (s s1 s2 s3 s4 s5 : S) t sub ls, readText d self "installed-files.txt" s = (s1, .ok t) → (∀ x, t ≠ .str x) →
    getattrDflt d self "_path" s1 = (s2, .ok sub) → d.truth t s2 = (s3, .ok true) → d.truth sub s3 = (s4, .ok true) →
    M.linesOther t s4 = (s5, .ok ls) → egginfoInstalled d M self s = (s5, .ok (some (sub, ls)))) ∧
  (∀ (s s1 s2 s3 s4 s5 : S) t sub e, readText d self "installed-files.txt" s = (s1, .ok t) → (∀ x, t ≠ .str x) →
    getattrDflt d self "_path" s1 = (s2, .ok sub) → d.truth t s2 = (s3, .ok true) → d.truth sub s3 = (s4, .ok true) →
    M.linesOther t s4 = (s5, .error e) → egginfoInstalled d M self s = (s5, .error e)) ∧
  (∀ (s : S) sub, srcPull d T (.egg self sub []) s = (s, .ok none)) ∧
  (∀ (s s1 s2 : S) sub n r p e, eggPath d T self sub n s = (s1, .ok p) → fmtS d p s1 = (s2, .error e) →
    srcPull d T (.egg self sub (n :: r)) s = (s2, .error e)) ∧
  (∀ (s s' : S) sub names qs k, EggTrace d T self sub names s qs s' → names.length < k →
    pullAll d T k (.egg self sub names) [] s = (s', .ok (qs.map fun q => .str ([34] ++ q ++ [34]))))

theorem eggGenRules_proven : EggGenRules (S := S) (O := O) := by
  intro d M T self
  refine ⟨fun s s1 s2 s3 s4 s5 t sub ls h ht h2 h3 h4 h5 => ?_,
    fun s s1 s2 s3 s4 s5 t sub e h ht h2 h3 h4 h5 => ?_,
    fun s sub => rfl,
    fun s s1 s2 sub n r p e h h2 => by simp [srcPull, h, h2],
    fun s s' sub names qs k ht hl => by simpa using pullAll_egg d T self sub names qs k [] s s' ht hl⟩
  · cases t with
    | str x => exact absurd rfl (ht x)
    | _ => simp [egginfoInstalled, h, h2, h3, h4, h5]
  · cases t with
    | str x => exact absurd rfl (ht x)
    | _ => simp [egginfoInstalled, h, h2, h3, h4, h5]

/-! ### `packages_distributions` -/

/-- `dd[k].append(v)` on a `defaultdict(list)` (its items in insertion order): an existing key's
list extended in place, a new key inserted at the end with `[v]`. -/
def ddAdd (dd : List (UStr × List (V O))) (p : UStr × V O) : List (UStr × List (V O)) :=
  if dd.any (·.1 == p.1) then dd.map (fun q => if q.1 == p.1 then (q.1, q.2 ++ [p.2]) else q)
  else dd ++ [(p.1, [p.2])]

def ddAddAll (dd : List (UStr × List (V O))) (ps : List (UStr × V O)) : List (UStr × List (V O)) :=
  ps.foldl ddAdd dd

theorem beq_false_of_ne' {a b : UStr} (h : ¬ a = b) : (a == b) = false := by simp [h]

theorem lookup_map_app (k k' : UStr) (v : V O) : ∀ dd : List (UStr × List (V O)),
    (dd.map (fun q => if q.1 == k' then (q.1, q.2 ++ [v]) else q)).lookup k =
      (dd.lookup k).map (fun l => if k = k' then l ++ [v] else l)
  | [] => rfl
  | (a, b) :: r => by
    have ih := lookup_map_app k k' v r
    simp only [beq_iff_eq] at ih
    by_cases ha : a = k'
    · subst ha
      by_cases hk : k = a
      · subst hk; simp [List.lookup]
      · simp [List.lookup, beq_false_of_ne' hk, hk, ih]
    · by_cases hk : k = a
      · subst hk; simp [List.lookup, ha]
      · simp [List.lookup, beq_false_of_ne' hk, ha, ih]

theorem lookup_isSome_any (k : UStr) : ∀ dd : List (UStr × List (V O)), (dd.lookup k).isSome = dd.any (·.1 == k)
  | [] => rfl
  | (a, b) :: r => by
    have ih := lookup_isSome_any k r
    by_cases hk : k = a
    · subst hk; simp [List.lookup]
    · simp [List.lookup, beq_false_of_ne' hk, beq_false_of_ne' (Ne.symm hk), ih]

theorem lookup_append_one (k k' : UStr) (w : List (V O)) : ∀ dd : List (UStr × List (V O)),
    (dd ++ [(k', w)]).lookup k = match dd.lookup k with | some l => some l | none => if k = k' then some w else none
  | [] => by
    by_cases hk : k = k'
    · subst hk; simp [List.lookup]
    · simp [List.lookup, beq_false_of_ne' hk, hk]
  | (a, b) :: r => by
    have ih := lookup_append_one k k' w r
    by_cases hk : k = a
    · subst hk; simp [List.lookup]
    · simp [List.lookup, beq_false_of_ne' hk, ih]

/-- One `append`: the key `k'`'s list gains `v` at its end; every other key unchanged. -/
theorem lookup_ddAdd (dd : List (UStr × List (V O))) (k k' : UStr) (v : V O) :
    (ddAdd dd (k', v)).lookup k = if k = k' then some ((dd.lookup k).getD [] ++ [v]) else dd.lookup k := by
  unfold ddAdd
  by_cases ha : dd.any (·.1 == k') = true
  · simp only [ha, ite_true]
    rw [lookup_map_app]
    by_cases hk : k = k'
    · subst hk
      have hs := lookup_isSome_any k dd
      rw [ha] at hs
      cases hl : dd.lookup k with
      | none => rw [hl] at hs; simp at hs
      | some l => simp
    · simp [hk]
  · simp only [ha, Bool.false_eq_true, ite_false]
    rw [lookup_append_one]
    by_cases hk : k = k'
    · subst hk
      have hs := lookup_isSome_any k dd
      have hn : dd.lookup k = none := by
        cases hl : dd.lookup k with
        | none => rfl
        | some l => exfalso; apply ha; rw [← hs, hl]; rfl
      simp [hn]
    · cases hl : dd.lookup k <;> simp [hk]

/-- The dictionary `packages_distributions` builds, read key by key: a key's list is its
earlier list (if any) followed by every name paired with it, in order; a key paired with nothing
keeps its earlier value. -/
theorem lookup_ddAddAll (k : UStr) : ∀ (ps : List (UStr × V O)) (dd : List (UStr × List (V O))),
    (ddAddAll dd ps).lookup k =
      if ps.any (·.1 == k) then some ((dd.lookup k).getD [] ++ (ps.filter (·.1 == k)).map (·.2)) else dd.lookup k
  | [], dd => by simp [ddAddAll]
  | (k', v) :: ps, dd => by
    have ih := lookup_ddAddAll k ps (ddAdd dd (k', v))
    simp only [ddAddAll, List.foldl_cons] at ih ⊢
    rw [ih, lookup_ddAdd]
    by_cases hk : k = k'
    · subst hk
      by_cases hp : ps.any (·.1 == k) = true
      · simp [hp]
      · have hf : ps.filter (fun x => x.1 == k) = [] := by
          rw [List.filter_eq_nil_iff]; intro a ha he; exact hp (List.any_eq_true.mpr ⟨a, ha, he⟩)
        simp [hp, hf]
    · have hk' : (k' == k) = false := beq_false_of_ne' (Ne.symm hk)
      simp only [List.any_cons, List.filter_cons, hk', Bool.false_or, Bool.false_eq_true, ite_false, if_neg hk]

/-- The metadata name read per package (`dist.metadata['Name']`), in order. -/
def NameTrace (d : D S O) (T : Ext S O) (dist : V O) : List UStr → S → List (V O) → S → Prop
  | [], s, nms, s' => nms = [] ∧ s' = s
  | _ :: r, s, nms, s' => ∃ md nm s1 s2 nms', d.getattr dist "metadata" s = (s1, .ok md) ∧
      T.getitem md (.str (u "Name")) s1 = (s2, .ok nm) ∧ nms = nm :: nms' ∧ NameTrace d T dist r s2 nms' s'

/-- The `for dist in distributions()` loop: per distribution, its packages (declared if
non-empty, else inferred) paired with the names read, then the iterator's end. -/
def PkgTrace (d : D S O) (M : MM S O) (T : Ext S O) (X : MX6 S O) (imp : R S O Unit) (sfx : List UStr) (it : V O)
    (fuel : Nat) : S → List (List (UStr × V O)) → S → Prop
  | s, [], s' => d.next it s = (s', .ok none) ∨ ∃ e : PE O, d.next it s = (s', .error e) ∧ e.isA "StopIteration" = true
  | s, ps :: rest, s' => ∃ dist decl pkgs nms s1 s2 s3 s4, d.next it s = (s1, .ok (some dist)) ∧
      topLevelDeclared d M dist s1 = (s2, .ok decl) ∧
      ((decl ≠ [] ∧ pkgs = decl ∧ s3 = s2) ∨ (decl = [] ∧ topLevelInferred d X imp sfx dist fuel s2 = (s3, .ok pkgs))) ∧
      NameTrace d T dist pkgs s3 nms s4 ∧ ps = pkgs.zip nms ∧ PkgTrace d M T X imp sfx it fuel s4 rest s'

theorem pdAppend_step (dist : V O) (pkg : UStr) (acc : List (UStr × List (V O))) (nm : V O) :
    pdAppend.ddAppend' (if acc.any (·.1 == pkg) then acc else acc ++ [(pkg, [])]) pkg nm = ddAdd acc (pkg, nm) := by
  let _ := dist
  by_cases h : acc.any (·.1 == pkg) = true
  · simp [ddAdd, h, pdAppend.ddAppend']
  · have h' : acc.any (·.1 == pkg) = false := Bool.eq_false_iff.mpr h
    simp only [h', Bool.false_eq_true, ite_false, ddAdd]
    exact ddAppend'_fresh nm pkg acc h'

theorem pdAppend_trace (d : D S O) (T : Ext S O) (dist : V O) : ∀ (pkgs : List UStr) (nms : List (V O)) acc (s s' : S),
    NameTrace d T dist pkgs s nms s' → pdAppend d T dist pkgs acc s = (s', .ok (ddAddAll acc (pkgs.zip nms)))
  | [], nms, acc, s, s', ⟨hn, hs⟩ => by subst hn hs; simp [pdAppend, ddAddAll]
  | pkg :: r, nms, acc, s, s', ⟨md, nm, s1, s2, nms', h1, h2, hn, h3⟩ => by
    subst hn
    have ih := pdAppend_trace d T dist r nms' (ddAdd acc (pkg, nm)) s2 s' h3
    simp only [pdAppend, RE.bind_apply, h1, h2, pdAppend_step dist pkg acc nm]
    rw [ih]; simp [ddAddAll]

theorem pkgLoop_trace (d : D S O) (M : MM S O) (T : Ext S O) (X : MX6 S O) (imp : R S O Unit) (sfx : List UStr) (it : V O)
    (fuel : Nat) : ∀ (rest : List (List (UStr × V O))) (n : Nat) acc (s s' : S),
    PkgTrace d M T X imp sfx it fuel s rest s' → rest.length < n →
    pkgLoop d M T X imp sfx it fuel n acc s = (s', .ok (ddAddAll acc rest.flatten))
  | _, 0, _, _, _, _, h => by simp at h
  | [], n + 1, acc, s, s', h, _ => by
    rcases h with h | ⟨e, h, he⟩
    · simp [pkgLoop, pyNext, catchC, h, ddAddAll]
    · simp [pkgLoop, pyNext, catchC, h, he, ddAddAll]
  | ps :: rest, n + 1, acc, s, s', ⟨dist, decl, pkgs, nms, s1, s2, s3, s4, h1, h2, h3, h4, hp, h5⟩, hl => by
    subst hp
    have ha := pdAppend_trace d T dist pkgs nms acc s3 s4 h4
    have ih := pkgLoop_trace d M T X imp sfx it fuel rest n (ddAddAll acc (pkgs.zip nms)) s4 s' h5 (by simp at hl; omega)
    have hf : ddAddAll (ddAddAll acc (pkgs.zip nms)) rest.flatten = ddAddAll acc (pkgs.zip nms ++ rest.flatten) := by
      simp [ddAddAll, List.foldl_append]
    rcases h3 with ⟨hd, rfl, rfl⟩ | ⟨hd, h3⟩
    · simp [pkgLoop, pyNext, catchC, h1, h2, hd, ha, ih, hf]
    · subst hd; simp [pkgLoop, pyNext, catchC, h1, h2, h3, ha, ih, hf]

/-- `packages_distributions()` (`__init__.py:1147-1161`), complete. `pdAppend`'s base: after a
distribution's last package the mapping is returned unchanged (1); its step for EVERY package is
one `defaultdict(list)` append, `ddAdd` (2: `pkg_to_dist[pkg]` inserted with `[]` if missing,
then `dist.metadata['Name']` appended). End to end (3): for distributions `distributions()`
gives in order, each with its packages (`_top_level_declared` if non-empty, else
`_top_level_inferred`) and the names `dist.metadata['Name']` read per package (`PkgTrace`),
followed by the iterator's end, `packages_distributions()` is `dict(pkg_to_dist)` with every
(package, name) pair appended in order (`ddAddAll [] pairs`). Read key by key (4): a package's list
is exactly the names paired with it, in order; a package paired with nothing is absent. The
failure paths are `PkgDistRules` 8-14 and `PkgErrRules` 1-7. A `packages_distributions` returning
`{}` (or a `pdAppend` returning `[]` at its end) fails 1, 3 and 4; one dropping a distribution's
last package, or appending names out of order, fails 3-4; one keeping only the last name fails 4. -/
def PkgFullRules : Prop :=
  ∀ (d : D S O) (M : MM S O) (T : Ext S O) (X : MX6 S O) (imp : R S O Unit) (sfx : List UStr) (fuel : Nat),
  (∀ (s : S) dist acc, pdAppend d T dist [] acc s = (s, .ok acc)) ∧
  (∀ (s s1 s2 : S) dist pkg r acc md nm, d.getattr dist "metadata" s = (s1, .ok md) →
    T.getitem md (.str (u "Name")) s1 = (s2, .ok nm) →
    pdAppend d T dist (pkg :: r) acc s = pdAppend d T dist r (ddAdd acc (pkg, nm)) s2) ∧
  (∀ (s s1 s2 s3 s' : S) df ds it rest, X.glob "distributions" s = (s1, .ok df) → d.call df [] [] s1 = (s2, .ok ds) →
    d.iter ds s2 = (s3, .ok it) → PkgTrace d M T X imp sfx it fuel s3 rest s' → rest.length < fuel →
    packagesDistributions d M T X imp sfx fuel s = (s', .ok (ddAddAll [] rest.flatten))) ∧
  (∀ (ps : List (UStr × V O)) k, (ddAddAll [] ps).lookup k =
    if ps.any (·.1 == k) then some ((ps.filter (·.1 == k)).map (·.2)) else none)

theorem pkgFullRules_proven : PkgFullRules (S := S) (O := O) := by
  intro d M T X imp sfx fuel
  refine ⟨fun s dist acc => rfl,
    fun s s1 s2 dist pkg r acc md nm h h2 => by simp [pdAppend, h, h2, pdAppend_step dist pkg acc nm],
    fun s s1 s2 s3 s' df ds it rest h h2 h3 ht hl => ?_,
    fun ps k => by rw [lookup_ddAddAll]; simp [List.lookup]⟩
  have := pkgLoop_trace d M T X imp sfx it fuel rest fuel [] s3 s' ht hl
  simp [packagesDistributions, h, h2, h3, this]

/-! ### `_top_level_inferred` -/

/-- `set.add` in insertion order: a name already present is not added again. -/
def addAll (acc names : List UStr) : List UStr :=
  names.foldl (fun a n => if a.contains n then a else a ++ [n]) acc

theorem addAll_mem : ∀ (names acc : List UStr) (x : UStr), x ∈ addAll acc names ↔ x ∈ acc ∨ x ∈ names
  | [], acc, x => by simp [addAll]
  | n :: r, acc, x => by
    have ih := addAll_mem r (if acc.contains n then acc else acc ++ [n]) x
    simp only [addAll, List.foldl_cons] at ih ⊢
    rw [ih]
    by_cases h : n ∈ acc
    · simp only [List.contains_iff_mem, h, ite_true]
      constructor
      · rintro (h1 | h1)
        · exact Or.inl h1
        · exact Or.inr (List.mem_cons_of_mem _ h1)
      · rintro (h1 | h1)
        · exact Or.inl h1
        · rcases List.mem_cons.mp h1 with rfl | h1
          · exact Or.inl h
          · exact Or.inr h1
    · simp [h, or_assoc]

theorem addAll_nodup : ∀ (names acc : List UStr), acc.Nodup → (addAll acc names).Nodup
  | [], acc, h => by simpa [addAll] using h
  | n :: r, acc, h => by
    have : (if acc.contains n then acc else acc ++ [n]).Nodup := by
      by_cases hn : n ∈ acc
      · simp [hn, h]
      · simp [hn]; exact List.nodup_append.mpr ⟨h, by simp, by simp; exact fun a ha he => hn (he ▸ ha)⟩
    simpa [addAll] using addAll_nodup r _ this

/-- `set(map(_get_toplevel_name, it))` filled: per item, in source order, `next()`, the
`import inspect` (:1195), its `PackagePath` view (`.parts` and `str`, read from :1197 on) and the
name `tlnBody` gives, then the iterator's end. -/
def TliTrace (d : D S O) (X : MX6 S O) (imp : R S O Unit) (sfx : List UStr) (it : V O) : S → List UStr → S → Prop
  | s, [], s' => d.next it s = (s', .ok none) ∨ ∃ e : PE O, d.next it s = (s', .error e) ∧ e.isA "StopIteration" = true
  | s, nm :: r, s' => ∃ x p s1 s2 s3 s4, d.next it s = (s1, .ok (some x)) ∧ imp s1 = (s2, .ok ()) ∧
      X.ppOf x s2 = (s3, .ok p) ∧ tlnBody (O := O) sfx p s3 = (s4, .ok nm) ∧ TliTrace d X imp sfx it s4 r s'

theorem tliFill_trace (d : D S O) (X : MX6 S O) (imp : R S O Unit) (sfx : List UStr) (it : V O) :
    ∀ (names : List UStr) (n : Nat) acc (s s' : S), TliTrace d X imp sfx it s names s' → names.length < n →
    tliFill d X imp sfx it n acc s = (s', .ok (addAll acc names))
  | _, 0, _, _, _, _, h => by simp at h
  | [], n + 1, acc, s, s', h, _ => by
    rcases h with h | ⟨e, h, he⟩
    · simp [tliFill, catchC, h, addAll]
    · simp [tliFill, catchC, h, he, addAll]
  | nm :: r, n + 1, acc, s, s', ⟨x, p, s1, s2, s3, s4, h1, h2, h3, h3', h4⟩, hl => by
    have ih := tliFill_trace d X imp sfx it r n (if acc.contains nm then acc else acc ++ [nm]) s4 s' h4 (by simp at hl; omega)
    simp only [tliFill, getToplevelNameOf, catchC, RE.catchIf_apply, RE.bind_apply, h1, h2, h3, h3', RE.pure_apply]
    rw [ih]; simp [addAll]

/-- `_top_level_inferred(dist)` (`__init__.py:1200-1206`), complete. End to end (1): for files
that `always_iterable` iterates and whose items read as `PackagePath`s with names `names`
(`TliTrace`), followed by the end, the result is the names without a `.` of the set built by
adding each name in order (`addAll`: each name once, at its first occurrence, in the set's
iteration order `X.setOrder`); that set holds exactly the names given (2) with no duplicate (3).
`files` a `str` (or `bytes`, or any non-iterable): after `import inspect` succeeds, the single
item's `PackagePath` reading raising (a `str` has no `.parts`: `AttributeError`) propagates (4,
and for a `str` read by an `isinstance` that says so, 5); its `StopIteration` gives no name (6);
`PkgErrRules` 13-15 give the rest of that branch. In the filling, the reading's `StopIteration`
ends the filling (7) and `PkgErrRules` 10 gives another exception. `None` files give the empty
set's names (8). The deferred `import inspect` (:1195) runs BEFORE the item is read (`_topmost`'s
`name.parts`, :1197): its exception propagates whatever the item is, for the single item (9), a
`str` files in particular (10: with `sys.modules['inspect'] = None`, `_top_level_inferred` of a
distribution whose `files` is `'foo'` raises `ImportError`, not the `AttributeError` of
`'foo'.parts`), and in the filling (11); once it succeeds, `_get_toplevel_name(x)` is the return
expression on the item's `PackagePath` view (12). A `_top_level_inferred` mapping that
`AttributeError` to no name fails 4-5; one keeping duplicates fails 1 and 3; one dropping a name
fails 1-2; one reading `.parts` before `import inspect` fails 9-11 (the reading's own error would
come out). -/
def TliFullRules : Prop :=
  ∀ (d : D S O) (X : MX6 S O) (imp : R S O Unit) (sfx : List UStr) (fuel : Nat),
  (∀ (s s1 s2 s' : S) dist files it names, d.getattr dist "files" s = (s1, .ok files) →
    alwaysIterable d X.isinst files (.tup [.cls "str", .cls "bytes"]) s1 = (s2, .ok (.of it)) →
    TliTrace d X imp sfx it s2 names s' → names.length < fuel →
    topLevelInferred d X imp sfx dist fuel s = (s', .ok ((X.setOrder (addAll [] names)).filter (fun n => !n.contains 46)))) ∧
  (∀ (names : List UStr) x, x ∈ addAll [] names ↔ x ∈ names) ∧
  (∀ (names : List UStr), (addAll [] names).Nodup) ∧
  (∀ (s s1 s2 s3 s4 : S) dist files v e, d.getattr dist "files" s = (s1, .ok files) →
    alwaysIterable d X.isinst files (.tup [.cls "str", .cls "bytes"]) s1 = (s2, .ok (.single v)) →
    imp s2 = (s3, .ok ()) → X.ppOf v s3 = (s4, .error e) → e.isA "StopIteration" = false →
    topLevelInferred d X imp sfx dist fuel s = (s4, .error e)) ∧
  (∀ (s s1 s2 s3 s4 : S) dist t e, d.getattr dist "files" s = (s1, .ok (.str t)) →
    X.isinst (.str t) (.tup [.cls "str", .cls "bytes"]) s1 = (s2, .ok true) → imp s2 = (s3, .ok ()) →
    X.ppOf (.str t) s3 = (s4, .error e) → e.isA "StopIteration" = false → topLevelInferred d X imp sfx dist fuel s = (s4, .error e)) ∧
  (∀ (s s1 s2 s3 s4 : S) dist files v e, d.getattr dist "files" s = (s1, .ok files) →
    alwaysIterable d X.isinst files (.tup [.cls "str", .cls "bytes"]) s1 = (s2, .ok (.single v)) →
    imp s2 = (s3, .ok ()) → X.ppOf v s3 = (s4, .error e) → e.isA "StopIteration" = true →
    topLevelInferred d X imp sfx dist fuel s = (s4, .ok ((X.setOrder []).filter (fun n => !n.contains 46)))) ∧
  (∀ (s s1 s2 s3 : S) it n acc x e, d.next it s = (s1, .ok (some x)) → imp s1 = (s2, .ok ()) →
    X.ppOf x s2 = (s3, .error e) → e.isA "StopIteration" = true → tliFill d X imp sfx it (n + 1) acc s = (s3, .ok acc)) ∧
  (∀ (s s1 : S) dist, d.getattr dist "files" s = (s1, .ok .none) →
    topLevelInferred d X imp sfx dist fuel s = (s1, .ok ((X.setOrder []).filter (fun n => !n.contains 46)))) ∧
  (∀ (s s1 s2 s3 : S) dist files v e, d.getattr dist "files" s = (s1, .ok files) →
    alwaysIterable d X.isinst files (.tup [.cls "str", .cls "bytes"]) s1 = (s2, .ok (.single v)) →
    imp s2 = (s3, .error e) → e.isA "StopIteration" = false → topLevelInferred d X imp sfx dist fuel s = (s3, .error e)) ∧
  (∀ (s s1 s2 s3 : S) dist t e, d.getattr dist "files" s = (s1, .ok (.str t)) →
    X.isinst (.str t) (.tup [.cls "str", .cls "bytes"]) s1 = (s2, .ok true) →
    imp s2 = (s3, .error e) → e.isA "StopIteration" = false → topLevelInferred d X imp sfx dist fuel s = (s3, .error e)) ∧
  (∀ (s s1 s2 : S) it n acc x e, d.next it s = (s1, .ok (some x)) → imp s1 = (s2, .error e) →
    e.isA "StopIteration" = false → tliFill d X imp sfx it (n + 1) acc s = (s2, .error e)) ∧
  (∀ (s s1 s2 : S) x p, imp s = (s1, .ok ()) → X.ppOf x s1 = (s2, .ok p) →
    getToplevelNameOf X imp sfx x s = tlnBody sfx p s2)

theorem tliFullRules_proven : TliFullRules (S := S) (O := O) := by
  intro d X imp sfx fuel
  refine ⟨fun s s1 s2 s' dist files it names h h2 ht hl => ?_,
    fun names x => by simp [addAll_mem],
    fun names => addAll_nodup names [] List.nodup_nil,
    fun s s1 s2 s3 s4 dist files v e h h2 h3 h4 he => by
      simp [topLevelInferred, getToplevelNameOf, catchC, h, h2, h3, h4, he],
    fun s s1 s2 s3 s4 dist t e h h2 h3 h4 he => by
      simp [topLevelInferred, getToplevelNameOf, alwaysIterable, catchC, h, h2, h3, h4, he],
    fun s s1 s2 s3 s4 dist files v e h h2 h3 h4 he => by
      simp [topLevelInferred, getToplevelNameOf, catchC, h, h2, h3, h4, he],
    fun s s1 s2 s3 it n acc x e h h2 h3 he => by simp [tliFill, getToplevelNameOf, catchC, h, h2, h3, he],
    fun s s1 dist h => by simp [topLevelInferred, alwaysIterable, h],
    fun s s1 s2 s3 dist files v e h h2 h3 he => by
      simp [topLevelInferred, getToplevelNameOf, catchC, h, h2, h3, he],
    fun s s1 s2 s3 dist t e h h2 h3 he => by
      simp [topLevelInferred, getToplevelNameOf, alwaysIterable, catchC, h, h2, h3, he],
    fun s s1 s2 it n acc x e h h2 he => by simp [tliFill, getToplevelNameOf, catchC, h, h2, he],
    fun s s1 s2 x p h h2 => by simp [getToplevelNameOf, h, h2]⟩
  have := tliFill_trace d X imp sfx it names fuel [] s2 s' ht hl
  simp [topLevelInferred, h, h2, this]

end PyLean.ImportSys.Meta
