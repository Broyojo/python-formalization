import PyLean.Datetime.ZoneTzpathReset

/-!
# `available_timezones`: whole-body property

`available_timezones()` (`_tzpath.py:118-185`) as a set: the zones of `tzdata`'s `zones` file and
the keys of the `TZif` files under each `TZPATH` root, minus `posixrules` and `localtime`, with the
exceptions that escape it, in the order the calls are made.
-/

namespace PyLean.Datetime.Zone.Tzpath

open PyLean PyLean.TextLibs.Path

/-- The exception that leaves the `try` body of `_tzpath.py:133-139`, in call order: `files`,
`joinpath`, `open`, then `close()` in `__exit__` (which replaces an exception of the iteration),
then the exception that ended the iteration. -/
def tzEsc (t : TzdataEnv) : Option ZErr :=
  match t.files, t.joinpath, t.openR, t.close, t.iterEnd with
  | some e, _, _, _, _ => some (.exc e)
  | none, some e, _, _, _ => some (.exc e)
  | none, none, some e, _, _ => some (.exc e)
  | none, none, none, some c, _ => some (.exc c)
  | none, none, none, none, ie => ie.map .exc

/-- The `zones` file was opened, so its lines were read. -/
def tzOpened (t : TzdataEnv) : Prop := t.files = none ∧ t.joinpath = none ∧ t.openR = none

/-- The candidate of one file path: `(os.path.relpath(fp, tz_root), fp)`. -/
def candOf (env : AEnv) (tzRoot fp : Str) : ZPy (Str × Str) := (relKey env.px fp tzRoot).map (·, fp)

/-- `(key, fpath)` for each file `os.walk(tz_root)` lists (with `right` and `posix` pruned at
the top), in walk order: `key` is `os.path.relpath(fpath, tz_root)`. A root that does not exist
gives none; the first exception of `relpath`, else the walk's own exception, is the root's. -/
def candsOf (env : AEnv) (tzRoot : Str) : ZPy (List (Str × Str)) :=
  if !existsG env.fs tzRoot then .ok []
  else
    let w := walkGo env.fs (pruneHook tzRoot) env.fuel [tzRoot] []
    match (w.1.flatMap (fun t => t.2.2.map (joinS t.1))).mapM (candOf env tzRoot) with
    | .error e => .error e
    | .ok cs =>
      match w.2 with
      | some e => .error e
      | none => .ok cs

/-- `available_timezones()`: an exception of the `tzdata` stage that is neither an `ImportError`
nor a `FileNotFoundError` propagates; otherwise the first root (in `TZPATH` order) whose walk or
`relpath` raises gives that exception; otherwise the result is a set (no repeats) holding
exactly the names other than `posixrules` and `localtime` that are a non-empty stripped line of
the `zones` file (when it was opened; lines read before a caught exception count) or the
non-empty key of a listed file whose first four bytes are `b"TZif"`. -/
def AvailableExact : Prop :=
  ∀ (env : AEnv) (tzpath : List Str),
    (∀ e, tzEsc env.tzdata = some e → tzCaught e = false →
      availableTimezones env tzpath = .error e) ∧
    ((∀ e, tzEsc env.tzdata = some e → tzCaught e = true) →
      (∀ pre r post e, tzpath = pre ++ r :: post → (∀ x ∈ pre, ∃ c, candsOf env x = .ok c) →
        candsOf env r = .error e → availableTimezones env tzpath = .error e) ∧
      ((∀ x ∈ tzpath, ∃ c, candsOf env x = .ok c) →
        ∃ S, availableTimezones env tzpath = .ok S ∧ S.Nodup ∧
          ∀ z, z ∈ S ↔ (z ≠ posixrules ∧ z ≠ localtime ∧
            ((tzOpened env.tzdata ∧ ∃ l ∈ env.tzdata.lines, stripS l = z ∧ z ≠ []) ∨
             ∃ x ∈ tzpath, ∃ c, candsOf env x = .ok c ∧
               ∃ fp, (z, fp) ∈ c ∧ z ≠ [] ∧ validKey env.fs fp = true))))

/-! ### Sets as lists -/

theorem setAdd_nodup (l : List Str) (x : Str) (h : l.Nodup) : (setAdd l x).Nodup := by
  unfold setAdd
  split
  · exact h
  · rename_i hx
    rw [List.nodup_append]
    refine ⟨h, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩, ?_⟩
    intro a ha b hb
    simp at hb
    subst hb
    rintro rfl
    exact hx ha

theorem mem_setAdd (l : List Str) (x z : Str) : z ∈ setAdd l x ↔ z ∈ l ∨ z = x := by
  unfold setAdd
  split
  · rename_i hx
    constructor
    · exact Or.inl
    · rintro (h | rfl)
      · exact h
      · exact hx
  · simp

/-! ### The `zones` file -/

theorem addZones_spec : ∀ (lines acc : List Str), acc.Nodup →
    (addZones acc lines).Nodup ∧
    ∀ z, z ∈ addZones acc lines ↔ z ∈ acc ∨ ∃ l ∈ lines, stripS l = z ∧ z ≠ []
  | [], acc, h => by simp [addZones, h]
  | l :: rest, acc, h => by
    have step : addZones acc (l :: rest) =
        addZones (if (stripS l).isEmpty then acc else setAdd acc (stripS l)) rest := by
      simp [addZones, List.foldl_cons]
    rw [step]
    by_cases he : (stripS l).isEmpty = true
    · rw [if_pos he]
      obtain ⟨h1, h2⟩ := addZones_spec rest acc h
      refine ⟨h1, fun z => ?_⟩
      rw [h2]
      have he' : stripS l = [] := List.isEmpty_iff.mp he
      constructor
      · rintro (h | ⟨l', hl', h3⟩)
        · exact Or.inl h
        · exact Or.inr ⟨l', by simp [hl'], h3⟩
      · rintro (h | ⟨l', hl', h3, h4⟩)
        · exact Or.inl h
        · simp at hl'
          rcases hl' with rfl | hl'
          · exact absurd (h3 ▸ he') h4
          · exact Or.inr ⟨l', hl', h3, h4⟩
    · rw [if_neg he]
      obtain ⟨h1, h2⟩ := addZones_spec rest (setAdd acc (stripS l)) (setAdd_nodup acc _ h)
      refine ⟨h1, fun z => ?_⟩
      rw [h2, mem_setAdd]
      have hne : stripS l ≠ [] := fun h0 => he (by simp [h0])
      constructor
      · rintro ((h | rfl) | ⟨l', hl', h3⟩)
        · exact Or.inl h
        · exact Or.inr ⟨l, by simp, rfl, hne⟩
        · exact Or.inr ⟨l', by simp [hl'], h3⟩
      · rintro (h | ⟨l', hl', h3, h4⟩)
        · exact Or.inl (Or.inl h)
        · simp at hl'
          rcases hl' with rfl | hl'
          · exact Or.inl (Or.inr h3.symm)
          · exact Or.inr ⟨l', hl', h3, h4⟩

theorem readZones_err (t : TzdataEnv) (e : ZErr) (h : tzEsc t = some e) (hc : tzCaught e = false) :
    readZones t = .error e := by
  unfold tzEsc at h
  unfold readZones
  rcases h1 : t.files with _ | e1 <;> rcases h2 : t.joinpath with _ | e2 <;>
    rcases h3 : t.openR with _ | e3 <;> rcases h4 : t.close with _ | e4 <;>
    rcases h5 : t.iterEnd with _ | e5 <;> simp_all

/-- `valid_zones` after the `try` statement when nothing escaped it. -/
def zonesInit (t : TzdataEnv) : List Str :=
  if t.files = none ∧ t.joinpath = none ∧ t.openR = none then addZones [] t.lines else []

theorem zonesInit_spec (t : TzdataEnv) : (zonesInit t).Nodup ∧
    ∀ z, z ∈ zonesInit t ↔ (tzOpened t ∧ ∃ l ∈ t.lines, stripS l = z ∧ z ≠ []) := by
  unfold zonesInit
  by_cases ho : t.files = none ∧ t.joinpath = none ∧ t.openR = none
  · obtain ⟨h1, h2⟩ := addZones_spec t.lines [] List.nodup_nil
    rw [if_pos ho]
    exact ⟨h1, fun z => by rw [h2]; simp [tzOpened, ho]⟩
  · rw [if_neg ho]
    refine ⟨List.nodup_nil, fun z => ?_⟩
    simp only [List.not_mem_nil, false_iff]
    rintro ⟨h, _⟩
    exact ho h

theorem readZones_ok (t : TzdataEnv) (h : ∀ e, tzEsc t = some e → tzCaught e = true) :
    readZones t = .ok (zonesInit t) := by
  unfold zonesInit
  unfold tzEsc at h
  unfold readZones
  rcases h1 : t.files with _ | e1 <;> rcases h2 : t.joinpath with _ | e2 <;>
    rcases h3 : t.openR with _ | e3 <;> rcases h4 : t.close with _ | e4 <;>
    rcases h5 : t.iterEnd with _ | e5 <;> simp_all

/-! ### The files of one root -/

/-- `valid_zones` after the candidates `cs`, as `_tzpath.py:170-174` treats each. -/
def addC (fs : Fs) (vz : List Str) (cs : List (Str × Str)) : List Str :=
  cs.foldl (fun vz c => if c.1.isEmpty || vz.contains c.1 then vz
    else if validKey fs c.2 then setAdd vz c.1 else vz) vz

theorem addC_spec (fs : Fs) : ∀ (cs : List (Str × Str)) (vz : List Str), vz.Nodup →
    (addC fs vz cs).Nodup ∧
    ∀ z, z ∈ addC fs vz cs ↔ z ∈ vz ∨ ∃ fp, (z, fp) ∈ cs ∧ z ≠ [] ∧ validKey fs fp = true
  | [], vz, h => by simp [addC, h]
  | (k, fp) :: rest, vz, h => by
    have step : addC fs vz ((k, fp) :: rest) = addC fs (if k.isEmpty || vz.contains k then vz
        else if validKey fs fp then setAdd vz k else vz) rest := by
      simp [addC, List.foldl_cons]
    rw [step]
    have hcase : ∀ vz', vz'.Nodup → (∀ z, z ∈ vz' ↔ z ∈ vz ∨ (z = k ∧ z ≠ [] ∧ validKey fs fp = true)) →
        (addC fs vz' rest).Nodup ∧
        ∀ z, z ∈ addC fs vz' rest ↔ z ∈ vz ∨ ∃ fp', (z, fp') ∈ (k, fp) :: rest ∧ z ≠ [] ∧
          validKey fs fp' = true := by
      intro vz' hn hm
      obtain ⟨h1, h2⟩ := addC_spec fs rest vz' hn
      refine ⟨h1, fun z => ?_⟩
      rw [h2, hm]
      constructor
      · rintro ((h | ⟨rfl, h3, h4⟩) | ⟨fp', h5, h6, h7⟩)
        · exact Or.inl h
        · exact Or.inr ⟨fp, by simp, h3, h4⟩
        · exact Or.inr ⟨fp', by simp [h5], h6, h7⟩
      · rintro (h | ⟨fp', h5, h6, h7⟩)
        · exact Or.inl (Or.inl h)
        · simp at h5
          rcases h5 with ⟨rfl, rfl⟩ | h5
          · exact Or.inl (Or.inr ⟨rfl, h6, h7⟩)
          · exact Or.inr ⟨fp', h5, h6, h7⟩
    by_cases hk : (k.isEmpty || vz.contains k) = true
    · rw [if_pos hk]
      refine hcase vz h (fun z => ⟨Or.inl, ?_⟩)
      rintro (h | ⟨rfl, h3, _⟩)
      · exact h
      · simp at hk
        rcases hk with hk | hk
        · exact absurd hk h3
        · exact hk
    · rw [if_neg hk]
      simp at hk
      by_cases hv : validKey fs fp = true
      · rw [if_pos hv]
        refine hcase (setAdd vz k) (setAdd_nodup vz k h) (fun z => ?_)
        rw [mem_setAdd]
        constructor
        · rintro (h | rfl)
          · exact Or.inl h
          · exact Or.inr ⟨rfl, hk.1, hv⟩
        · rintro (h | ⟨rfl, _, _⟩)
          · exact Or.inl h
          · exact Or.inr rfl
      · rw [if_neg hv]
        refine hcase vz h (fun z => ⟨Or.inl, ?_⟩)
        rintro (h | ⟨_, _, h4⟩)
        · exact h
        · exact absurd h4 hv

theorem addC_append (fs : Fs) (vz : List Str) (a b : List (Str × Str)) :
    addC fs vz (a ++ b) = addC fs (addC fs vz a) b := by
  simp [addC, List.foldl_append]

theorem fileLoop_eq (env : AEnv) (tzRoot root : Str) :
    ∀ (files vz : List Str), fileLoop env tzRoot root files vz =
      ((files.map (joinS root)).mapM (candOf env tzRoot)).map (addC env.fs vz)
  | [], vz => by simp [fileLoop, addC, Except.map, pure, Except.pure]
  | f :: rest, vz => by
    have ih := fun vz => fileLoop_eq env tzRoot root rest vz
    simp only [fileLoop, List.map_cons, List.mapM_cons, candOf]
    cases hk : relKey env.px (joinS root f) tzRoot with
    | error e => simp [Except.map, bind, Except.bind]
    | ok key =>
      simp only [Except.map, bind, Except.bind, ih]
      cases hm : (rest.map (joinS root)).mapM (candOf env tzRoot) with
      | error e =>
        by_cases h1 : (key.isEmpty || vz.contains key) = true
        · simp [h1, hm, Except.map]
        · by_cases h2 : validKey env.fs (joinS root f) = true <;> simp [h1, h2, hm, Except.map]
      | ok cs =>
        have step : addC env.fs vz ((key, joinS root f) :: cs) =
            addC env.fs (if key.isEmpty || vz.contains key then vz
              else if validKey env.fs (joinS root f) then setAdd vz key else vz) cs := by
          simp [addC, List.foldl_cons]
        by_cases h1 : key = [] ∨ key ∈ vz
        · simp [h1, hm, Except.map, pure, Except.pure, step]
        · by_cases h2 : validKey env.fs (joinS root f) = true <;>
            simp [h1, h2, hm, Except.map, pure, Except.pure, step]

theorem mapM_append_ex {α β ε : Type} (f : α → Except ε β) :
    ∀ (a b : List α), (a ++ b).mapM f = (do let x ← a.mapM f; let y ← b.mapM f; pure (x ++ y))
  | [], b => by
    cases h : b.mapM f <;> simp [h, bind, Except.bind, pure, Except.pure]
  | x :: a, b => by
    have ih := mapM_append_ex f a b
    simp only [List.cons_append, List.mapM_cons, ih]
    cases h1 : f x <;> cases h2 : a.mapM f <;> cases h3 : b.mapM f <;>
      simp [h1, h2, h3, bind, Except.bind, pure, Except.pure]

theorem tripleLoop_eq (env : AEnv) (tzRoot : Str) :
    ∀ (ts : List Triple) (vz : List Str), tripleLoop env tzRoot ts vz =
      ((ts.flatMap (fun t => t.2.2.map (joinS t.1))).mapM (candOf env tzRoot)).map (addC env.fs vz)
  | [], vz => by simp [tripleLoop, addC, Except.map, pure, Except.pure]
  | (root, ds, files) :: rest, vz => by
    have ih := fun vz => tripleLoop_eq env tzRoot rest vz
    simp only [tripleLoop, fileLoop_eq, List.flatMap_cons, mapM_append_ex]
    cases h1 : (files.map (joinS root)).mapM (candOf env tzRoot) with
    | error e => simp [Except.map, bind, Except.bind]
    | ok a =>
      simp only [Except.map, bind, Except.bind, ih]
      cases h2 : (rest.flatMap (fun t => t.2.2.map (joinS t.1))).mapM (candOf env tzRoot) with
      | error e => simp
      | ok b => simp [pure, Except.pure, addC_append]

theorem scanRoot_eq (env : AEnv) (vz : List Str) (tzRoot : Str) :
    scanRoot env vz tzRoot = (candsOf env tzRoot).map (addC env.fs vz) := by
  unfold scanRoot candsOf
  by_cases he : existsG env.fs tzRoot = true
  · simp only [he, Bool.not_true, Bool.false_eq_true, if_false]
    rw [tripleLoop_eq]
    cases h1 : ((walkGo env.fs (pruneHook tzRoot) env.fuel [tzRoot] []).1.flatMap
        (fun t => t.2.2.map (joinS t.1))).mapM (candOf env tzRoot) with
    | error e =>
      simp [Except.map, h1]
    | ok cs =>
      cases h2 : (walkGo env.fs (pruneHook tzRoot) env.fuel [tzRoot] []).2 with
      | none => simp [Except.map, h1, h2]
      | some e => simp [Except.map, h1, h2]
  · simp [he, Except.map, addC]

/-! ### All roots -/

theorem roots_err (env : AEnv) :
    ∀ (pre : List Str) (r : Str) (post : List Str) (e : ZErr) (vz : List Str),
      (∀ x ∈ pre, ∃ c, candsOf env x = .ok c) → candsOf env r = .error e →
      (pre ++ r :: post).foldlM (scanRoot env) vz = .error e
  | [], r, post, e, vz, _, he => by
    simp [List.foldlM_cons, scanRoot_eq, he, Except.map, bind, Except.bind]
  | x :: pre, r, post, e, vz, hp, he => by
    obtain ⟨c, hc⟩ := hp x (by simp)
    have ih := roots_err env pre r post e (addC env.fs vz c) (fun y hy => hp y (by simp [hy])) he
    simp [List.foldlM_cons, scanRoot_eq, hc, Except.map, bind, Except.bind, ih]

theorem roots_ok (env : AEnv) :
    ∀ (tzpath vz : List Str), (∀ x ∈ tzpath, ∃ c, candsOf env x = .ok c) → vz.Nodup →
      ∃ S, tzpath.foldlM (scanRoot env) vz = .ok S ∧ S.Nodup ∧
        ∀ z, z ∈ S ↔ z ∈ vz ∨ ∃ x ∈ tzpath, ∃ c, candsOf env x = .ok c ∧
          ∃ fp, (z, fp) ∈ c ∧ z ≠ [] ∧ validKey env.fs fp = true
  | [], vz, _, hn => ⟨vz, rfl, hn, fun z => by simp⟩
  | x :: rest, vz, hp, hn => by
    obtain ⟨c, hc⟩ := hp x (by simp)
    obtain ⟨hn1, hm1⟩ := addC_spec env.fs c vz hn
    obtain ⟨S, hS, hSn, hSm⟩ := roots_ok env rest (addC env.fs vz c)
      (fun y hy => hp y (by simp [hy])) hn1
    refine ⟨S, ?_, hSn, fun z => ?_⟩
    · simp [List.foldlM_cons, scanRoot_eq, hc, Except.map, bind, Except.bind, hS]
    · rw [hSm, hm1]
      constructor
      · rintro ((h | ⟨fp, h1, h2, h3⟩) | ⟨y, hy, c', hc', fp, h1, h2, h3⟩)
        · exact Or.inl h
        · exact Or.inr ⟨x, by simp, c, hc, fp, h1, h2, h3⟩
        · exact Or.inr ⟨y, by simp [hy], c', hc', fp, h1, h2, h3⟩
      · rintro (h | ⟨y, hy, c', hc', fp, h1, h2, h3⟩)
        · exact Or.inl (Or.inl h)
        · simp at hy
          rcases hy with rfl | hy
          · rw [hc] at hc'
            cases hc'
            exact Or.inl (Or.inr ⟨fp, h1, h2, h3⟩)
          · exact Or.inr ⟨y, hy, c', hc', fp, h1, h2, h3⟩

theorem mem_eraseIf (l : List Str) (a z : Str) (h : l.Nodup) :
    z ∈ (if l.contains a then l.erase a else l) ↔ z ≠ a ∧ z ∈ l := by
  split
  · exact List.Nodup.mem_erase_iff h
  · rename_i ha
    constructor
    · intro hz
      refine ⟨?_, hz⟩
      rintro rfl
      exact ha (by simpa using hz)
    · exact fun h => h.2

theorem nodup_eraseIf (l : List Str) (a : Str) (h : l.Nodup) :
    (if l.contains a then l.erase a else l).Nodup := by
  split
  · exact List.Nodup.erase a h
  · exact h

theorem availableExact_proven : AvailableExact := by
  intro env tzpath
  refine ⟨fun e he hc => ?_, fun hcaught => ⟨fun pre r post e hi hp he => ?_, fun hall => ?_⟩⟩
  · simp [availableTimezones, readZones_err env.tzdata e he hc, bind, Except.bind]
  · subst hi
    simp [availableTimezones, readZones_ok env.tzdata hcaught, bind, Except.bind,
      roots_err env pre r post e _ hp he]
  · have hz0 := readZones_ok env.tzdata hcaught
    have hZn := zonesInit_spec env.tzdata
    obtain ⟨S, hS, hSn, hSm⟩ := roots_ok env tzpath (zonesInit env.tzdata) hall hZn.1
    have hn1 := nodup_eraseIf S posixrules hSn
    refine ⟨_, ?_, nodup_eraseIf _ localtime hn1, fun z => ?_⟩
    · simp only [availableTimezones, hz0, bind, Except.bind, hS, pure, Except.pure]
    · rw [mem_eraseIf _ _ _ hn1, mem_eraseIf _ _ _ hSn, hSm, hZn.2]
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨h2, h1, h3⟩
      · rintro ⟨h1, h2, h3⟩
        exact ⟨h2, h1, h3⟩

end PyLean.Datetime.Zone.Tzpath
