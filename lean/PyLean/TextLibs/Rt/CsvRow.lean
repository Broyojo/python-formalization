import PyLean.TextLibs.CsvObjLaws

/-!
`csv.DictWriter._dict_to_list` (Lib/csv.py:214-220) on a dict and a list of field names, and the items of the generator that it gives, in the world with real
lists, dicts and sets of CsvObjWorld.lean. The keys, names and values are of any type `K` with an `==`.
-/

namespace PyLean.TextLibs.Rt.CsvRow

open PyLean PyLean.CoreLibs.Functools.Eff PyLean.TextLibs.Csv.Obj PyLean.TextLibs.Csv.Obj.Real

variable {K : Type}

/-- The generator `g` gives these values one after the other, and then ends. -/
def Yields (g : EM (S K) (Option (V K))) : List (Cell K) → S K → Prop
  | [], s => ∃ s', g s = (.ok none, s')
  | c :: r, s => ∃ s', g s = (.ok (some (cellV c)), s') ∧ Yields g r s'
/-- The value of the dict for a name: that of a key equal to it, or `rest` if no key is. -/
def ValueFor (O : KOps K) (d : List (K × Cell K)) (rest : K) (n : K) (c : Cell K) : Prop :=
  (∃ k, (k, c) ∈ d ∧ O.eq k n = true) ∨ ((∀ p ∈ d, O.eq p.1 n = false) ∧ c = .el rest)
def Row (O : KOps K) (d : List (K × Cell K)) (rest : K) : List K → List (Cell K) → Prop
  | [], [] => True
  | n :: r, c :: l => ValueFor O d rest n c ∧ Row O d rest r l
  | _, _ => False
/-- A key of the dict that is equal to no name -/
def Extra (O : KOps K) (names : List K) (d : List (K × Cell K)) (k : K) : Prop := (∃ c, (k, c) ∈ d) ∧ ∀ n ∈ names, O.eq k n = false

/-- `f` is the body and `g` one step of the generator. With extrasaction 'raise' and a key that is equal to no name, `f` raises a ValueError with the `repr()`s of just these
keys, each once if the keys of the dict are different, in the order of the set. Else `f` gives a generator, and this gives for each name, in the order of the names, the value of
the key equal to it or restval. -/
def DictRowLaw (f : {K : Type} → KOps K → Nat → V K → V K → EM (S K) (V K)) (g : {K : Type} → KOps K → V K → V K → V K → EM (S K) (Option (V K))) : Prop :=
  ∀ (K : Type) (O : KOps K) (s : S K) (names : List K) (r : K → String), s.names = some names → (∀ n ∈ names, O.hashS n = none ∧ O.hashD n = none) →
    (∀ k, O.repr k = .ok (r k)) → (∀ l, (O.order l).Perm l) →
  ∃ N, ∀ fuel ≥ N,
    ((s.raises = true ∧ ∃ k, Extra O names s.d k) → ∃ (bad : List K) (it : List K), (∀ k, k ∈ bad ↔ Extra O names s.d k) ∧ ((s.d.map (·.1)).Nodup → bad.Nodup) ∧
      f O fuel .self .dict s = (.error (.valueError ("dict contains fields not in fieldnames: " ++ ", ".intercalate (bad.map r))), { s with it := it })) ∧
    (¬(s.raises = true ∧ ∃ k, Extra O names s.d k) → ∃ s' values, f O fuel .self .dict s = (.ok .gen, s') ∧ Row O s.d s.restval names values ∧ Yields (g O .self .dict .it) values s')
def DictRowReal : Prop := DictRowLaw (fun O => dictToList (W0 O)) (fun O => genStep (W0 O))

theorem reprs_ok {O : KOps K} {r : K → String} (h : ∀ k, O.repr k = .ok (r k)) : ∀ l, reprsLaw O l = .ok (l.map r)
  | [] => rfl
  | k :: l => by simp [reprsLaw, h, reprs_ok h l]
theorem hash_ok {O : KOps K} : ∀ {l : List K}, (∀ n ∈ l, O.hashS n = none) → firstErr O.hashS l = none
  | [], _ => rfl
  | k :: l, h => by simp only [firstErr, h k (by simp)]; exact hash_ok fun n m => h n (by simp [m])
theorem extra_iff (O : KOps K) (names : List K) (d : List (K × Cell K)) (k : K) :
    k ∈ (d.map (·.1)).filter (fun k => !names.any (O.eq k)) ↔ Extra O names d k := by
  simp [Extra, List.mem_filter]

theorem get_value (O : KOps K) (d : List (K × Cell K)) (rest n : K) : ValueFor O d rest n ((Real.get O d n).getD (.el rest)) := by
  unfold Real.get
  cases h : d.find? fun p => O.eq p.1 n with
  | none => exact .inr ⟨fun p hp => by simpa using List.find?_eq_none.mp h p hp, rfl⟩
  | some p => exact .inl ⟨p.1, List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩
theorem step_cons (O : KOps K) (s : S K) (n : K) (r : List K) (h : O.hashD n = none) :
    genStep (W0 O) .self .dict .it { s with it := n :: r } = (.ok (some (cellV ((Real.get O s.d n).getD (.el s.restval)))), { s with it := r }) := by
  simp only [genStep, bind_run, tryE_run, w0_next, next0, pure_run, h, w0_getm, w0_restval, w0_callGet, getD_cell]
theorem yields_run (O : KOps K) (s : S K) : ∀ names : List K, (∀ n ∈ names, O.hashD n = none) →
    Row O s.d s.restval names (names.map fun n => (Real.get O s.d n).getD (.el s.restval)) ∧
    Yields (genStep (W0 O) .self .dict .it) (names.map fun n => (Real.get O s.d n).getD (.el s.restval)) { s with it := names }
  | [], _ => ⟨trivial, _, by simp only [genStep, bind_run, tryE_run, w0_next, next0, w0_stop, isStop_stop, ↓reduceIte, pure_run]; rfl⟩
  | n :: r, h => by
    obtain ⟨a, b⟩ := yields_run O s r fun m hm => h m (by simp [hm])
    exact ⟨⟨get_value O _ _ n, a⟩, _, step_cons O s n r (h n (by simp)), b⟩

theorem dictRowReal_proven : DictRowReal := fun K O s names r hn hh hr ho => by
  refine ⟨wrongLen O names s.d + 1, fun fuel hf => ?_⟩
  obtain ⟨it, e⟩ := check_run O fuel s names hn (by omega)
  have fe := hash_ok fun n m => (hh n m).1
  constructor
  · rintro ⟨h1, k, hk⟩
    refine ⟨O.order ((s.d.map (·.1)).filter fun k => !names.any (O.eq k)), it, fun k => (ho _).mem_iff.trans (extra_iff O names s.d k), fun nd => by
      have := List.Pairwise.filter (fun k => !names.any (O.eq k)) nd
      exact (ho _).nodup_iff.mpr this, ?_⟩
    have ne : ((s.d.map (·.1)).filter fun k => !names.any (O.eq k)).isEmpty = false := by
      cases h : (s.d.map (·.1)).filter fun k => !names.any (O.eq k) with
      | nil => have := (extra_iff O names s.d k).mpr hk; rw [h] at this; simp at this
      | cons => rfl
    have c : checkLaw O s.raises names s.d = some (.valueError ("dict contains fields not in fieldnames: " ++ ", ".intercalate ((O.order ((s.d.map (·.1)).filter fun k => !names.any (O.eq k))).map r))) := by
      unfold checkLaw; simp only [h1, if_true, fe, ne, Bool.false_eq_true, if_false, reprs_ok hr]
    rw [c] at e; exact e
  · intro h
    have c : checkLaw O s.raises names s.d = none := by
      unfold checkLaw
      cases h1 : s.raises with
      | false => rfl
      | true =>
        have em : ((s.d.map (·.1)).filter fun k => !names.any (O.eq k)).isEmpty = true := by
          cases h2 : (s.d.map (·.1)).filter fun k => !names.any (O.eq k) with
          | nil => rfl
          | cons k _ => exact absurd ⟨h1, k, (extra_iff O names s.d k).mp (by rw [h2]; simp)⟩ h
        simp only [if_true, fe, em]
    rw [c] at e
    exact ⟨_, _, e, yields_run O s names fun n m => (hh n m).2⟩
end PyLean.TextLibs.Rt.CsvRow
