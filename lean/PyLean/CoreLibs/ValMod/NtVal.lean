import PyLean.CoreLibs.Coll.NamedtupleProps
import PyLean.CoreLibs.Coll.ChainMapProps

/-! collections.namedtuple on actual names: which name rename=True changes, the value of each default, and the exception of each kind of bad input. The body is that of CoreLibs/Coll/Namedtuple.lean. -/

namespace PyLean.CoreLibs.ValMod.Nt
open PyLean PyLean.CoreLibs.Coll

variable {ν : Type}

/-- The i-th name is no identifier, a keyword, starts with an underscore, or is among the names before it. -/
def Bad (U : UniId) (N : List String) (i : Nat) (n : String) : Prop := U.isidentifier n = false ∨ iskeyword n = true ∨ startsUnderscore n = true ∨ n ∈ N.take i
/-- A name of a type or a field -/
def Good (U : UniId) (n : String) : Prop := U.isidentifier n = true ∧ iskeyword n = false
/-- The class: its names, the parameters of `__new__`, the defaults, and `_field_defaults` in the order of the fields -/
def ClassIs (T : NT ν) (tn : String) (F : List String) (d : List ν) : Prop :=
  T.typename = tn ∧ T.fields = F ∧ T.args = F ∧ T.defaults = d ∧ T.fieldDefaults.length = d.length ∧
  ∀ (i : Nat) (h : i < d.length), ∃ n, F[F.length - d.length + i]? = some n ∧ T.fieldDefaults[i]? = some (n, d[i])
abbrev Fn (ν : Type) := UniId → String → FieldNames → Bool → Option (List ν) → Py (NT ν)
/-- rename=True -/
def RenameLaw (f : Fn ν) : Prop := ∀ U tn N d, Good U tn → (∀ i, U.isidentifier (posName i) = true ∧ U.nfkc (posName i) = posName i) → (∀ n ∈ N, U.nfkc n = n) → (d.getD []).length ≤ N.length →
  ∃ T F, f U tn (.list N) true d = .ok T ∧ ClassIs T tn F (d.getD []) ∧ F.length = N.length ∧
    ∀ (i : Nat) (h : i < N.length), (Bad U N i N[i] → F[i]? = some (posName i)) ∧ (¬Bad U N i N[i] → F[i]? = some N[i])
/-- rename=False with names that are allowed -/
def PlainLaw (f : Fn ν) : Prop := ∀ U tn N d, (∀ n ∈ tn :: N, Good U n) → (∀ n ∈ N, startsUnderscore n = false ∧ U.nfkc n = n) → N.Nodup → (d.getD []).length ≤ N.length →
  ∃ T, f U tn (.list N) false d = .ok T ∧ ClassIs T tn N (d.getD [])
def valueErr (t n : String) : PyExc := .valueError (t ++ pyStrRepr n)
/-- The exceptions, in their order -/
def ErrorLaw (f : Fn ν) : Prop := ∀ U tn N d,
  (∀ r, U.isidentifier tn = false → f U tn (.list N) r d = .error (valueErr "Type names and field names must be valid identifiers: " tn)) ∧
  (∀ r, U.isidentifier tn = true → iskeyword tn = true → f U tn (.list N) r d = .error (valueErr "Type names and field names cannot be a keyword: " tn)) ∧
  (Good U tn → ∀ pre n post, N = pre ++ n :: post → (∀ m ∈ pre, Good U m) →
    (U.isidentifier n = false → f U tn (.list N) false d = .error (valueErr "Type names and field names must be valid identifiers: " n)) ∧
    (U.isidentifier n = true → iskeyword n = true → f U tn (.list N) false d = .error (valueErr "Type names and field names cannot be a keyword: " n))) ∧
  ((∀ n ∈ tn :: N, Good U n) → ∀ pre n post, N = pre ++ n :: post → (∀ m ∈ pre, startsUnderscore m = false) → pre.Nodup →
    (startsUnderscore n = true → f U tn (.list N) false d = .error (valueErr "Field names cannot start with an underscore: " n)) ∧
    (startsUnderscore n = false → n ∈ pre → f U tn (.list N) false d = .error (valueErr "Encountered duplicate field name: " n))) ∧
  (N.length < (d.getD []).length → ((∀ n ∈ tn :: N, Good U n) → (∀ n ∈ N, startsUnderscore n = false) → N.Nodup → f U tn (.list N) false d = .error (.typeError "Got more default values than field names")) ∧
    (Good U tn → (∀ i, U.isidentifier (posName i) = true) → f U tn (.list N) true d = .error (.typeError "Got more default values than field names")))
def NtLaw (f : Fn ν) : Prop := RenameLaw f ∧ PlainLaw f ∧ ErrorLaw f

theorem rename_at (U : UniId) : ∀ (l seen : List String) (i k : Nat) (h : k < l.length),
    (renameLoop U seen i l)[k]? = some (if (U.isidentifier l[k] = false ∨ iskeyword l[k] = true ∨ startsUnderscore l[k] = true ∨ l[k] ∈ seen ∨ l[k] ∈ l.take k) then posName (i + k) else l[k])
  | [], _, _, _, h => by cases h
  | a :: t, seen, i, 0, _ => by
    simp only [renameLoop, List.getElem?_cons_zero, List.getElem_cons_zero, List.take_zero, List.not_mem_nil, or_false, Nat.add_zero]
    congr 1
    simp only [Bool.or_eq_true, Bool.not_eq_true', List.contains_iff_mem, or_assoc]
  | a :: t, seen, i, k + 1, h => by
    simp only [renameLoop, List.getElem?_cons_succ, List.getElem_cons_succ, List.take_succ_cons]
    rw [rename_at U t (a :: seen) (i + 1) k (by simpa using h)]
    simp only [List.mem_cons, show i + 1 + k = i + (k + 1) by omega]
    congr 1
    have : ∀ (A B C D E F : Prop), (A ∨ B ∨ C ∨ (E ∨ D) ∨ F) ↔ (A ∨ B ∨ C ∨ D ∨ E ∨ F) := by intros; grind
    simp only [this]

theorem defaults_are (F : List String) (d : List ν) (hF : F.Nodup) (hd : d.length ≤ F.length) :
    (fieldDefaultsOf F d).length = d.length ∧ ∀ (i : Nat) (h : i < d.length), ∃ n, F[F.length - d.length + i]? = some n ∧ (fieldDefaultsOf F d)[i]? = some (n, d[i]) := by
  have e : (F.reverse.zip d.reverse).reverse = (F.drop (F.length - d.length)).zip d := by
    apply List.ext_getElem
    · simp; omega
    · intro i h1 h2
      simp only [List.length_reverse, List.length_zip, List.length_drop] at h1 h2
      simp only [List.getElem_reverse, List.getElem_zip, List.length_zip, List.length_reverse, List.getElem_drop]
      congr 1 <;> congr 1 <;> omega
  have w : D.WF ((F.drop (F.length - d.length)).zip d) := by
    show (((F.drop (F.length - d.length)).zip d).map Prod.fst).Nodup
    rw [List.map_fst_zip (by simp; omega)]
    exact (List.drop_sublist _ _).nodup hF
  unfold fieldDefaultsOf
  rw [e, update_nil_WF w]
  refine ⟨by simp; omega, fun i h => ?_⟩
  have h2 : F.length - d.length + i < F.length := by omega
  refine ⟨F[F.length - d.length + i], List.getElem?_eq_getElem h2, ?_⟩
  rw [List.getElem?_eq_getElem (by simp; omega)]
  simp

theorem made {U : UniId} {tn : String} {N : List String} {r : Bool} {d : Option (List ν)} {F : List String} (hF : F = if r then renameLoop U [] 0 N else N)
    (h1 : ∀ n ∈ tn :: F, Good U n) (h2 : r = false → ∀ n ∈ F, startsUnderscore n = false) (h3 : F.Nodup) (h4 : ∀ n ∈ F, U.nfkc n = n) (h5 : "_cls" ∉ F) (h6 : (d.getD []).length ≤ F.length) :
    ∃ T, namedtuple U tn (.list N) r d = .ok T ∧ ClassIs T tn F (d.getD []) := by
  have e : namedtuple U tn (.list N) r d = namedtuple U tn (.list N) r (some (d.getD [])) := by cases d <;> rfl
  rw [e]
  refine ⟨_, namedtuple_ok (fn := .list N) hF ((checkNames_iff U _).2 h1) ((checkSeen_iff r [] F).2 ⟨h2, h3, by simp⟩) h6 (compile_ok h4 (fun n hn => (h1 n (by simp [hn])).2) h3 h5), rfl, rfl, rfl, rfl, defaults_are F _ h3 h6⟩

theorem names_err (U : UniId) (n : String) (post : List String) : ∀ pre : List String, (∀ m ∈ pre, Good U m) →
    (U.isidentifier n = false → checkNames U (pre ++ n :: post) = .error (valueErr "Type names and field names must be valid identifiers: " n)) ∧
    (U.isidentifier n = true → iskeyword n = true → checkNames U (pre ++ n :: post) = .error (valueErr "Type names and field names cannot be a keyword: " n))
  | [], _ => ⟨fun h => by simp [checkNames, h, valueErr], fun h h2 => by simp [checkNames, h, h2, valueErr]⟩
  | a :: pre, h => by
    have ih := names_err U n post pre fun m hm => h m (by simp [hm])
    have ha := h a (by simp)
    rw [List.cons_append, checkNames, ha.1, ha.2]; simpa using ih
theorem seen_err (n : String) (post : List String) : ∀ (pre seen : List String), (∀ m ∈ pre, startsUnderscore m = false) → pre.Nodup → (∀ m ∈ pre, m ∉ seen) →
    (startsUnderscore n = true → checkSeen false seen (pre ++ n :: post) = .error (valueErr "Field names cannot start with an underscore: " n)) ∧
    (startsUnderscore n = false → (n ∈ pre ∨ n ∈ seen) → checkSeen false seen (pre ++ n :: post) = .error (valueErr "Encountered duplicate field name: " n))
  | [], seen, _, _, _ => ⟨fun h => by simp [checkSeen, h, valueErr], fun h h2 => by
      have : n ∈ seen := by simpa using h2
      simp [checkSeen, h, this, valueErr]⟩
  | a :: pre, seen, h, hn, hs => by
    obtain ⟨n1, n2⟩ := List.nodup_cons.1 hn
    have ih := seen_err n post pre (a :: seen) (fun m hm => h m (by simp [hm])) n2 (fun m hm hc => by
      rcases List.mem_cons.1 hc with rfl | hc
      · exact n1 hm
      · exact hs m (by simp [hm]) hc)
    have ha := h a (by simp)
    have h3 : a ∉ seen := hs a (by simp)
    rw [List.cons_append, checkSeen, ha]
    simp only [Bool.false_and, Bool.false_eq_true, if_false, List.contains_iff_mem, h3]
    refine ⟨ih.1, fun h1 h2 => ih.2 h1 ?_⟩
    rcases h2 with h2 | h2
    · rcases List.mem_cons.1 h2 with rfl | h2
      · exact .inr (by simp)
      · exact .inl h2
    · exact .inr (by simp [h2])

theorem first_err {U : UniId} {tn : String} {N : List String} {r : Bool} {d : Option (List ν)} {e : PyExc} (h : checkNames U (tn :: if r then renameLoop U [] 0 N else N) = .error e) : namedtuple U tn (.list N) r d = .error e := by
  unfold namedtuple
  dsimp only [bind, Except.bind, fieldList]
  rw [h]
theorem second_err {U : UniId} {tn : String} {N : List String} {r : Bool} {d : Option (List ν)} {e : PyExc} (h1 : checkNames U (tn :: if r then renameLoop U [] 0 N else N) = .ok ()) (h : checkSeen r [] (if r then renameLoop U [] 0 N else N) = .error e) : namedtuple U tn (.list N) r d = .error e := by
  unfold namedtuple
  dsimp only [bind, Except.bind, fieldList]
  rw [h1]; dsimp only; rw [h]
theorem third_err {U : UniId} {tn : String} {N : List String} {r : Bool} {d : Option (List ν)} (h1 : checkNames U (tn :: if r then renameLoop U [] 0 N else N) = .ok ()) (h2 : checkSeen r [] (if r then renameLoop U [] 0 N else N) = .ok ()) (h : (d.getD []).length > (if r then renameLoop U [] 0 N else N).length) :
    namedtuple U tn (.list N) r d = .error (.typeError "Got more default values than field names") := by
  unfold namedtuple
  dsimp only [bind, Except.bind, fieldList]
  rw [h1]; dsimp only; rw [h2]; dsimp only; rw [if_pos h]; rfl

theorem renamed_good (U : UniId) (N : List String) (hp : ∀ i, U.isidentifier (posName i) = true) : ∀ r ∈ renameLoop U [] 0 N, Good U r := by
  intro r hr
  rcases renameLoop_mem U [] 0 N r hr with ⟨j, _, e⟩ | ⟨_, _, h3⟩
  · rw [e]; exact ⟨hp j, iskeyword_posName j⟩
  · exact ⟨h3.1, h3.2.1⟩

theorem ntLaw_proven : ∀ ν : Type, NtLaw (ν := ν) namedtuple := by
  intro ν
  refine ⟨?_, ?_, ?_⟩
  · intro U tn N d ht hp hf hd
    have hl : (renameLoop U [] 0 N).length = N.length := renameLoop_length ..
    have hg := renamed_good U N fun i => (hp i).1
    obtain ⟨T, h1, h2⟩ := made (U := U) (tn := tn) (N := N) (r := true) (d := d) rfl
      (by intro n hn; rcases List.mem_cons.1 hn with rfl | hn
          · exact ht
          · exact hg n hn) (by intro h; cases h) (renameLoop_nodup ..)
      (by intro r hr
          rcases renameLoop_mem U [] 0 N r hr with ⟨j, _, e⟩ | ⟨h1, _, _⟩
          · rw [e]; exact (hp j).2
          · exact hf r h1)
      (by intro hm
          rcases renameLoop_mem U [] 0 N _ hm with ⟨j, _, e⟩ | ⟨_, _, h3⟩
          · exact cls_ne_posName j e
          · have := h3.2.2; rw [cls_underscore] at this; cases this) (by simp only [if_true, hl]; exact hd)
    refine ⟨T, _, h1, h2, hl, fun i h => ?_⟩
    have := rename_at U N [] 0 i h
    simp only [List.not_mem_nil, false_or, Nat.zero_add] at this
    simp only [if_true]
    exact ⟨fun hb => by unfold Bad at hb; rw [this, if_pos hb], fun hb => by unfold Bad at hb; rw [this, if_neg hb]⟩
  · intro U tn N d h1 h2 h3 h4
    exact made (r := false) rfl h1 (fun _ n hn => (h2 n hn).1) h3 (fun n hn => (h2 n hn).2) (fun hm => by have := (h2 _ hm).1; rw [cls_underscore] at this; cases this) h4
  · intro U tn N d
    refine ⟨fun r h => first_err (by simp [checkNames, h, valueErr]), fun r h h2 => first_err (by simp [checkNames, h, h2, valueErr]), fun ht pre n post hN hpre => ?_, fun hg pre n post hN h1 h2 => ?_, fun hd => ⟨fun h1 h2 h3 => ?_, fun ht hp => ?_⟩⟩
    · have := names_err U n post (tn :: pre) (by intro m hm; rcases List.mem_cons.1 hm with rfl | hm
                                                 · exact ht
                                                 · exact hpre m hm)
      subst hN
      exact ⟨fun h => first_err (this.1 h), fun h h2 => first_err (this.2 h h2)⟩
    · have := seen_err n post pre [] h1 h2 (by simp)
      have hc := (checkNames_iff U _).2 hg
      subst hN
      exact ⟨fun h => second_err hc (this.1 h), fun h h2 => second_err hc (this.2 h (.inl h2))⟩
    · exact third_err ((checkNames_iff U _).2 h1) ((checkSeen_iff false [] N).2 ⟨fun _ => h2, h3, by simp⟩) hd
    · refine third_err ((checkNames_iff U _).2 ?_) ((checkSeen_iff true [] _).2 ⟨by simp, renameLoop_nodup .., by simp⟩) (by simp only [if_true, renameLoop_length]; exact hd)
      intro n hn; rcases List.mem_cons.1 hn with rfl | hn
      · exact ht
      · exact renamed_good U N hp n hn

def NtRow : Prop := ∀ ν : Type, NtLaw (ν := ν) namedtuple
theorem ntRow_proven : NtRow := ntLaw_proven

/-! ### Wrong functions -/
/-- ASCII letters, digits and underscores -/
def UA : UniId := ⟨fun s => (match s.toList with | [] => false | c :: _ => !c.isDigit) && s.toList.all fun c => c.isAlphanum || c == '_', id⟩
/-- renames every field -/
def nt_w1 : Fn Nat := fun U tn fn r d => match fn with | .list N => namedtuple U tn (.list (if r then (List.range N.length).map posName else N)) r d | _ => namedtuple U tn fn r d
/-- gives _field_defaults the defaults in reverse -/
def nt_w2 : Fn Nat := fun U tn fn r d => (namedtuple U tn fn r d).map fun T => { T with fieldDefaults := fieldDefaultsOf T.fields T.defaults.reverse }
/-- gives the defaults to the first fields -/
def nt_w3 : Fn Nat := fun U tn fn r d => (namedtuple U tn fn r d).map fun T => { T with fieldDefaults := T.fields.zip T.defaults }
/-- looks for a duplicate before the underscore -/
def nt_w4 : Fn Nat := fun U tn fn r d => match fn, r with
  | .list N, false => if N.Nodup then namedtuple U tn fn r d else .error (.valueError "Encountered duplicate field name: ")
  | _, _ => namedtuple U tn fn r d
def fieldsOf (r : Py (NT Nat)) : List String × List (String × Nat) := match r with | .ok T => (T.fields, T.fieldDefaults) | .error _ => ([], [])
theorem nt_w1_no : ¬NtLaw nt_w1 := by
  intro h
  obtain ⟨T, F, h1, h2, h3, h4⟩ := h.1 { UA with isidentifier := fun s => s == "a" || s == "T" || startsUnderscore s } "T" ["a"] none (by unfold Good; decide +kernel) (fun i => ⟨by simp [startsUnderscore_posName], rfl⟩) (by intro n _; rfl) (by decide)
  have h5 := (h4 0 (by decide)).2 (by unfold Bad; decide +kernel)
  rw [← h2.2.1] at h5
  have : fieldsOf (nt_w1 { UA with isidentifier := fun s => s == "a" || s == "T" || startsUnderscore s } "T" (.list ["a"]) true none) = (T.fields, T.fieldDefaults) := by rw [h1]; rfl
  have h6 := congrArg (fun x => x.1[0]?) this
  dsimp only at h6
  rw [h5] at h6
  exact absurd h6 (by decide +kernel)
theorem plain_no (f : Fn Nat) (hf : (fieldsOf (f UA "T" (.list ["a", "b", "c"]) false (some [1, 2]))).2[0]? ≠ some ("b", 1)) : ¬NtLaw f := by
  intro h
  obtain ⟨T, h1, h2⟩ := h.2.1 UA "T" ["a", "b", "c"] (some [1, 2]) (by unfold Good; decide +kernel) (by intro n hn; exact ⟨by revert n; decide +kernel, rfl⟩) (by decide) (by decide)
  obtain ⟨n, h3, h4⟩ := h2.2.2.2.2.2 0 (by decide)
  have h5 : n = "b" := by have : (["a", "b", "c"] : List String)[3 - 2 + 0]? = some n := h3; injection this with this; exact this.symm
  rw [h1] at hf; subst h5; exact hf h4
theorem nt_w2_no : ¬NtLaw nt_w2 := plain_no _ (by decide +kernel)
theorem nt_w3_no : ¬NtLaw nt_w3 := plain_no _ (by decide +kernel)
theorem nt_w4_no : ¬NtLaw nt_w4 := by
  intro h
  have h1 := ((h.2.2 UA "T" ["_a", "_a"] none).2.2.2.1 (by unfold Good; decide +kernel) [] "_a" ["_a"] rfl (by simp) (by simp)).1 (by decide +kernel)
  have h2 : nt_w4 UA "T" (.list ["_a", "_a"]) false none = .error (.valueError "Encountered duplicate field name: ") := rfl
  rw [h2] at h1; injection h1 with h1; injection h1 with h1; exact absurd h1 (by decide +kernel)
end PyLean.CoreLibs.ValMod.Nt
