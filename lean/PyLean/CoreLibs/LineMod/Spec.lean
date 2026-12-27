import PyLean.CoreLibs.LineMod.Model
import PyLean.CoreLibs.GettextMod.Spec
import PyLean.CoreLibs.GettextMod.LocaleRows

/-! The exact outcomes of the functions of `Model.lean`. `Then`: an exception is the outcome, else go on; `TryIs`: the classes that are caught, then else. -/

namespace PyLean.CoreLibs.LineMod

open PyLean PyLean.CoreLibs.CBisect
open PyLean.CoreLibs.GettextMod (Str cs tryElse TryIs try_iff bool_iff prop_iff option_iff)
open PyLean.CoreLibs.GettextMod.Mo (put)
open PyLean.CoreLibs.GettextMod.Locale (close_iff)
open PyLean.CoreLibs.Functools.Eff (EM Then raise bind_run)

section
variable {ω V T F C : Type} (O : Ops ω V T F C)

/-- One of the classes. -/
def Caught (cl : List String) (e : PyExc) : Prop := ∃ c ∈ cl, O.isA e c = true
/-- `H` after an exception of one of the classes, `K` after a value; another exception is the outcome. -/
def Try {α β : Type} (m : Py α × Mod ω V T) (cl : List String) (r : Py β × Mod ω V T) (H : Mod ω V T → Prop) (K : α → Mod ω V T → Prop) : Prop :=
  (∀ e s, m = (.error e, s) → (Caught O cl e → H s) ∧ (¬ Caught O cl e → r = (.error e, s))) ∧ ∀ a s, m = (.ok a, s) → K a s
theorem caught_iff (cl : List String) (e : PyExc) : Caught O cl e ↔ any O cl e = true := by unfold Caught any; exact List.any_eq_true.symm
theorem try_of {α β : Type} {m : EM (Mod ω V T) α} {cl : List String} {h : EM (Mod ω V T) β} {k : α → EM (Mod ω V T) β} {s : Mod ω V T} {r : Py β × Mod ω V T}
    {H : Mod ω V T → Prop} {K : α → Mod ω V T → Prop} (hH : ∀ s, H s ↔ r = h s) (hK : ∀ a s, K a s ↔ r = k a s) :
    Try O (m s) cl r H K ↔ r = tryElse m (any O cl) h k s := by
  rw [← try_iff hH hK]
  unfold Try TryIs
  simp only [caught_iff, Bool.not_eq_true]

/-! ### The loader -/

def Between (f : Str) : Prop := f.head? = some 60 ∧ f.getLast? = some 62
instance (f : Str) : Decidable (Between f) := inferInstanceAs (Decidable (_ ∧ _))
/-- Neither empty nor `<...>`, unless it is `<frozen ...>`. -/
theorem unavailable_iff (f : Str) : unavailable f = true ↔ f = [] ∨ (Between f ∧ ¬ cs "<frozen " <+: f) := by
  unfold unavailable Between
  have : (cs "<frozen ").isPrefixOf f = decide (cs "<frozen " <+: f) := by rw [Bool.eq_iff_iff]; simp
  rw [this]
  simp [and_assoc]
/-- The value in a dict, None if there is none. -/
def At (d : List (String × V)) (n : String) (v : V) : Prop := v = (d.lookup n).getD O.none
/-- The loader of a dict. None if there is neither a loader nor `__spec__`. For the spec None and the name '__main__' the loader. Else the loader of the
spec; but if there is none, or another one than a loader that there is, a warning, and the loader. -/
def BlessIs (d : List (String × V)) (s : Mod ω V T) (r : Py V × Mod ω V T) : Prop :=
  ∃ loader spec name, At O d "__loader__" loader ∧ At O d "__spec__" spec ∧ At O d "__name__" name ∧
  ((O.isNone loader = true ∧ d.lookup "__spec__" = none) → r = (.ok O.none, s)) ∧
  (¬ (O.isNone loader = true ∧ d.lookup "__spec__" = none) → ∃ m, (O.isNone spec = true → m = O.isMain name s) ∧ (O.isNone spec = false → m = (.ok false, s)) ∧
    Then m r fun main s => (main = true → r = (.ok loader, s)) ∧ (main = false → Then (O.attr spec "loader" s) r fun own s =>
      (O.isNone own = true → Then (O.warn "Module globals is missing a __spec__.loader" s) r fun _ s => r = (.ok loader, s)) ∧
      (O.isNone own = false → ∃ m, (O.isNone loader = true → m = (.ok false, s)) ∧ (O.isNone loader = false → m = O.differ loader own s) ∧
        Then m r fun d s => (d = true → Then (O.warn "Module globals; __loader__ != __spec__.loader" s) r fun _ s => r = (.ok loader, s)) ∧
          (d = false → r = (.ok own, s)))))
theorem ite_val {A : Type} {b : Bool} {x y : A} {Q : A → Prop} : (∃ n, (b = true → n = x) ∧ (b = false → n = y) ∧ Q n) ↔ Q (if b then x else y) := by
  cases b <;> simp
theorem ite_run {σ β : Type} (b : Bool) (x y : EM σ β) (s : σ) : (if b then x s else y s) = (if b then x else y) s := by cases b <;> rfl
theorem pop_bind {β : Type} (f : Str) (k : Option (Entry V T) → EM (Mod ω V T) β) (s : Mod ω V T) : (pop f >>= k) s = k (s.cache.lookup f) { s with cache := erase f s.cache } := rfl
theorem get_bind {β : Type} (f : Str) (k : Option (Entry V T) → EM (Mod ω V T) β) (s : Mod ω V T) : (get f >>= k) s = k (s.cache.lookup f) s := rfl
theorem bless_iff (d : List (String × V)) (s : Mod ω V T) (r : Py V × Mod ω V T) : BlessIs O d s r ↔ r = bless O d s := by
  unfold BlessIs At
  simp only [exists_eq_left, exists_and_left, ite_val]
  unfold bless
  dsimp only
  by_cases c : O.isNone ((d.lookup "__loader__").getD O.none) = true ∧ d.lookup "__spec__" = none
  · have c' : (O.isNone ((d.lookup "__loader__").getD O.none) && (d.lookup "__spec__").isNone) = true := by simp [c.1, c.2]
    rw [ite_eq_left c']
    exact ⟨fun h => h.1 c, fun h => ⟨fun _ => h, fun n => absurd c n⟩⟩
  · have c' : ¬ (O.isNone ((d.lookup "__loader__").getD O.none) && (d.lookup "__spec__").isNone) = true := by simpa using c
    rw [ite_eq_right c']
    refine (⟨fun h => h.2 c, fun h => ⟨fun n => absurd n c, fun _ => h⟩⟩ : _ ↔ _).trans ?_
    have e1 := ite_run (O.isNone ((d.lookup "__spec__").getD O.none)) (O.isMain ((d.lookup "__name__").getD O.none)) (pure false) s
    have e1' : (if O.isNone ((d.lookup "__spec__").getD O.none) then O.isMain ((d.lookup "__name__").getD O.none) s else (.ok false, s)) = _ := e1
    rw [e1']
    refine then_iff fun main s => bool_iff Iff.rfl (then_iff fun own s => bool_iff (then_iff fun _ _ => Iff.rfl) ?_)
    have e2 : (if O.isNone ((d.lookup "__loader__").getD O.none) then (.ok false, s) else O.differ ((d.lookup "__loader__").getD O.none) own s) = _ :=
      ite_run (O.isNone ((d.lookup "__loader__").getD O.none)) (pure false) (O.differ ((d.lookup "__loader__").getD O.none) own) s
    rw [e2]
    exact then_iff fun d s => bool_iff (then_iff fun _ _ => Iff.rfl) Iff.rfl
/-- `get_source` of the loader, and the name: None for a name of a file that is empty or `<...>`, for no globals and for a dict without `__name__`; the name
of the spec if it is true, else `__name__`; None if one of name, loader and get_source is None. -/
def MakeLazyIs (f : Str) (g : Globals V) (s : Mod ω V T) (r : Py (Option (V × V)) × Mod ω V T) : Prop :=
  (f = [] ∨ Between f → r = (.ok none, s)) ∧
  (¬ (f = [] ∨ Between f) →
    (g = .none → r = (.ok none, s)) ∧
    (∀ t, g = .other t → r = (.error (.typeError ("module_globals must be a dict, not " ++ t)), s)) ∧
    ∀ d, g = .dict d → (d.lookup "__name__" = none → r = (.ok none, s)) ∧
      ∀ own, d.lookup "__name__" = some own → ∃ spec, At O d "__spec__" spec ∧ Then (O.attr spec "name" s) r fun name s =>
        Then (O.truth name s) r fun b s => ∃ n, (b = true → n = name) ∧ (b = false → n = own) ∧
          (O.isNone n = true → r = (.ok none, s)) ∧
          (O.isNone n = false → ∃ m, BlessIs O d s m ∧ Then m r fun loader s =>
            (O.isNone loader = true → r = (.ok none, s)) ∧
            (O.isNone loader = false → Then (O.attr loader "get_source" s) r fun src s =>
              (O.isNone src = true → r = (.ok none, s)) ∧ (O.isNone src = false → r = (.ok (some (src, n)), s)))))
theorem makeLazy_iff (f : Str) (g : Globals V) (s : Mod ω V T) (r : Py (Option (V × V)) × Mod ω V T) : MakeLazyIs O f g s r ↔ r = makeLazy O f g s := by
  unfold MakeLazyIs At
  simp only [exists_eq_left, bless_iff, ite_val]
  unfold makeLazy
  refine prop_iff (c := f = [] ∨ Between f) Iff.rfl ?_
  rcases g with _ | t | d
  · exact ⟨fun h => h.1 rfl, fun h => ⟨fun _ => h, nofun, nofun⟩⟩
  · exact ⟨fun h => h.2.1 t rfl, fun h => ⟨nofun, by rintro _ ⟨⟩; exact h, nofun⟩⟩
  · refine (⟨fun h => h.2.2 d rfl, fun h => ⟨nofun, nofun, by rintro _ ⟨⟩; exact h⟩⟩ : _ ↔ _).trans ?_
    refine option_iff Iff.rfl fun own => then_iff fun name s => then_iff fun b s => ?_
    refine bool_iff Iff.rfl (then_iff fun loader s => bool_iff Iff.rfl (then_iff fun src s => bool_iff Iff.rfl Iff.rfl))
/-- True for a lazy entry, False for another; without one the lazy entry, if there is one, is put there. -/
def LazycacheIs (f : Str) (g : Globals V) (s : Mod ω V T) (r : Py Bool × Mod ω V T) : Prop :=
  (∀ a b, s.cache.lookup f = some (.lazy a b) → r = (.ok true, s)) ∧
  (∀ a b c d, s.cache.lookup f = some (.full a b c d) → r = (.ok false, s)) ∧
  (s.cache.lookup f = none → ∃ m, MakeLazyIs O f g s m ∧ Then m r fun t s =>
    (t = none → r = (.ok false, s)) ∧ ∀ p, t = some p → r = (.ok true, { s with cache := put f (.lazy p.1 p.2) s.cache }))
theorem lazycache_iff (f : Str) (g : Globals V) (s : Mod ω V T) (r : Py Bool × Mod ω V T) : LazycacheIs O f g s r ↔ r = lazycache O f g s := by
  unfold LazycacheIs lazycache
  simp only [makeLazy_iff, exists_eq_left]
  rw [get_bind]
  rcases s.cache.lookup f with _ | ⟨a, b⟩ | ⟨a, b, c, d⟩
  · refine (⟨fun h => h.2.2 rfl, fun h => ⟨nofun, nofun, fun _ => h⟩⟩ : _ ↔ _).trans (then_iff fun t s => ?_)
    rcases t with _ | ⟨a, b⟩
    · exact ⟨fun h => h.1 rfl, fun h => ⟨fun _ => h, nofun⟩⟩
    · exact ⟨fun h => h.2 (a, b) rfl, fun h => ⟨nofun, by rintro _ ⟨⟩; exact h⟩⟩
  · exact ⟨fun h => h.1 a b rfl, fun h => ⟨by rintro _ _ _; exact h, nofun, nofun⟩⟩
  · exact ⟨fun h => h.2.1 a b c d rfl, fun h => ⟨nofun, by rintro _ _ _ _ _; exact h, nofun⟩⟩

/-! ### The archive -/

/-- From parent to parent: None at the root; the first get_data whose data are read decides: they are decoded, or None. -/
def ClimbIs (name : V) : Nat → V → Mod ω V T → Py (Option Str) × Mod ω V T → Prop
  | 0, _, s, r => r = (.error .modelFuel, s)
  | n + 1, path, s, r => Then (O.dirname path s) r fun parent s => Then (O.isRoot parent path s) r fun root s =>
      (root = true → r = (.ok none, s)) ∧
      (root = false → Then (O.getData parent s) r fun g s =>
        (O.isNone g = true → ClimbIs name n parent s r) ∧
        (O.isNone g = false → Try O (O.data g name s) ["ImportError", "OSError"] r (fun s => ClimbIs name n parent s r) fun data s =>
          Try O (O.decode data s) ["UnicodeDecodeError", "SyntaxError"] r (fun s => r = (.ok none, s)) fun t s => r = (.ok (some t), s)))
theorem climb_iff (name : V) : ∀ (n : Nat) (path : V) (s : Mod ω V T) (r : Py (Option Str) × Mod ω V T), ClimbIs O name n path s r ↔ r = climb O name n path s
  | 0, _, _, _ => Iff.rfl
  | n + 1, path, s, r => by
    unfold ClimbIs
    exact then_iff fun parent s => then_iff fun root s => bool_iff Iff.rfl (then_iff fun g s => bool_iff (climb_iff name n parent s r)
      (try_of O (fun s => climb_iff name n parent s r) fun data s => try_of O (fun _ => Iff.rfl) fun _ _ => Iff.rfl))
def ArchiveIs (n : Nat) (name : V) (s : Mod ω V T) (r : Py (Option Str) × Mod ω V T) : Prop :=
  Then (O.importers s) r fun b s => (b = true → ClimbIs O name n name s r) ∧ (b = false → r = (.ok none, s))
theorem archive_iff (n : Nat) (name : V) (s : Mod ω V T) (r : Py (Option Str) × Mod ω V T) : ArchiveIs O n name s r ↔ r = archive O n name s :=
  then_iff fun _ _ => bool_iff (climb_iff O _ _ _ _ _) Iff.rfl

/-! ### `updatecache` -/

/-- The lines of a file with a newline at the end: one of an empty file. -/
def EndedIs (l l' : List Str) : Prop :=
  (l = [] → l' = [[10]]) ∧ ∀ a x, l = a ++ [x] → (x.getLast? = some 10 → l' = l) ∧ (x.getLast? ≠ some 10 → l' = a ++ [x ++ [10]])
theorem ended_iff (l l' : List Str) : EndedIs l l' ↔ l' = ended l := by
  unfold EndedIs ended
  rcases List.eq_nil_or_concat l with rfl | ⟨a, x, rfl⟩
  · exact ⟨fun h => h.1 rfl, fun h => ⟨fun _ => h, fun a x e => absurd e (by simp)⟩⟩
  · simp only [List.concat_eq_append, List.getLast?_append, List.getLast?_singleton, Option.some_or, List.dropLast_concat]
    refine (⟨fun h => h.2 a x rfl, fun h => ⟨fun e => absurd e (by simp), fun b y e => ?_⟩⟩ : _ ↔ _).trans ?_
    · by_cases c : x.getLast? = some 10 <;> simp [c]
    · have h1 := (List.append_inj' e rfl).1
      have h2 := List.singleton_inj.1 (List.append_inj' e rfl).2
      subst h1 h2; exact h
/-- The file is opened, read and closed, the exception of the closing being the outcome of all; an OSError, UnicodeDecodeError or SyntaxError gives no
lines and no entry. Else the entry has size and time from `st`. -/
def ReadFileIs (f : Str) (name : V) (st : Int × T) (s : Mod ω V T) (r : Py (List Str) × Mod ω V T) : Prop :=
  ∃ m, (Then (O.open_ name s) m fun fp s => ∃ b, b = O.readlines fp s ∧ Then (O.close fp b.2) m fun _ s => m = (b.1, s)) ∧
    Try O m ["OSError", "UnicodeDecodeError", "SyntaxError"] r (fun s => r = (.ok [], s)) fun l s => ∃ l', EndedIs l l' ∧
      r = (.ok l', { s with cache := put f (.full st.1 (some st.2) l' name) s.cache })
theorem readFile_iff (f : Str) (name : V) (st : Int × T) (s : Mod ω V T) (r : Py (List Str) × Mod ω V T) : ReadFileIs O f name st s r ↔ r = readFile O f name st s := by
  unfold ReadFileIs
  simp only [ended_iff, exists_eq_left]
  have h : ∀ m : Py (List Str) × Mod ω V T, (Then (O.open_ name s) m fun fp s => Then (O.close fp (O.readlines fp s).2) m fun _ t => m = ((O.readlines fp s).1, t)) ↔
      m = (do let fp ← O.open_ name; withFile O fp (O.readlines fp) : EM (Mod ω V T) (List Str)) s := fun m =>
    then_iff fun fp s => close_iff.trans (by unfold withFile; dsimp only; rcases O.close fp (O.readlines fp s).2 with ⟨_ | _, _⟩ <;> exact Iff.rfl)
  simp only [h, exists_eq_left]
  exact try_of O (fun _ => Iff.rfl) fun _ _ => Iff.rfl
/-- For each directory in turn: skipped if the join gives a TypeError or AttributeError, or os.stat of it an OSError or ValueError. -/
def SearchIs (f : Str) : List V → Mod ω V T → Py (Option (V × Int × T)) × Mod ω V T → Prop
  | [], s, r => r = (.ok none, s)
  | dir :: l, s, r => Try O (O.join dir f s) ["TypeError", "AttributeError"] r (fun s => SearchIs f l s r) fun name s =>
      Try O (O.stat name s) ["OSError", "ValueError"] r (fun s => SearchIs f l s r) fun st s => r = (.ok (some (name, st)), s)
theorem search_iff (f : Str) : ∀ (l : List V) (s : Mod ω V T) (r : Py (Option (V × Int × T)) × Mod ω V T), SearchIs O f l s r ↔ r = search O f l s
  | [], _, _ => Iff.rfl
  | dir :: l, s, r => try_of O (fun s => search_iff f l s r) fun _ _ => try_of O (fun s => search_iff f l s r) fun _ _ => Iff.rfl
/-- The text of a loader or an archive: its lines, each with a newline, no time. -/
def KeepIs (f : Str) (name : V) (data : Str) (s : Mod ω V T) (r : Py (List Str) × Mod ω V T) : Prop :=
  ∃ l, l = (O.splitlines data).map (· ++ [10]) ∧ r = (.ok l, { s with cache := put f (.full data.length none l name) s.cache })
theorem keep_iff (f : Str) (name : V) (data : Str) (s : Mod ω V T) (r : Py (List Str) × Mod ω V T) : KeepIs O f name data s r ↔ r = keep O f name data s := by
  unfold KeepIs; simp only [exists_eq_left]; exact Iff.rfl
def ElsewhereIs (n : Nat) (f : Str) (name : V) (s : Mod ω V T) (r : Py (List Str) × Mod ω V T) : Prop :=
  ∃ m, ArchiveIs O n name s m ∧ Try O m ["ImportError"] r (fun s => r = (.ok [], s)) fun data s =>
    (∀ t, data = some t → KeepIs O f name t s r) ∧
    (data = none → Then (O.isabs f s) r fun abs s => (abs = true → r = (.ok [], s)) ∧
      (abs = false → Then (O.sysPath s) r fun dirs s => ∃ m, SearchIs O f dirs s m ∧ Then m r fun found s =>
        (found = none → r = (.ok [], s)) ∧ ∀ p, found = some p → ReadFileIs O f p.1 p.2 s r))
theorem elsewhere_iff (n : Nat) (f : Str) (name : V) (s : Mod ω V T) (r : Py (List Str) × Mod ω V T) : ElsewhereIs O n f name s r ↔ r = elsewhere O n f name s := by
  unfold ElsewhereIs
  simp only [archive_iff, keep_iff, search_iff, readFile_iff, exists_eq_left]
  refine try_of O (fun _ => Iff.rfl) fun data s => ?_
  rcases data with _ | t
  · refine (⟨fun h => h.2 rfl, fun h => ⟨nofun, fun _ => h⟩⟩ : _ ↔ _).trans (then_iff fun abs s => bool_iff Iff.rfl (then_iff fun dirs s => then_iff fun found s => ?_))
    rcases found with _ | p
    · exact ⟨fun h => h.1 rfl, fun h => ⟨fun _ => h, nofun⟩⟩
    · exact ⟨fun h => h.2 p rfl, fun h => ⟨nofun, by rintro _ ⟨⟩; exact h⟩⟩
  · exact ⟨fun h => h.1 t rfl, fun h => ⟨by rintro _ ⟨⟩; exact h, nofun⟩⟩
/-- The lazy entry of the cache, else a new one. If its loader gives a text, that; if it gives None, no lines; without an entry, or after an ImportError or
OSError of the loader, the archive and sys.path. -/
def FallbackIs (n : Nat) (f : Str) (g : Globals V) (entry : Option (Entry V T)) (name : V) (s : Mod ω V T) (r : Py (List Str) × Mod ω V T) : Prop :=
  ∃ m, (∀ a b, entry = some (.lazy a b) → m = (.ok (some (a, b)), s)) ∧ ((∀ a b, entry ≠ some (.lazy a b)) → MakeLazyIs O f g s m) ∧ Then m r fun thunk s =>
    (thunk = none → ElsewhereIs O n f name s r) ∧
    ∀ p, thunk = some p → Try O (O.source p.1 p.2 s) ["ImportError", "OSError"] r (fun s => ElsewhereIs O n f name s r) fun data s =>
      (data = none → r = (.ok [], s)) ∧ ∀ t, data = some t → KeepIs O f name t s r
theorem fallback_iff (n : Nat) (f : Str) (g : Globals V) (entry : Option (Entry V T)) (name : V) (s : Mod ω V T) (r : Py (List Str) × Mod ω V T) :
    FallbackIs O n f g entry name s r ↔ r = fallback O n f g entry name s := by
  unfold FallbackIs
  simp only [makeLazy_iff, elsewhere_iff, keep_iff]
  have h : ∀ m : Py (Option (V × V)) × Mod ω V T, ((∀ a b, entry = some (.lazy a b) → m = (.ok (some (a, b)), s)) ∧
      ((∀ a b, entry ≠ some (.lazy a b)) → m = makeLazy O f g s)) ↔
      m = (match entry with | some (.lazy a b) => pure (some (a, b)) | _ => makeLazy O f g : EM (Mod ω V T) (Option (V × V))) s := by
    intro m
    rcases entry with _ | ⟨a, b⟩ | ⟨a, b, c, d⟩
    · exact ⟨fun h => h.2 nofun, fun h => ⟨nofun, fun _ => h⟩⟩
    · exact ⟨fun h => h.1 a b rfl, fun h => ⟨by rintro _ _ ⟨⟩; exact h, fun h => absurd rfl (h a b)⟩⟩
    · exact ⟨fun h => h.2 nofun, fun h => ⟨nofun, fun _ => h⟩⟩
  simp only [← and_assoc, h, exists_eq_left]
  refine then_iff fun thunk s => ?_
  rcases thunk with _ | ⟨a, b⟩
  · exact ⟨fun h => h.1 rfl, fun h => ⟨fun _ => h, nofun⟩⟩
  · refine (⟨fun h => h.2 (a, b) rfl, fun h => ⟨nofun, by rintro _ ⟨⟩; exact h⟩⟩ : _ ↔ _).trans (try_of O (fun s => Iff.rfl) fun data s => ?_)
    rcases data with _ | t
    · exact ⟨fun h => h.1 rfl, fun h => ⟨fun _ => h, nofun⟩⟩
    · exact ⟨fun h => h.2 t rfl, fun h => ⟨nofun, by rintro _ ⟨⟩; exact h⟩⟩
/-- The name of the file: itself, but for `<frozen ...>` the `__file__` of the globals, if there is one that is not None. -/
def RealNameIs (f : Str) (g : Globals V) (s : Mod ω V T) (r : Py (Option V) × Mod ω V T) : Prop :=
  (cs "<frozen " <+: f → (g = .none → r = (.ok none, s)) ∧ (∀ t, g = .other t → r = (.error (.named "AttributeError" s!"'{t}' object has no attribute 'get'"), s)) ∧
    ∀ d, g = .dict d → ∃ v, At O d "__file__" v ∧ (O.isNone v = true → r = (.ok none, s)) ∧ (O.isNone v = false → r = (.ok (some v), s))) ∧
  (¬ cs "<frozen " <+: f → r = (.ok (some (O.str f)), s))
theorem realName_iff (f : Str) (g : Globals V) (s : Mod ω V T) (r : Py (Option V) × Mod ω V T) :
    RealNameIs O f g s r ↔ r = realName O f g s := by
  unfold RealNameIs realName At
  simp only [← List.isPrefixOf_iff_prefix, exists_eq_left]
  refine prop_iff ?_ Iff.rfl
  rcases g with _ | t | d
  · exact ⟨fun h => h.1 rfl, fun h => ⟨fun _ => h, nofun, nofun⟩⟩
  · exact ⟨fun h => h.2.1 t rfl, fun h => ⟨nofun, by rintro _ ⟨⟩; exact h, nofun⟩⟩
  · refine (⟨fun h => h.2.2 d rfl, fun h => ⟨nofun, nofun, by rintro _ ⟨⟩; exact h⟩⟩ : _ ↔ _).trans ?_
    show _ ↔ r = (.ok (match d.lookup "__file__" with | some v => if O.isNone v then none else some v | none => none), s)
    rcases d.lookup "__file__" with _ | v
    · simp [O.none_is]
    · cases c : O.isNone v <;> simp [c]
/-- The entry is taken out of the cache first. No lines for a name without a source. os.stat of the file: with it the file is read; an OSError leads to the
loader, the archive and sys.path; a ValueError gives no lines. -/
def UpdateIs (n : Nat) (f : Str) (g : Globals V) (s : Mod ω V T) (r : Py (List Str) × Mod ω V T) : Prop :=
  ∃ entry s', entry = s.cache.lookup f ∧ s' = { s with cache := erase f s.cache } ∧
  ((f = [] ∨ (Between f ∧ ¬ cs "<frozen " <+: f)) → r = (.ok [], s')) ∧
  (¬ (f = [] ∨ (Between f ∧ ¬ cs "<frozen " <+: f)) → ∃ m, RealNameIs O f g s' m ∧ Then m r fun name s =>
    (name = none → r = (.ok [], s)) ∧ ∀ v, name = some v →
      (∀ st s', O.stat v s = (.ok st, s') → ReadFileIs O f v st s' r) ∧
      ∀ e s', O.stat v s = (.error e, s') → (O.isA e "OSError" = true → FallbackIs O n f g entry v s' r) ∧
        (O.isA e "OSError" = false → (O.isA e "ValueError" = true → r = (.ok [], s')) ∧ (O.isA e "ValueError" = false → r = (.error e, s'))))
theorem update_iff (n : Nat) (f : Str) (g : Globals V) (s : Mod ω V T) (r : Py (List Str) × Mod ω V T) :
    UpdateIs O n f g s r ↔ r = updatecache O n f g s := by
  unfold UpdateIs
  simp only [exists_eq_left, exists_and_left, realName_iff O, readFile_iff, fallback_iff, ← unavailable_iff]
  unfold updatecache
  rw [pop_bind]
  refine prop_iff (c := unavailable f = true) Iff.rfl (then_iff fun name s => ?_)
  rcases name with _ | v
  · exact ⟨fun h => h.1 rfl, fun h => ⟨fun _ => h, nofun⟩⟩
  · refine (⟨fun h => h.2 v rfl, fun h => ⟨nofun, by rintro _ ⟨⟩; exact h⟩⟩ : _ ↔ _).trans ?_
    dsimp only
    rcases O.stat v s with ⟨e | st, t⟩
    · refine (⟨fun h => h.2 e t rfl, fun h => ⟨nofun, by rintro _ _ ⟨⟩; exact h⟩⟩ : _ ↔ _).trans ?_
      dsimp only
      cases O.isA e "OSError" <;> cases O.isA e "ValueError" <;> simp
    · exact ⟨fun h => h.1 st t rfl, fun h => ⟨by rintro _ _ ⟨⟩; exact h, nofun⟩⟩

/-! ### The lines -/

/-- The lines of a full entry, without a call. Else updatecache; a MemoryError of it clears the cache and gives no lines. -/
def GetlinesIs (n : Nat) (f : Str) (g : Globals V) (s : Mod ω V T) (r : Py (List Str) × Mod ω V T) : Prop :=
  (∀ a b l c, s.cache.lookup f = some (.full a b l c) → r = (.ok l, s)) ∧
  ((∀ a b l c, s.cache.lookup f ≠ some (.full a b l c)) → ∃ m, UpdateIs O n f g s m ∧
    Try O m ["MemoryError"] r (fun s => r = (.ok [], { s with cache := [] })) fun l s => r = (.ok l, s))
theorem getlines_iff (n : Nat) (f : Str) (g : Globals V) (s : Mod ω V T) (r : Py (List Str) × Mod ω V T) :
    GetlinesIs O n f g s r ↔ r = getlines O n f g s := by
  unfold GetlinesIs getlines
  simp only [update_iff O, exists_eq_left]
  rw [get_bind]
  have h : Try O (updatecache O n f g s) ["MemoryError"] r (fun s => r = (.ok [], { s with cache := [] })) (fun l s => r = (.ok l, s)) ↔
      r = tryElse (updatecache O n f g) (any O ["MemoryError"]) (do clearcache; pure []) pure s := try_of O (fun _ => Iff.rfl) fun _ _ => Iff.rfl
  rcases s.cache.lookup f with _ | ⟨a, b⟩ | ⟨a, b, c, d⟩
  · exact (⟨fun h => h.2 nofun, fun h => ⟨nofun, fun _ => h⟩⟩ : _ ↔ _).trans h
  · exact (⟨fun h => h.2 nofun, fun h => ⟨nofun, fun _ => h⟩⟩ : _ ↔ _).trans h
  · exact ⟨fun h => h.1 a b c d rfl, fun h => ⟨by rintro _ _ _ _ ⟨⟩; exact h, fun n => absurd rfl (n a b c d)⟩⟩
/-- Line `lineno`, counted from 1; '' if there is none. -/
def PickIs (l : List Str) (lineno : Int) (x : Str) : Prop := (∀ i : Nat, lineno = i + 1 → ∀ y, l[i]? = some y → x = y) ∧ ((¬ ∃ i : Nat, lineno = i + 1 ∧ i < l.length) → x = [])
theorem pick_iff (l : List Str) (lineno : Int) (x : Str) : PickIs l lineno x ↔ x = pick l lineno := by
  unfold PickIs pick
  by_cases c : 1 ≤ lineno ∧ lineno ≤ l.length
  · rw [ite_eq_left c]
    obtain ⟨i, rfl⟩ : ∃ i : Nat, lineno = i + 1 := ⟨(lineno - 1).toNat, by omega⟩
    have hi : i < l.length := by omega
    have e : ((i : Int) + 1 - 1).toNat = i := by omega
    rw [e, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    refine ⟨fun h => h.1 i rfl _ (List.getElem?_eq_getElem hi), fun h => ⟨fun j hj y hy => ?_, fun n => absurd ⟨i, rfl, hi⟩ n⟩⟩
    have : j = i := by omega
    subst this; rw [List.getElem?_eq_getElem hi] at hy; cases hy; exact h
  · rw [ite_eq_right c]
    refine ⟨fun h => h.2 fun ⟨i, h1, h2⟩ => c (by omega), fun h => ⟨fun i hi y hy => ?_, fun _ => h⟩⟩
    have := (List.getElem?_eq_some_iff.1 hy).1
    exact absurd (by omega) c
def GetlineIs (n : Nat) (f : Str) (lineno : Int) (g : Globals V) (s : Mod ω V T) (r : Py Str × Mod ω V T) : Prop :=
  ∃ m, GetlinesIs O n f g s m ∧ Then m r fun l s => ∃ x, PickIs l lineno x ∧ r = (.ok x, s)
theorem getline_iff (n : Nat) (f : Str) (lineno : Int) (g : Globals V) (s : Mod ω V T) (r : Py Str × Mod ω V T) :
    GetlineIs O n f lineno g s r ↔ r = getline O n f lineno g s := by
  unfold GetlineIs
  simp only [getlines_iff O, pick_iff, exists_eq_left]
  exact then_iff fun _ _ => Iff.rfl

/-! ### `checkcache` -/

/-- Nothing for no entry, a lazy one, and one without a time. Else os.stat of its file: the entry of that name is dropped after an OSError or ValueError, and
if the size or the time is another one. -/
def CheckIs (f : Str) (s : Mod ω V T) (r : Py Unit × Mod ω V T) : Prop :=
  ((∀ size t l name, s.cache.lookup f ≠ some (.full size (some t) l name)) → r = (.ok (), s)) ∧
  ∀ size t l name, s.cache.lookup f = some (.full size (some t) l name) →
    Try O (O.stat name s) ["OSError", "ValueError"] r (fun s => r = (.ok (), { s with cache := erase f s.cache })) fun st s =>
      ((size ≠ st.1 ∨ O.same t st.2 = false) → r = (.ok (), { s with cache := erase f s.cache })) ∧ (¬ (size ≠ st.1 ∨ O.same t st.2 = false) → r = (.ok (), s))
theorem check_iff (f : Str) (s : Mod ω V T) (r : Py Unit × Mod ω V T) : CheckIs O f s r ↔ r = check O f s := by
  unfold CheckIs check
  rw [get_bind]
  rcases s.cache.lookup f with _ | ⟨a, b⟩ | ⟨a, _ | t, c, d⟩
  · exact ⟨fun h => h.1 nofun, fun h => ⟨fun _ => h, nofun⟩⟩
  · exact ⟨fun h => h.1 nofun, fun h => ⟨fun _ => h, nofun⟩⟩
  · exact ⟨fun h => h.1 nofun, fun h => ⟨fun _ => h, nofun⟩⟩
  · exact (⟨fun h => h.2 a t c d rfl, fun h => ⟨fun n => absurd rfl (n a t c d), by rintro _ _ _ _ ⟨⟩; exact h⟩⟩ : _ ↔ _).trans
      (try_of O (fun _ => Iff.rfl) fun _ _ => prop_iff Iff.rfl Iff.rfl)
def CheckAllIs : List Str → Mod ω V T → Py Unit × Mod ω V T → Prop
  | [], s, r => r = (.ok (), s)
  | f :: l, s, r => ∃ m, CheckIs O f s m ∧ Then m r fun _ s => CheckAllIs l s r
theorem checkAll_iff : ∀ (l : List Str) (s : Mod ω V T) (r : Py Unit × Mod ω V T), CheckAllIs O l s r ↔ r = checkAll O l s
  | [], _, _ => Iff.rfl
  | f :: l, s, r => by
    unfold CheckAllIs
    simp only [check_iff, exists_eq_left]
    exact then_iff fun _ _ => checkAll_iff l _ _
/-- That for the name, or, without one, for every name that is in the cache now, in order. -/
def CheckcacheIs (f : Option Str) (s : Mod ω V T) (r : Py Unit × Mod ω V T) : Prop :=
  (f = none → CheckAllIs O (s.cache.map (·.1)) s r) ∧ ∀ x, f = some x → CheckIs O x s r
theorem checkcache_iff (f : Option Str) (s : Mod ω V T) (r : Py Unit × Mod ω V T) : CheckcacheIs O f s r ↔ r = checkcache O f s := by
  unfold CheckcacheIs
  simp only [checkAll_iff, check_iff]
  rcases f with _ | x
  · exact ⟨fun h => h.1 rfl, fun h => ⟨fun _ => h, nofun⟩⟩
  · have e : checkcache O (some x) s = check O x s := by
      show (check O x >>= fun _ => (pure () : EM (Mod ω V T) Unit)) s = _
      rw [bind_run]; rcases check O x s with ⟨_ | _, _⟩ <;> rfl
    rw [e]
    exact ⟨fun h => h.2 x rfl, fun h => ⟨nofun, by rintro _ ⟨⟩; exact h⟩⟩

/-! ### Code objects -/

/-- The lines of the entry for its file name, qualified name and first line; none if there is no full entry. -/
def CodeLinesIs (c : C) (s : Mod ω V T) (r : Py (List Str) × Mod ω V T) : Prop :=
  (∀ a b l d, s.inter.lookup (O.filename c, O.qualname c, O.firstline c) = some (.full a b l d) → r = (.ok l, s)) ∧
  ((∀ a b l d, s.inter.lookup (O.filename c, O.qualname c, O.firstline c) ≠ some (.full a b l d)) → r = (.ok [], s))
theorem codeLines_iff (c : C) (s : Mod ω V T) (r : Py (List Str) × Mod ω V T) : CodeLinesIs O c s r ↔ r = codeLines O c s := by
  unfold CodeLinesIs codeLines key
  rcases s.inter.lookup (O.filename c, O.qualname c, O.firstline c) with _ | ⟨a, b⟩ | ⟨a, b, l, d⟩
  · exact ⟨fun h => h.2 nofun, fun h => ⟨nofun, fun _ => h⟩⟩
  · exact ⟨fun h => h.2 nofun, fun h => ⟨nofun, fun _ => h⟩⟩
  · exact ⟨fun h => h.1 a b l d rfl, fun h => ⟨by rintro _ _ _ _ ⟨⟩; exact h, fun n => absurd rfl (n a b l d)⟩⟩
def CodeLineIs (c : C) (lineno : Int) (s : Mod ω V T) (r : Py Str × Mod ω V T) : Prop :=
  ∃ m, CodeLinesIs O c s m ∧ Then m r fun l s => ∃ x, PickIs l lineno x ∧ r = (.ok x, s)
theorem codeLine_iff (c : C) (lineno : Int) (s : Mod ω V T) (r : Py Str × Mod ω V T) : CodeLineIs O c lineno s r ↔ r = codeLine O c lineno s := by
  unfold CodeLineIs
  simp only [codeLines_iff, pick_iff, exists_eq_left]
  exact then_iff fun _ _ => Iff.rfl
/-- For each code object of the stack, from its end: the code objects among its constants go on the stack, and the entry gets its key. -/
def RegIs (e : Entry V T) : Nat → List C → Mod ω V T → Py Unit × Mod ω V T → Prop
  | _, [], s, r => r = (.ok (), s)
  | 0, _ :: _, s, r => r = (.error .modelFuel, s)
  | n + 1, c :: rest, s, r => ∃ kids, kids = ((O.consts c).filterMap O.code).reverse ∧
      RegIs e n (kids ++ rest) { s with inter := putKey (O.filename c, O.qualname c, O.firstline c) e s.inter } r
theorem reg_iff (e : Entry V T) : ∀ (n : Nat) (l : List C) (s : Mod ω V T) (r : Py Unit × Mod ω V T), RegIs O e n l s r ↔ r = register O e n l s
  | n, [], s, r => by unfold RegIs register; exact Iff.rfl
  | 0, _ :: _, s, r => Iff.rfl
  | n + 1, c :: l, s, r => by
    unfold RegIs
    simp only [exists_eq_left]
    exact reg_iff e n _ _ r
def RegisterIs (n : Nat) (c : C) (text : Str) (name : V) (s : Mod ω V T) (r : Py Unit × Mod ω V T) : Prop :=
  ∃ lines, lines = (O.splitlines text).map (· ++ [10]) ∧ RegIs O (.full text.length none lines name) n [c] s r
theorem registerCode_iff (n : Nat) (c : C) (text : Str) (name : V) (s : Mod ω V T) (r : Py Unit × Mod ω V T) : RegisterIs O n c text name s r ↔ r = registerCode O n c text name s := by
  unfold RegisterIs
  simp only [exists_eq_left]
  exact reg_iff O _ n [c] s r
end
end PyLean.CoreLibs.LineMod
