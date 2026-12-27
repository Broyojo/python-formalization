import PyLean.CoreLibs.LineMod.Spec
import PyLean.CoreLibs.MimeMod.Spec

/-! Laws of the caches that do not follow the code. -/

namespace PyLean.CoreLibs.LineMod

open PyLean PyLean.CoreLibs.CBisect
open PyLean.CoreLibs.GettextMod (Str cs tryElse)
open PyLean.CoreLibs.GettextMod.Mo (put)
open PyLean.CoreLibs.Functools.Eff (EM raise bind_run)

section
variable {ω V T F C : Type} (O : Ops ω V T F C)

/-! ### `getline` does not raise -/

/-- Which exceptions the calls raise: only those that the source names at the place, or a MemoryError; `opens` are those of tokenize.open and of reading. -/
structure Calm (opens : PyExc → Prop) : Prop where
  stat : ∀ v s e s', O.stat v s = (.error e, s') → Caught O ["OSError", "ValueError", "MemoryError"] e
  source : ∀ a b s e s', O.source a b s = (.error e, s') → Caught O ["ImportError", "OSError", "MemoryError"] e
  importers : ∀ s e s', O.importers s = (.error e, s') → Caught O ["MemoryError"] e
  dirname : ∀ v s e s', O.dirname v s = (.error e, s') → Caught O ["MemoryError"] e
  isRoot : ∀ a b s e s', O.isRoot a b s = (.error e, s') → Caught O ["MemoryError"] e
  getData : ∀ v s e s', O.getData v s = (.error e, s') → Caught O ["MemoryError"] e
  data : ∀ a b s e s', O.data a b s = (.error e, s') → Caught O ["ImportError", "OSError", "MemoryError"] e
  decode : ∀ v s e s', O.decode v s = (.error e, s') → Caught O ["UnicodeDecodeError", "SyntaxError", "MemoryError"] e
  isabs : ∀ v s e s', O.isabs v s = (.error e, s') → Caught O ["MemoryError"] e
  sysPath : ∀ s e s', O.sysPath s = (.error e, s') → Caught O ["MemoryError"] e
  join : ∀ a b s e s', O.join a b s = (.error e, s') → Caught O ["TypeError", "AttributeError", "MemoryError"] e
  open_ : ∀ v s e s', O.open_ v s = (.error e, s') → opens e
  readlines : ∀ v s e s', O.readlines v s = (.error e, s') → opens e
  close : ∀ v s e s', O.close v s = (.error e, s') → opens e
  attr : ∀ a b s e s', O.attr a b s = (.error e, s') → Caught O ["MemoryError"] e
  truth : ∀ v s e s', O.truth v s = (.error e, s') → Caught O ["MemoryError"] e
  isMain : ∀ v s e s', O.isMain v s = (.error e, s') → Caught O ["MemoryError"] e
  differ : ∀ a b s e s', O.differ a b s = (.error e, s') → Caught O ["MemoryError"] e
  warn : ∀ t s e s', O.warn t s = (.error e, s') → Caught O ["MemoryError"] e
def Opens (e : PyExc) : Prop := Caught O ["OSError", "UnicodeDecodeError", "SyntaxError", "MemoryError"] e

def Fine (e : PyExc) : Prop := O.isA e "MemoryError" = true ∨ e = .modelFuel
def Soft {α : Type} (m : EM (Mod ω V T) α) : Prop := ∀ s e s', m s = (.error e, s') → Fine O e
theorem soft_pure {α : Type} (a : α) : Soft O (pure a : EM (Mod ω V T) α) := fun _ _ _ h => nomatch congrArg Prod.fst h
theorem soft_of {α : Type} {m : EM (Mod ω V T) α} (h : ∀ s e s', m s = (.error e, s') → Caught O ["MemoryError"] e) : Soft O m := fun s e s' he => by
  obtain ⟨c, hc, h⟩ := h s e s' he
  cases List.mem_singleton.1 hc; exact .inl h
theorem soft_bind {α β : Type} {m : EM (Mod ω V T) α} {k : α → EM (Mod ω V T) β} (h : Soft O m) (hk : ∀ a, Soft O (k a)) : Soft O (m >>= k) := by
  intro s e s' he
  rw [bind_run] at he
  cases hm : m s with
  | mk r t => cases r with
    | error x => rw [hm] at he; cases he; exact h s _ _ hm
    | ok a => rw [hm] at he; exact hk a t e s' he
theorem soft_ite {α : Type} {b : Prop} [Decidable b] {x y : EM (Mod ω V T) α} (hx : Soft O x) (hy : Soft O y) : Soft O (if b then x else y) := by
  by_cases h : b
  · rw [ite_eq_left h]; exact hx
  · rw [ite_eq_right h]; exact hy
theorem soft_try {α β : Type} {m : EM (Mod ω V T) α} {cl : List String} {h : EM (Mod ω V T) β} {k : α → EM (Mod ω V T) β}
    (hm : ∀ s e s', m s = (.error e, s') → Caught O cl e ∨ Fine O e) (hh : Soft O h) (hk : ∀ a, Soft O (k a)) : Soft O (tryElse m (any O cl) h k) := by
  intro s e s' he
  unfold tryElse at he
  cases hs : m s with
  | mk r t =>
    rw [hs] at he
    cases r with
    | ok a => exact hk a t e s' he
    | error x =>
      by_cases c : any O cl x = true
      · exact hh t e s' (by simpa [c] using he)
      · have : (.error x, t) = ((.error e, s') : Py β × Mod ω V T) := by simpa [c] using he
        cases this
        exact ((hm s _ _ hs).resolve_left fun h => c ((caught_iff O cl _).1 h))
theorem split_caught {cl : List String} {e : PyExc} (h : Caught O (cl ++ ["MemoryError"]) e) : Caught O cl e ∨ Fine O e := by
  obtain ⟨c, hc, h⟩ := h
  rcases List.mem_append.1 hc with hc | hc
  · exact .inl ⟨c, hc, h⟩
  · cases List.mem_singleton.1 hc; exact .inr (.inl h)

variable {O}
theorem soft_bless (H : Calm O (Opens O)) (d : List (String × V)) : Soft O (bless O d) := by
  unfold bless
  refine soft_ite O (soft_pure O _) (soft_bind O (soft_ite O (soft_of O (H.isMain _)) (soft_pure O _)) fun _ => soft_ite O (soft_pure O _)
    (soft_bind O (soft_of O (H.attr _ _)) fun _ => soft_ite O (soft_bind O (soft_of O (H.warn _)) fun _ => soft_pure O _)
      (soft_bind O (soft_ite O (soft_pure O _) (soft_of O (H.differ _ _))) fun _ => soft_ite O (soft_bind O (soft_of O (H.warn _)) fun _ => soft_pure O _) (soft_pure O _))))
theorem soft_makeLazy (H : Calm O (Opens O)) (f : Str) (g : Globals V) (hg : ∀ t, g ≠ .other t) : Soft O (makeLazy O f g) := by
  unfold makeLazy
  refine soft_ite O (soft_pure O _) ?_
  rcases g with _ | t | d
  · exact soft_pure O _
  · exact absurd rfl (hg t)
  · dsimp only
    split
    · exact soft_pure O _
    · exact soft_bind O (soft_of O (H.attr _ _)) fun _ => soft_bind O (soft_of O (H.truth _)) fun _ => soft_ite O (soft_pure O _)
        (soft_bind O (soft_bless H d) fun _ => soft_ite O (soft_pure O _) (soft_bind O (soft_of O (H.attr _ _)) fun _ => soft_ite O (soft_pure O _) (soft_pure O _)))
theorem soft_climb (H : Calm O (Opens O)) (name : V) : ∀ n path, Soft O (climb O name n path)
  | 0, _ => fun _ _ _ h => by cases h; exact .inr rfl
  | n + 1, path => by
    unfold climb
    exact soft_bind O (soft_of O (H.dirname _)) fun _ => soft_bind O (soft_of O (H.isRoot _ _)) fun _ => soft_ite O (soft_pure O _)
      (soft_bind O (soft_of O (H.getData _)) fun _ => soft_ite O (soft_climb H name n _)
        (soft_try O (fun s e s' h => split_caught O (H.data _ _ s e s' h)) (soft_climb H name n _) fun _ =>
          soft_try O (fun s e s' h => split_caught O (H.decode _ s e s' h)) (soft_pure O _) fun _ => soft_pure O _))
theorem soft_store (f : Str) (e : Entry V T) : Soft O (store f e) := fun _ _ _ h => nomatch congrArg Prod.fst h
theorem soft_readFile (H : Calm O (Opens O)) (f : Str) (name : V) (st : Int × T) : Soft O (readFile O f name st) := by
  unfold readFile
  refine soft_try O (fun s e s' h => split_caught O (cl := ["OSError", "UnicodeDecodeError", "SyntaxError"]) ?_) (soft_pure O _) fun _ => soft_bind O (soft_store f _) fun _ => soft_pure O _
  rw [bind_run] at h
  cases h1 : O.open_ name s with
  | mk r t =>
    rw [h1] at h
    cases r with
    | error x => cases h; exact H.open_ _ _ _ _ h1
    | ok fp =>
      dsimp only at h
      unfold withFile at h
      dsimp only at h
      cases h2 : O.close fp (O.readlines fp t).2 with
      | mk r u =>
        rw [h2] at h
        cases r with
        | error x => cases h; exact H.close _ _ _ _ h2
        | ok _ =>
          have h0 : (O.readlines fp t).1 = .error e := congrArg Prod.fst (show ((O.readlines fp t).1, u) = _ from h)
          refine H.readlines fp t e (O.readlines fp t).2 ?_
          rw [← h0]
theorem soft_search (H : Calm O (Opens O)) (f : Str) : ∀ l, Soft O (search O f l)
  | [] => soft_pure O _
  | dir :: l => soft_try O (fun s e s' h => split_caught O (H.join _ _ s e s' h)) (soft_search H f l) fun _ =>
      soft_try O (fun s e s' h => split_caught O (H.stat _ s e s' h)) (soft_search H f l) fun _ => soft_pure O _
theorem soft_keep (f : Str) (name : V) (data : Str) : Soft O (keep O f name data) := soft_bind O (soft_store f _) fun _ => soft_pure O _
theorem soft_elsewhere (H : Calm O (Opens O)) (n : Nat) (f : Str) (name : V) : Soft O (elsewhere O n f name) := by
  unfold elsewhere
  refine soft_try O (fun s e s' h => .inr ((soft_bind O (soft_of O H.importers) fun _ => soft_ite O (soft_climb H name n name) (soft_pure O _)) s e s' h)) (soft_pure O _) fun data => ?_
  rcases data with _ | t
  · refine soft_bind O (soft_of O (H.isabs _)) fun _ => soft_ite O (soft_pure O _) (soft_bind O (soft_of O H.sysPath) fun _ => soft_bind O (soft_search H f _) fun r => ?_)
    rcases r with _ | ⟨name, st⟩
    · exact soft_pure O _
    · exact soft_readFile H f name st
  · exact soft_keep f name t
theorem soft_fallback (H : Calm O (Opens O)) (n : Nat) (f : Str) (g : Globals V) (hg : ∀ t, g ≠ .other t) (entry : Option (Entry V T)) (name : V) :
    Soft O (fallback O n f g entry name) := by
  unfold fallback
  refine soft_bind O ?_ fun thunk => ?_
  · split
    · exact soft_pure O _
    · exact soft_makeLazy H f g hg
  · rcases thunk with _ | ⟨a, b⟩
    · exact soft_elsewhere H n f name
    · refine soft_try O (fun s e s' h => split_caught O (H.source _ _ s e s' h)) (soft_elsewhere H n f name) fun data => ?_
      rcases data with _ | t
      · exact soft_pure O _
      · exact soft_keep f name t
theorem soft_update (H : Calm O (Opens O)) (n : Nat) (f : Str) (g : Globals V) (hg : ∀ t, g ≠ .other t) : Soft O (updatecache O n f g) := by
  unfold updatecache
  refine soft_bind O (fun _ _ _ h => nomatch congrArg Prod.fst h) fun entry => soft_ite O (soft_pure O _) (soft_bind O ?_ fun name => ?_)
  · unfold realName
    refine soft_ite O ?_ (soft_pure O _)
    rcases g with _ | t | d
    · exact soft_pure O _
    · exact absurd rfl (hg t)
    · exact soft_pure O _
  · rcases name with _ | v
    · exact soft_pure O _
    · intro s e s' h
      dsimp only at h
      cases hs : O.stat v s with
      | mk r t =>
        rw [hs] at h
        cases r with
        | ok st => exact soft_readFile H f v st t e s' h
        | error x =>
          dsimp only at h
          by_cases c : O.isA x "OSError" = true
          · rw [ite_eq_left c] at h; exact soft_fallback H n f g hg entry v t e s' h
          · rw [ite_eq_right c] at h
            by_cases c' : O.isA x "ValueError" = true
            · rw [ite_eq_left c'] at h; cases h
            · rw [ite_eq_right c'] at h; cases h
              obtain ⟨k, hk, h⟩ := H.stat _ _ _ _ hs
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
              rcases hk with rfl | rfl | rfl
              · exact absurd h c
              · exact absurd h c'
              · exact .inl h
variable (O)
/-- If every call raises only what the source names there, or a MemoryError, getline gives a text: for module_globals None or a dict. -/
def QuietLaw : Prop := ∀ {ω V T F C : Type} (O : Ops ω V T F C) (n : Nat) (f : Str) (lineno : Int) (g : Globals V) (s : Mod ω V T), Calm O (Opens O) → (∀ t, g ≠ .other t) →
  (∃ x s', getline O n f lineno g s = (.ok x, s')) ∨ ∃ s', getline O n f lineno g s = (.error .modelFuel, s')
theorem quietLaw_proven : QuietLaw := by
  intro ω V T F C O n f lineno g s H hg
  have lines : (∃ l s', getlines O n f g s = (.ok l, s')) ∨ ∃ s', getlines O n f g s = (.error .modelFuel, s') := by
    have main : (∃ l s', tryElse (updatecache O n f g) (any O ["MemoryError"]) (do clearcache; pure []) pure s = (.ok l, s')) ∨
        ∃ s', tryElse (updatecache O n f g) (any O ["MemoryError"]) (do clearcache; pure []) pure s = ((.error .modelFuel, s') : Py (List Str) × Mod ω V T) := by
      unfold tryElse
      cases h : updatecache O n f g s with
      | mk r t => cases r with
        | ok l => exact .inl ⟨l, t, rfl⟩
        | error e =>
          dsimp only
          by_cases c : any O ["MemoryError"] e = true
          · rw [ite_eq_left c]; exact .inl ⟨_, _, rfl⟩
          · rw [ite_eq_right c]
            rcases soft_update H n f g hg s e t h with h | rfl
            · exact absurd ((caught_iff O _ _).1 ⟨_, List.mem_singleton.2 rfl, h⟩) c
            · exact .inr ⟨t, rfl⟩
    unfold getlines
    rw [get_bind]
    rcases s.cache.lookup f with _ | ⟨a, b⟩ | ⟨a, b, c, d⟩
    · exact main
    · exact main
    · exact .inl ⟨_, _, rfl⟩
  unfold getline
  rw [bind_run]
  rcases lines with ⟨l, s', h⟩ | ⟨s', h⟩
  · rw [h]; exact .inl ⟨_, _, rfl⟩
  · rw [h]; exact .inr ⟨_, rfl⟩
/-- The docs: "This function will never raise an exception". The same, but tokenize.open and the reading may raise anything. -/
def NeverLaw : Prop := ∀ {ω V T F C : Type} (O : Ops ω V T F C) (n : Nat) (f : Str) (lineno : Int) (s : Mod ω V T), Calm O (fun _ => True) →
  ∀ e s', getline O n f lineno .none s = (.error e, s') → e = .modelFuel
/-- A world with one file, `# coding: hex`, for which io.TextIOWrapper raises a LookupError. -/
def hexWorld : Ops Unit Unit Unit Unit Unit where
  none := (); isNone _ := true; none_is := rfl; str _ := (); isA _ _ := false; splitlines _ := []; stat _ := pure (1, ()); same _ _ := true; source _ _ := pure none
  importers := pure false; getData _ := pure (); data _ _ := pure (); decode _ := pure []; dirname _ := pure (); isRoot _ _ := pure true
  isabs _ := pure true; sysPath := pure []; join _ _ := pure ()
  open_ _ := raise (.named "LookupError" "'hex' is not a text encoding; use codecs.decode() to handle arbitrary codecs")
  readlines _ := pure []; close _ := pure (); attr _ _ := pure (); truth _ := pure true; isMain _ := pure false; differ _ _ := pure false; warn _ := pure ()
  filename _ := []; qualname _ := []; firstline _ := 0; consts _ := []; code _ := none
theorem neverLaw_refuted : ¬ NeverLaw := by
  intro h
  have calm : Calm hexWorld (fun _ => True) := by
    constructor <;> intros <;> first | trivial | (rename_i h; exact nomatch congrArg Prod.fst h)
  have := h hexWorld 1 (cs "hex.py") 1 ⟨[], [], ()⟩ calm (.named "LookupError" "'hex' is not a text encoding; use codecs.decode() to handle arbitrary codecs") ⟨[], [], ()⟩ rfl
  cases this

/-! ### Once read, the lines stay -/

def Stored (f : Str) (l : List Str) (s : Mod ω V T) : Prop := ∃ a b c, s.cache.lookup f = some (.full a b l c)
def Keeps (f : Str) (m : EM (Mod ω V T) (List Str)) : Prop := ∀ s l s', m s = (.ok l, s') → l = [] ∨ Stored f l s'
theorem keeps_nil (f : Str) : Keeps f (pure [] : EM (Mod ω V T) (List Str)) := fun _ _ _ h => by cases h; exact .inl rfl
theorem keeps_bind {α : Type} {f : Str} {m : EM (Mod ω V T) α} {k : α → EM (Mod ω V T) (List Str)} (hk : ∀ a, Keeps f (k a)) : Keeps f (m >>= k) := by
  intro s l s' h
  rw [bind_run] at h
  cases hm : m s with
  | mk r t => cases r with
    | error e => rw [hm] at h; cases h
    | ok a => rw [hm] at h; exact hk a t l s' h
theorem keeps_ite {f : Str} {b : Prop} [Decidable b] {x y : EM (Mod ω V T) (List Str)} (hx : Keeps f x) (hy : Keeps f y) : Keeps f (if b then x else y) := by
  by_cases h : b
  · rw [ite_eq_left h]; exact hx
  · rw [ite_eq_right h]; exact hy
theorem keeps_try {α : Type} {f : Str} {m : EM (Mod ω V T) α} {p : PyExc → Bool} {h : EM (Mod ω V T) (List Str)} {k : α → EM (Mod ω V T) (List Str)}
    (hh : Keeps f h) (hk : ∀ a, Keeps f (k a)) : Keeps f (tryElse m p h k) := by
  intro s l s' he
  unfold tryElse at he
  cases hm : m s with
  | mk r t =>
    rw [hm] at he
    cases r with
    | error x => by_cases c : p x = true
                 · exact hh t l s' (by simpa [c] using he)
                 · simp [c] at he
    | ok a => exact hk a t l s' he
theorem keeps_store (f : Str) (a : Int) (b : Option T) (l : List Str) (c : V) : Keeps f (do store f (.full a b l c); pure l : EM (Mod ω V T) (List Str)) := by
  intro s l' s' h
  cases h
  exact .inr ⟨a, b, c, by show (put f _ s.cache).lookup f = _; rw [MimeMod.lookup_put, ite_eq_left rfl]⟩
theorem keeps_elsewhere (n : Nat) (f : Str) (name : V) : Keeps f (elsewhere O n f name) := by
  unfold elsewhere
  refine keeps_try (keeps_nil f) fun data => ?_
  rcases data with _ | t
  · refine keeps_bind fun _ => keeps_ite (keeps_nil f) (keeps_bind fun _ => keeps_bind fun r => ?_)
    rcases r with _ | ⟨name, st⟩
    · exact keeps_nil f
    · exact keeps_try (keeps_nil f) fun _ => keeps_store f _ _ _ _
  · exact keeps_store f _ _ _ _
theorem keeps_update (n : Nat) (f : Str) (g : Globals V) : Keeps f (updatecache O n f g) := by
  unfold updatecache
  refine keeps_bind fun entry => keeps_ite (keeps_nil f) (keeps_bind fun name => ?_)
  rcases name with _ | v
  · exact keeps_nil f
  · intro s l s' h
    dsimp only at h
    cases hs : O.stat v s with
    | mk r t =>
      rw [hs] at h
      cases r with
      | ok st => exact (keeps_try (keeps_nil f) fun _ => keeps_store f _ _ _ _ : Keeps f (readFile O f v st)) t l s' h
      | error x =>
        dsimp only at h
        by_cases c : O.isA x "OSError" = true
        · rw [ite_eq_left c] at h
          refine (?_ : Keeps f (fallback O n f g entry v)) t l s' h
          unfold fallback
          refine keeps_bind fun thunk => ?_
          rcases thunk with _ | ⟨a, b⟩
          · exact keeps_elsewhere O n f v
          · refine keeps_try (keeps_elsewhere O n f v) fun data => ?_
            rcases data with _ | t
            · exact keeps_nil f
            · exact keeps_store f _ _ _ _
        · rw [ite_eq_right c] at h
          by_cases c' : O.isA x "ValueError" = true
          · rw [ite_eq_left c'] at h; cases h; exact .inl rfl
          · rw [ite_eq_right c'] at h; cases h
/-- Lines that getlines gave are given again without any call, whatever the globals, as long as nobody changes the cache. -/
def AgainLaw : Prop := ∀ {ω V T F C : Type} (O : Ops ω V T F C) (n m : Nat) (f : Str) (g g' : Globals V) (s s' : Mod ω V T) (l : List Str),
  getlines O n f g s = (.ok l, s') → l ≠ [] → getlines O m f g' s' = (.ok l, s')
theorem againLaw_proven : AgainLaw := by
  intro ω V T F C O n m f g g' s s' l h hl
  have full : ∀ {s : Mod ω V T} {l : List Str} (k : Nat) (g : Globals V), Stored f l s → getlines O k f g s = (.ok l, s) := by
    rintro s l k g ⟨a, b, c, h⟩
    unfold getlines
    rw [get_bind, h]; rfl
  refine full m g' ?_
  have main : tryElse (updatecache O n f g) (any O ["MemoryError"]) (do clearcache; pure []) pure s = (.ok l, s') → Stored f l s' := by
    intro h
    unfold tryElse at h
    cases hu : updatecache O n f g s with
    | mk r t =>
      rw [hu] at h
      cases r with
      | ok l' => cases h; exact (keeps_update O n f g s l s' hu).resolve_left hl
      | error e =>
        dsimp only at h
        by_cases c : any O ["MemoryError"] e = true
        · rw [ite_eq_left c] at h; cases h; exact absurd rfl hl
        · rw [ite_eq_right c] at h; cases h
  unfold getlines at h
  rw [get_bind] at h
  cases c : s.cache.lookup f with
  | none => rw [c] at h; exact main h
  | some e => cases e with
    | lazy a b => rw [c] at h; exact main h
    | full a b l' d => rw [c] at h; cases h; exact ⟨a, b, d, c⟩

/-! ### `checkcache` drops the stale entries -/

/-- An entry of a file whose size or time is another one now, or that os.stat does not find. -/
def Stale (st : V → Py (Int × T)) : Entry V T → Bool
  | .full size (some t) _ name => match st name with
    | .ok (z, t') => decide (size ≠ z) || !O.same t t'
    | .error _ => true
  | _ => false
theorem lookup_mid {A : Type} (k : Str) (e : A) : ∀ (a b : List (Str × A)), k ∉ a.map (·.1) → (a ++ (k, e) :: b).lookup k = some e
  | [], b, _ => by simp [List.lookup]
  | (i, x) :: a, b, h => by
    have hi : (k == i) = false := by simpa using fun e => h (by simp [e])
    show (match k == i with | true => some x | false => (a ++ (k, e) :: b).lookup k) = _
    rw [hi]; exact lookup_mid k e a b fun m => h (by simp at m ⊢; exact .inr m)
theorem erase_none {A : Type} (k : Str) (a : List (Str × A)) (h : k ∉ a.map (·.1)) : erase k a = a :=
  List.filter_eq_self.2 fun p hp => by simpa using fun e => h (List.mem_map.2 ⟨p, hp, e⟩)
/-- checkcache() without a name, for files that hold still: what is left are exactly the entries that are lazy, that have no time, or whose file has the
same size and time; in their order. Nothing else changes. -/
def StaleLaw : Prop := ∀ {ω V T F C : Type} (O : Ops ω V T F C) (st : V → Py (Int × T)) (s : Mod ω V T), (∀ v s, O.stat v s = (st v, s)) →
  (∀ v e, st v = .error e → Caught O ["OSError", "ValueError"] e) → (s.cache.map (·.1)).Nodup →
  checkcache O none s = (.ok (), { s with cache := s.cache.filter fun p => !Stale O st p.2 })
theorem staleLaw_proven : StaleLaw := by
  intro ω V T F C O st s hst herr
  have one : ∀ (s : Mod ω V T) k e, s.cache.lookup k = some e → check O k s = (.ok (), if Stale O st e then { s with cache := erase k s.cache } else s) := by
    intro s k e h
    unfold check
    rw [get_bind, h]
    rcases e with ⟨a, b⟩ | ⟨z, _ | t, l, name⟩
    · rfl
    · rfl
    · show tryElse (O.stat name) _ _ _ s = _
      cases c : st name with
      | error e =>
        have hs : Stale O st (.full z (some t) l name) = true := by unfold Stale; dsimp only; rw [c]
        rw [hs, ite_eq_left rfl]
        unfold tryElse
        rw [hst, c]
        dsimp only
        rw [ite_eq_left ((caught_iff O _ _).1 (herr name e c))]
        rfl
      | ok p =>
        obtain ⟨z', t'⟩ := p
        have hs : Stale O st (.full z (some t) l name) = (decide (z ≠ z') || !O.same t t') := by unfold Stale; dsimp only; rw [c]
        rw [hs]
        unfold tryElse
        rw [hst, c]
        dsimp only
        by_cases d : z ≠ z' ∨ O.same t t' = false
        · have d' : (decide (z ≠ z') || !O.same t t') = true := by simpa using d
          rw [ite_eq_left d, ite_eq_left d']; rfl
        · have d' : ¬ (decide (z ≠ z') || !O.same t t') = true := by simpa using d
          rw [ite_eq_right d, ite_eq_right d']; rfl
  have go : ∀ (b a : List (Str × Entry V T)) (s : Mod ω V T), s.cache = a ++ b → ((a ++ b).map (·.1)).Nodup →
      checkAll O (b.map (·.1)) s = (.ok (), { s with cache := a ++ b.filter fun p => !Stale O st p.2 }) := by
    intro b
    induction b with
    | nil => intro a s h _; simp only [List.filter_nil, ← h]; rfl
    | cons p b ih =>
      obtain ⟨k, e⟩ := p
      intro a s h nd
      have nd' : (a.map (·.1) ++ k :: b.map (·.1)).Nodup := by simpa using nd
      have ha : k ∉ a.map (·.1) := fun m => (List.nodup_append.1 nd').2.2 k m k (.head _) rfl
      have hb : k ∉ b.map (·.1) := (List.nodup_cons.1 (List.nodup_append.1 nd').2.1).1
      show (check O k >>= fun _ => checkAll O (b.map (·.1))) s = _
      rw [bind_run, one s k e (by rw [h]; exact lookup_mid k e a b ha)]
      dsimp only
      by_cases c : Stale O st e = true
      · rw [ite_eq_left c]
        have he : erase k s.cache = a ++ b := by
          rw [h]; unfold erase
          rw [List.filter_append, List.filter_cons]
          have h1 := erase_none k a ha
          have h2 := erase_none k b hb
          unfold erase at h1 h2
          rw [h1, h2, ite_eq_right (by simp)]
        rw [ih a { s with cache := erase k s.cache } he]
        · simp [c]
        · have : List.Sublist (a ++ b) (a ++ (k, e) :: b) := List.Sublist.append_left (List.sublist_cons_self _ _) _
          exact (this.map _).nodup nd
      · rw [ite_eq_right c, ih (a ++ [(k, e)]) s (by simpa using h) (by simpa using nd)]
        simp [c]
  intro nd
  exact go s.cache [] s rfl nd

/-! ### Interactive source -/

/-- `c` itself, and the code objects among the constants of one that is reached. -/
inductive Reach (c : C) : C → Prop where
  | refl : Reach c c
  | step {d k : C} (h : Reach c d) (m : k ∈ (O.consts d).filterMap O.code) : Reach c k
theorem reach_child {c k d : C} (m : k ∈ (O.consts c).filterMap O.code) (h : Reach O k d) : Reach O c d := by
  induction h with
  | refl => exact .step .refl m
  | step _ m' ih => exact .step ih m'
theorem reach_cases {c d : C} (h : Reach O c d) : d = c ∨ ∃ k ∈ (O.consts c).filterMap O.code, Reach O k d := by
  induction h with
  | refl => exact .inl rfl
  | step h m ih => rcases ih with rfl | ⟨k, hk, r⟩
                   · exact .inr ⟨_, m, .refl⟩
                   · exact .inr ⟨k, hk, .step r m⟩
theorem lookup_putKey {A : Type} (k j : Key) (v : A) : ∀ l : List (Key × A), (putKey k v l).lookup j = if j = k then some v else l.lookup j
  | [] => by
    by_cases h : j = k
    · subst h; simp [putKey, List.lookup]
    · have h' : (j == k) = false := by simpa using h
      simp only [putKey, List.lookup, h', ite_eq_right h]
  | (i, w) :: l => by
    unfold putKey
    by_cases hi : i = k
    · subst hi
      rw [ite_eq_left rfl]
      by_cases h : j = i
      · subst h; simp [List.lookup]
      · have h' : (j == i) = false := by simpa using h
        simp only [List.lookup, h', ite_eq_right h]
    · rw [ite_eq_right hi]
      by_cases h : j = i
      · subst h; simp [List.lookup, hi]
      · have h' : (j == i) = false := by simpa using h
        simp only [List.lookup, h', lookup_putKey k j v l]
theorem register_reach (e : Entry V T) : ∀ (n : Nat) (l : List C) (s s' : Mod ω V T), register O e n l s = (.ok (), s') → ∀ j,
    ((∃ r ∈ l, ∃ c, Reach O r c ∧ key O c = j) → s'.inter.lookup j = some e) ∧
    ((¬ ∃ r ∈ l, ∃ c, Reach O r c ∧ key O c = j) → s'.inter.lookup j = s.inter.lookup j) := by
  intro n
  induction n with
  | zero =>
    intro l s s' h j
    rcases l with _ | ⟨c, l⟩
    · unfold register at h; cases h; exact ⟨by simp, fun _ => rfl⟩
    · unfold register at h; cases h
  | succ n ih =>
    intro l s s' h j
    rcases l with _ | ⟨c, l⟩
    · unfold register at h; cases h; exact ⟨by simp, fun _ => rfl⟩
    · unfold register at h
      have h := ih _ _ _ h j
      rw [lookup_putKey] at h
      by_cases more : ∃ r ∈ ((O.consts c).filterMap O.code).reverse ++ l, ∃ c, Reach O r c ∧ key O c = j
      · refine ⟨fun _ => h.1 more, fun no => absurd ?_ no⟩
        obtain ⟨r, hr, d, hd, e⟩ := more
        rcases List.mem_append.1 hr with hr | hr
        · exact ⟨c, .head _, d, reach_child O (List.mem_reverse.1 hr) hd, e⟩
        · exact ⟨r, .tail _ hr, d, hd, e⟩
      · have h := h.2 more
        by_cases own : j = key O c
        · rw [ite_eq_left own] at h
          exact ⟨fun _ => h, fun no => absurd ⟨c, .head _, c, .refl, own.symm⟩ no⟩
        · rw [ite_eq_right own] at h
          refine ⟨?_, fun _ => h⟩
          rintro ⟨r, hr, d, hd, e⟩
          refine absurd ?_ more
          rcases List.mem_cons.1 hr with rfl | hr
          · rcases reach_cases O hd with rfl | ⟨k, hk, hd⟩
            · exact absurd e.symm own
            · exact ⟨k, List.mem_append_left _ (List.mem_reverse.2 hk), d, hd, e⟩
          · exact ⟨r, List.mem_append_right _ hr, d, hd, e⟩
/-- After _register_code: a code object has the lines of the text if it has the file name, the qualified name and the first line of the code, or of a code
object that is reached from it through constants; any other code object has the lines that it had. -/
def RegisterLaw : Prop := ∀ {ω V T F C : Type} (O : Ops ω V T F C) (n : Nat) (c : C) (text : Str) (name : V) (s s' : Mod ω V T), registerCode O n c text name s = (.ok (), s') → ∀ x : C,
  ((∃ d, Reach O c d ∧ O.filename d = O.filename x ∧ O.qualname d = O.qualname x ∧ O.firstline d = O.firstline x) →
    codeLines O x s' = (.ok ((O.splitlines text).map (· ++ [10])), s')) ∧
  ((¬ ∃ d, Reach O c d ∧ O.filename d = O.filename x ∧ O.qualname d = O.qualname x ∧ O.firstline d = O.firstline x) →
    (codeLines O x s').1 = (codeLines O x s).1)
theorem registerLaw_proven : RegisterLaw := by
  intro ω V T F C O n c text name s s' h x
  have h := register_reach O _ n [c] s s' h (key O x)
  have e : (∃ r ∈ [c], ∃ d, Reach O r d ∧ key O d = key O x) ↔ ∃ d, Reach O c d ∧ O.filename d = O.filename x ∧ O.qualname d = O.qualname x ∧ O.firstline d = O.firstline x := by
    simp [key]
  rw [e] at h
  unfold codeLines
  refine ⟨fun y => ?_, fun y => ?_⟩
  · rw [h.1 y]
  · rw [h.2 y]; split <;> rfl
end
end PyLean.CoreLibs.LineMod
