import PyLean.CoreLibs.MimeMod.Model
import PyLean.CoreLibs.GettextMod.LocaleRows

/-! The exact outcomes of the functions of `Model.lean`. `Then` and `TryIs` are those of `GettextMod/Spec.lean`. -/

namespace PyLean.CoreLibs.MimeMod

open PyLean PyLean.CoreLibs.CBisect
open PyLean.CoreLibs.GettextMod (Str cs bool_iff prop_iff)
open PyLean.CoreLibs.GettextMod.Mo (put head_split)
open PyLean.CoreLibs.GettextMod.Locale (addNew addNew_eq firsts close_iff)
open PyLean.CoreLibs.Functools.Eff (EM Then raise bind_run)

/-! ### General -/

theorem lookup_put {A : Type} (k j : Str) (v : A) : ∀ l : Dict A, (put k v l).lookup j = if j = k then some v else l.lookup j
  | [] => by
    unfold put
    by_cases h : j = k
    · simp [List.lookup, h]
    · have h' : (j == k) = false := by simpa using h
      simp [List.lookup, h, h']
  | (i, w) :: l => by
    unfold put
    by_cases hi : i = k
    · subst hi
      rw [ite_eq_left rfl]
      by_cases h : j = i
      · simp [List.lookup, h]
      · have h' : (j == i) = false := by simpa using h
        simp [List.lookup, h, h']
    · rw [ite_eq_right hi]
      by_cases h : j = i
      · subst h; simp [List.lookup, hi]
      · have := lookup_put k j v l
        have h' : (j == i) = false := by simpa using h
        simp only [List.lookup, h', this]
theorem put_put {A : Type} (k : Str) (v w : A) : ∀ l : Dict A, put k w (put k v l) = put k w l
  | [] => by simp [put]
  | (i, x) :: l => by
    by_cases hi : i = k
    · simp [hi, put]
    · have e : ∀ (u : A) (m : Dict A), put k u ((i, x) :: m) = (i, x) :: put k u m := fun u m => by
        show (if i = k then _ else _) = _
        rw [ite_eq_right hi]
      rw [e, e, e, put_put k v w l]

/-- For each of the list in its order `P`, in the state that the one before left; the first exception ends it. -/
def EachIs {σ α : Type} (P : α → σ → Py Unit × σ → Prop) : List α → σ → Py Unit × σ → Prop
  | [], s, r => r = (.ok (), s)
  | a :: l, s, r => ∃ m, P a s m ∧ Then m r fun _ s => EachIs P l s r
theorem each_iff {σ α : Type} {P : α → σ → Py Unit × σ → Prop} {f : α → EM σ Unit} (h : ∀ a s r, P a s r ↔ r = f a s) :
    ∀ (l : List α) (s : σ) (r : Py Unit × σ), EachIs P l s r ↔ r = each f l s
  | [], _, _ => Iff.rfl
  | a :: l, s, r => by
    unfold EachIs; simp only [h, exists_eq_left]
    exact then_iff fun _ _ => each_iff h l _ _
/-- The same with a result for each. -/
def MapIs {σ α β : Type} (P : α → σ → Py β × σ → Prop) : List α → σ → Py (List β) × σ → Prop
  | [], s, r => r = (.ok [], s)
  | a :: l, s, r => ∃ m, P a s m ∧ Then m r fun b s => ∃ m, MapIs P l s m ∧ Then m r fun bs s => r = (.ok (b :: bs), s)
theorem map_iff {σ α β : Type} {P : α → σ → Py β × σ → Prop} {f : α → EM σ β} (h : ∀ a s r, P a s r ↔ r = f a s) :
    ∀ (l : List α) (s : σ) (r : Py (List β) × σ), MapIs P l s r ↔ r = eachMap f l s
  | [], _, _ => Iff.rfl
  | a :: l, s, r => by
    unfold MapIs; simp only [h, map_iff h l, exists_eq_left]
    exact then_iff fun _ _ => then_iff fun _ _ => Iff.rfl
theorem opt_iff {σ α β : Type} {o : Option α} {x : EM σ β} {y : α → EM σ β} {s : σ} {r : Py β × σ} {P : Prop} {Q : α → Prop} (h1 : P ↔ r = x s)
    (h2 : ∀ a, Q a ↔ r = y a s) : ((∀ a, o = some a → Q a) ∧ (o = none → P)) ↔ r = (match o with | some a => y a | none => x) s := by
  cases o <;> simp [h1, h2]

section
variable {ω F V : Type} (O : Ops ω F V)

/-! ### `add_type` -/

/-- The table has the type for the extension; the list of the type has the extension at its end, if it was not in it. -/
def AddIs (d : DB) (type ext : Str) (strict : Bool) (d' : DB) : Prop :=
  d'.encodings = d.encodings ∧ d'.suffixes = d.suffixes ∧ d'.types (!strict) = d.types (!strict) ∧ d'.inv (!strict) = d.inv (!strict) ∧
  d'.types strict = put ext type (d.types strict) ∧
  ((d.inv strict).lookup type = none → d'.inv strict = put type [ext] (d.inv strict)) ∧
  (∀ l, (d.inv strict).lookup type = some l → (ext ∈ l → d'.inv strict = d.inv strict) ∧ (ext ∉ l → d'.inv strict = put type (l ++ [ext]) (d.inv strict)))
theorem db_ext {d e : DB} (h1 : d.encodings = e.encodings) (h2 : d.suffixes = e.suffixes) (h3 : ∀ b, d.types b = e.types b) (h4 : ∀ b, d.inv b = e.inv b) : d = e := by
  cases d; cases e; cases h1; cases h2; cases funext h3; cases funext h4; rfl
theorem add_holds (d : DB) (type ext : Str) (strict : Bool) : AddIs d type ext strict (d.add type ext strict) := by
  refine ⟨rfl, rfl, ?_, ?_, ?_, fun h => ?_, fun l h => ?_⟩
  · simp [DB.add, at_]
  · simp [DB.add, at_]
  · simp [DB.add, at_]
  · simp [DB.add, at_, h, lookup_put, put_put]
  · constructor <;> intro h' <;> simp [DB.add, at_, h, h']
theorem not_eq : ∀ {b c : Bool}, ¬ b = c → b = !c := by decide
theorem add_iff (d : DB) (type ext : Str) (strict : Bool) (d' : DB) : AddIs d type ext strict d' ↔ d' = d.add type ext strict := by
  refine ⟨fun h => ?_, fun h => h ▸ add_holds d type ext strict⟩
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := h
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := add_holds d type ext strict
  refine db_ext (a1.trans b1.symm) (a2.trans b2.symm) (fun b => ?_) fun b => ?_
  · by_cases h : b = strict
    · rw [h, a5, b5]
    · have : b = !strict := not_eq h
      rw [this, a3, b3]
  · by_cases h : b = strict
    · rw [h]
      cases c : (d.inv strict).lookup type with
      | none => rw [a6 c, b6 c]
      | some l => by_cases h : ext ∈ l
                  · rw [(a7 l c).1 h, (b7 l c).1 h]
                  · rw [(a7 l c).2 h, (b7 l c).2 h]
    · have : b = !strict := not_eq h
      rw [this, a4, b4]
/-- An extension that is not empty and does not begin with a dot gives the DeprecationWarning first. An empty type changes nothing. -/
def AddTypeIs (r : Nat) (type ext : Str) (strict : Bool) (s : Mod ω V) (out : Py Unit × Mod ω V) : Prop :=
  ∃ m, ((ext = [] ∨ ext.head? = some 46) → m = (.ok (), s)) ∧
    (ext ≠ [] → ext.head? ≠ some 46 → m = O.warn "Using undotted extensions is deprecated and will raise a ValueError in Python 3.16" s) ∧
    Then m out fun _ s => (type = [] → out = (.ok (), s)) ∧ (type ≠ [] → ∃ d, AddIs (s.heap r) type ext strict d ∧ out = (.ok (), set r d s))
theorem addType_iff (r : Nat) (type ext : Str) (strict : Bool) (s : Mod ω V) (out : Py Unit × Mod ω V) :
    AddTypeIs O r type ext strict s out ↔ out = addType O r type ext strict s := by
  unfold AddTypeIs addType
  simp only [add_iff, exists_eq_left]
  have e : ∀ s : Mod ω V, ((type = [] → out = (.ok (), s)) ∧ (type ≠ [] → out = (.ok (), set r ((s.heap r).add type ext strict) s))) ↔
      out = (if type = [] then pure () else fun s => (.ok (), set r ((s.heap r).add type ext strict) s) : EM (Mod ω V) Unit) s := fun s => prop_iff Iff.rfl Iff.rfl
  simp only [e]
  have w : ∀ m : Py Unit × Mod ω V, (((ext = [] ∨ ext.head? = some 46) → m = (.ok (), s)) ∧ (ext ≠ [] → ext.head? ≠ some 46 → m = O.warn undotted s)) ↔
      m = (if ext ≠ [] ∧ ext.head? ≠ some 46 then O.warn undotted else pure () : EM (Mod ω V) Unit) s := by
    intro m
    by_cases c : ext ≠ [] ∧ ext.head? ≠ some 46
    · rw [ite_eq_left c]; exact ⟨fun h => h.2 c.1 c.2, fun h => ⟨fun h' => (h'.elim c.1 c.2).elim, fun _ _ => h⟩⟩
    · rw [ite_eq_right c]
      have c' : ext = [] ∨ ext.head? = some 46 := by
        by_cases h : ext = []
        · exact .inl h
        · exact .inr (Decidable.byContradiction fun h' => c ⟨h, h'⟩)
      exact ⟨fun h => h.1 c', fun h => ⟨fun _ => h, fun h1 h2 => absurd ⟨h1, h2⟩ c⟩⟩
  show (∃ m, _ ∧ (_ → _ → m = O.warn undotted s) ∧ _) ↔ _
  simp only [← and_assoc, w, exists_eq_left]
  refine (then_iff (m := (if ext ≠ [] ∧ ext.head? ≠ some 46 then O.warn undotted else pure () : EM (Mod ω V) Unit))
    (f := fun _ => (if type = [] then pure () else fun s => (.ok (), set r ((s.heap r).add type ext strict) s) : EM (Mod ω V) Unit)) fun _ _ => Iff.rfl).trans ?_
  by_cases c : ext ≠ [] ∧ ext.head? ≠ some 46
  · rw [ite_eq_left c, ite_eq_left c]
  · rw [ite_eq_right c, ite_eq_right c]; exact Iff.rfl

/-! ### The guesses -/

/-- As long as the extension in lower case is in suffix_map, its text there takes the place of the extension, and the path is split again; after `n`
passes the budget is used up. -/
def LoopIs (splitext : Str → EM (Mod ω V) (Str × Str)) (r : Nat) : Nat → Str → Str → Mod ω V → Py (Str × Str) × Mod ω V → Prop
  | 0, _, _, s, out => out = (.error .modelFuel, s)
  | n + 1, base, ext, s, out =>
    ((s.heap r).suffixes.lookup (O.lower ext) = none → out = (.ok (base, ext), s)) ∧
    ∀ t, (s.heap r).suffixes.lookup (O.lower ext) = some t → Then (splitext (base ++ t) s) out fun p s => LoopIs splitext r n p.1 p.2 s out
theorem loop_iff (splitext : Str → EM (Mod ω V) (Str × Str)) (r : Nat) : ∀ (n : Nat) (base ext : Str) (s : Mod ω V) (out : Py (Str × Str) × Mod ω V),
    LoopIs O splitext r n base ext s out ↔ out = suffixLoop O splitext r n base ext s
  | 0, _, _, _, _ => Iff.rfl
  | n + 1, base, ext, s, out => by
    unfold LoopIs suffixLoop
    dsimp only
    cases (s.heap r).suffixes.lookup (O.lower ext) with
    | none => exact ⟨fun h => h.1 rfl, fun h => ⟨fun _ => h, nofun⟩⟩
    | some t => exact (⟨fun h => h.2 t rfl, fun h => ⟨nofun, fun _ e => by cases e; exact h⟩⟩ : _ ↔ _).trans (then_iff fun p s => loop_iff splitext r n p.1 p.2 s out)
/-- The type of the extension in lower case: the standard one; if there is none and `strict` is false, the other one; or None. -/
def LookIs (r : Nat) (ext : Str) (strict : Bool) (encoding : Option Str) (s : Mod ω V) (out : Py Guess × Mod ω V) : Prop :=
  (∀ t, ((s.heap r).types true).lookup (O.lower ext) = some t → out = (.ok (some t, encoding), s)) ∧
  (((s.heap r).types true).lookup (O.lower ext) = none →
    (strict = true → out = (.ok (none, encoding), s)) ∧ (strict = false → out = (.ok (((s.heap r).types false).lookup (O.lower ext), encoding), s)))
theorem look_iff (r : Nat) (ext : Str) (strict : Bool) (e : Option Str) (s : Mod ω V) (out : Py Guess × Mod ω V) :
    LookIs O r ext strict e s out ↔ out = look O r ext strict e s := by
  unfold LookIs look
  dsimp only
  cases ((s.heap r).types true).lookup (O.lower ext) with
  | some t => exact ⟨fun h => h.1 t rfl, fun h => ⟨fun _ e => by cases e; exact h, nofun⟩⟩
  | none =>
    refine (⟨fun h => h.2 rfl, fun h => ⟨nofun, fun _ => h⟩⟩ : _ ↔ _).trans ?_
    cases strict
    · simp only [Bool.false_eq_true, false_implies, true_and, true_implies, if_false]
      cases ((s.heap r).types false).lookup (O.lower ext) <;> exact Iff.rfl
    · simp
def GuessPathIs (n r : Nat) (path : Str) (strict : Bool) (splitext : Str → EM (Mod ω V) (Str × Str)) (s : Mod ω V) (out : Py Guess × Mod ω V) : Prop :=
  Then (splitext path s) out fun p s => ∃ m, LoopIs O splitext r n p.1 p.2 s m ∧ Then m out fun p s =>
    (∀ e, (s.heap r).encodings.lookup p.2 = some e → Then (splitext p.1 s) out fun p s => LookIs O r p.2 strict (some e) s out) ∧
    ((s.heap r).encodings.lookup p.2 = none → LookIs O r p.2 strict none s out)
theorem guessPath_iff (n r : Nat) (path : Str) (strict : Bool) (splitext : Str → EM (Mod ω V) (Str × Str)) (s : Mod ω V) (out : Py Guess × Mod ω V) :
    GuessPathIs O n r path strict splitext s out ↔ out = guessPath O n r path strict splitext s := by
  unfold GuessPathIs
  simp only [loop_iff, look_iff, exists_eq_left]
  refine then_iff fun p s => then_iff fun p s => ?_
  show _ ↔ out = (match (s.heap r).encodings.lookup p.2 with
    | some e => do let (_, ext) ← splitext p.1; look O r ext strict (some e)
    | none => look O r p.2 strict none : EM (Mod ω V) Guess) s
  cases (s.heap r).encodings.lookup p.2 with
  | none => exact ⟨fun h => h.2 rfl, fun h => ⟨nofun, fun _ => h⟩⟩
  | some e => exact (⟨fun h => h.1 e rfl, fun h => ⟨by rintro _ ⟨⟩; exact h, nofun⟩⟩ : _ ↔ _).trans (then_iff fun _ _ => Iff.rfl)
def GuessFileIs (n r : Nat) (path : V) (strict : Bool) (s : Mod ω V) (out : Py Guess × Mod ω V) : Prop :=
  Then (O.fsdecode path s) out fun p s => Then (O.nodrive p s) out fun p s => GuessPathIs O n r p strict O.splitext s out
theorem guessFile_iff (n r : Nat) (path : V) (strict : Bool) (s : Mod ω V) (out : Py Guess × Mod ω V) :
    GuessFileIs O n r path strict s out ↔ out = guessFile O n r path strict s := then_iff fun _ _ => then_iff fun _ _ => guessPath_iff O _ _ _ _ _ _ _

/-- What is before the first `c`, if there is one. -/
def Before (c : Nat) (x a : Str) : Prop := c ∉ a ∧ ∃ b, x = a ++ c :: b
/-- `[mediatype][;base64],data`, the part of a data: URL after the colon: without a comma no type. Else the part before the first comma, and of this
the part before the first semicolon; text/plain if there is a `=` or no `/` in it. No encoding. -/
def DataIs (url : Str) (g : Guess) : Prop :=
  (44 ∉ url → g = (none, none)) ∧
  ∀ head, Before 44 url head → ∃ type, (59 ∉ head → type = head) ∧ (∀ a, Before 59 head a → type = a) ∧
    ((61 ∈ type ∨ 47 ∉ type) → g = (some (cs "text/plain"), none)) ∧ (61 ∉ type → 47 ∈ type → g = (some type, none))
theorem before_iff {c : Nat} {x : Str} (h : c ∈ x) (a : Str) : Before c x a ↔ a = x.takeWhile (· ≠ c) := by
  obtain ⟨u, v, rfl, hu⟩ := List.eq_append_cons_of_mem h
  have e : (u ++ c :: v).takeWhile (· ≠ c) = u := by
    rw [List.takeWhile_append_of_pos (fun x hx => by simp; rintro rfl; exact hu hx)]; simp
  rw [e]
  refine ⟨fun ⟨h1, b, h2⟩ => (head_split hu h1 h2).1.symm, ?_⟩
  rintro rfl; exact ⟨hu, v, rfl⟩
theorem data_iff (url : Str) (g : Guess) : DataIs url g ↔ g = dataGuess url := by
  unfold DataIs dataGuess
  by_cases c : 44 ∈ url
  · rw [ite_eq_right (not_not_intro c)]
    simp only [before_iff c, forall_eq, c, not_true, false_implies, true_and]
    generalize url.takeWhile (· ≠ 44) = head
    have t : ∀ Q : Str → Prop, (∃ type, (59 ∉ head → type = head) ∧ (∀ a, Before 59 head a → type = a) ∧ Q type) ↔
        Q (if 59 ∈ head then head.takeWhile (· ≠ 59) else head) := by
      intro Q
      by_cases c : 59 ∈ head
      · simp only [before_iff c, forall_eq, c, not_true, false_implies, true_and, if_true, exists_eq_left]
      · rw [ite_eq_right c]
        exact ⟨fun ⟨_, h, _, q⟩ => h c ▸ q, fun q => ⟨_, fun _ => rfl, fun _ h => absurd (by obtain ⟨_, _, rfl⟩ := h; simp) c, q⟩⟩
    rw [t]
    generalize (if 59 ∈ head then head.takeWhile (· ≠ 59) else head) = type
    by_cases h1 : 61 ∈ type <;> by_cases h2 : 47 ∈ type <;> simp [h1, h2]
  · rw [ite_eq_left c]
    exact ⟨fun h => h.1 c, fun h => ⟨fun _ => h, fun _ h => absurd (by obtain ⟨_, _, rfl⟩ := h; simp) c⟩⟩
def GuessTypeIs (n r : Nat) (url : V) (strict : Bool) (s : Mod ω V) (out : Py Guess × Mod ω V) : Prop :=
  Then (O.fspath url s) out fun url s => Then (O.urlparse url s) out fun p s =>
    -- a drive, `C:`, is no scheme
    (p.1.length ≤ 1 → GuessFileIs O n r (O.str url) strict s out) ∧
    (1 < p.1.length → (p.1 = cs "data" → ∃ g, DataIs p.2 g ∧ out = (.ok g, s)) ∧ (p.1 ≠ cs "data" → GuessPathIs O n r p.2 strict O.psplitext s out))
theorem guessType_iff (n r : Nat) (url : V) (strict : Bool) (s : Mod ω V) (out : Py Guess × Mod ω V) :
    GuessTypeIs O n r url strict s out ↔ out = guessType O n r url strict s := by
  unfold GuessTypeIs
  simp only [data_iff, exists_eq_left, guessFile_iff, guessPath_iff]
  refine then_iff fun url s => then_iff fun p s => ?_
  show _ ↔ out = (if 1 < p.1.length then (if p.1 = cs "data" then pure (dataGuess p.2) else guessPath O n r p.2 strict O.psplitext) else guessFile O n r (O.str url) strict : EM (Mod ω V) Guess) s
  refine Iff.trans ?_ (prop_iff (prop_iff Iff.rfl Iff.rfl) Iff.rfl)
  rw [Nat.not_lt]; exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩

/-! ### The extensions -/

/-- The extensions of the type in lower case: the standard ones in the order in which they were added; if `strict` is false, then the others that
are not among them. -/
def GuessAllIs (r : Nat) (type : Str) (strict : Bool) (s : Mod ω V) (out : Py (List Str) × Mod ω V) : Prop :=
  ∃ a b, a = (((s.heap r).inv true).lookup (O.lower type)).getD [] ∧ b = (((s.heap r).inv false).lookup (O.lower type)).getD [] ∧
    (strict = true → out = (.ok a, s)) ∧ (strict = false → out = (.ok (a ++ (firsts b).filter (· ∉ a)), s))
theorem guessAll_iff (r : Nat) (type : Str) (strict : Bool) (s : Mod ω V) (out : Py (List Str) × Mod ω V) :
    GuessAllIs O r type strict s out ↔ out = guessAll O r type strict s := by
  unfold GuessAllIs guessAll get DB.extensions
  dsimp only
  constructor
  · rintro ⟨_, _, rfl, rfl, h⟩
    cases strict
    · rw [h.2 rfl, ← addNew_eq]; rfl
    · exact h.1 rfl
  · rintro rfl
    refine ⟨_, _, rfl, rfl, fun h => ?_, fun h => ?_⟩ <;> subst h
    · rfl
    · rw [← addNew_eq]; rfl
/-- The first of them, or None. -/
def GuessExtIs (r : Nat) (type : Str) (strict : Bool) (s : Mod ω V) (out : Py (Option Str) × Mod ω V) : Prop :=
  ∃ m, GuessAllIs O r type strict s m ∧ Then m out fun l s => (l = [] → out = (.ok none, s)) ∧ ∀ x l', l = x :: l' → out = (.ok (some x), s)
theorem guessExt_iff (r : Nat) (type : Str) (strict : Bool) (s : Mod ω V) (out : Py (Option Str) × Mod ω V) :
    GuessExtIs O r type strict s out ↔ out = guessExt O r type strict s := by
  unfold GuessExtIs
  simp only [guessAll_iff, exists_eq_left]
  refine then_iff fun l s => ?_
  cases l with
  | nil => exact ⟨fun h => h.1 rfl, fun h => ⟨fun _ => h, nofun⟩⟩
  | cons x l => exact ⟨fun h => h.2 x l rfl, fun h => ⟨nofun, by rintro _ _ ⟨⟩; exact h⟩⟩

/-! ### The files -/

/-- A line: its words up to the first that begins with `#`; if there are any, the first is a type and the others, with a dot, are its extensions. -/
def LineIs (r : Nat) (line : Str) (strict : Bool) (s : Mod ω V) (out : Py Unit × Mod ω V) : Prop :=
  ∃ words rest, O.split line = words ++ rest ∧ (∀ w ∈ words, w.head? ≠ some 35) ∧ (rest = [] ∨ ∃ w l, rest = w :: l ∧ w.head? = some 35) ∧
    (words = [] → out = (.ok (), s)) ∧ ∀ type exts, words = type :: exts → EachIs (fun e => AddTypeIs O r type (46 :: e) strict) exts s out
theorem line_iff (r : Nat) (line : Str) (strict : Bool) (s : Mod ω V) (out : Py Unit × Mod ω V) : LineIs O r line strict s out ↔ out = readLine O r line strict s := by
  unfold LineIs readLine
  have after : ∀ words : List Str, ((words = [] → out = (.ok (), s)) ∧ ∀ type exts, words = type :: exts → EachIs (fun e => AddTypeIs O r type (46 :: e) strict) exts s out) ↔
      out = (match words with | [] => pure () | type :: suffixes => each (fun suff => addType O r type (46 :: suff) strict) suffixes : EM (Mod ω V) Unit) s := by
    intro words
    cases words with
    | nil => exact ⟨fun h => h.1 rfl, fun h => ⟨fun _ => h, nofun⟩⟩
    | cons t l => exact (⟨fun h => h.2 t l rfl, fun h => ⟨nofun, by rintro _ _ ⟨⟩; exact h⟩⟩ : _ ↔ _).trans (each_iff (fun e s m => addType_iff O r t (46 :: e) strict s m) l s out)
  simp only [after]
  generalize O.split line = ws
  have own : ws = ws.takeWhile (fun w => w.head? ≠ some 35) ++ ws.dropWhile (fun w => w.head? ≠ some 35) := List.takeWhile_append_dropWhile.symm
  constructor
  · rintro ⟨a, b, h1, h2, h3, h4⟩
    have : ws.takeWhile (fun w => w.head? ≠ some 35) = a := by
      rw [h1, List.takeWhile_append_of_pos (fun x hx => by simpa using h2 x hx)]
      rcases h3 with rfl | ⟨w, l, rfl, h⟩ <;> simp [*]
    rw [this]; exact h4
  · intro h
    refine ⟨_, _, own, fun w hw => ?_, ?_, h⟩
    · clear own h
      induction ws with
      | nil => cases hw
      | cons x l ih =>
        by_cases c : x.head? = some 35
        · simp [c] at hw
        · simp only [List.takeWhile_cons, ne_eq, c, not_false_eq_true, decide_true, if_true, List.mem_cons] at hw
          rcases hw with rfl | hw
          · exact c
          · exact ih (by simpa using hw)
    · clear own h
      induction ws with
      | nil => exact .inl rfl
      | cons x l ih =>
        by_cases c : x.head? = some 35
        · exact .inr ⟨x, l, by simp [c], c⟩
        · simpa [c] using ih
/-- Line after line, up to an empty one, which is the end of the file; after `n` lines the budget is used up. -/
def ReadfpIs (r : Nat) (fp : F) (strict : Bool) : Nat → Mod ω V → Py Unit × Mod ω V → Prop
  | 0, s, out => out = (.error .modelFuel, s)
  | n + 1, s, out => Then (O.readline fp s) out fun line s => (line = [] → out = (.ok (), s)) ∧
    (¬ line = [] → ∃ m, LineIs O r line strict s m ∧ Then m out fun _ s => ReadfpIs r fp strict n s out)
theorem readfp_iff (r : Nat) (fp : F) (strict : Bool) : ∀ (n : Nat) (s : Mod ω V) (out : Py Unit × Mod ω V), ReadfpIs O r fp strict n s out ↔ out = readfp O n r fp strict s
  | 0, _, _ => Iff.rfl
  | n + 1, s, out => by
    unfold ReadfpIs
    simp only [line_iff, exists_eq_left]
    exact then_iff fun _ _ => prop_iff Iff.rfl (then_iff fun _ _ => readfp_iff r fp strict n _ _)
/-- `with fp:` around a step with the outcome `m`: the file is closed; an exception of that is the outcome, else `m` is. -/
def ClosedIs {α : Type} (fp : F) (m : Py α × Mod ω V) (out : Py α × Mod ω V) : Prop := Then (O.close fp m.2) out fun _ s => out = (m.1, s)
theorem closed_iff {α : Type} (fp : F) (b : EM (Mod ω V) α) (s : Mod ω V) (out : Py α × Mod ω V) : ClosedIs O fp (b s) out ↔ out = withFile O fp b s :=
  close_iff.trans (by unfold withFile; dsimp only; rcases O.close fp (b s).2 with ⟨_ | _, _⟩ <;> exact Iff.rfl)
def ReadIs (n r : Nat) (name : V) (strict : Bool) (s : Mod ω V) (out : Py Unit × Mod ω V) : Prop :=
  Then (O.open_ name s) out fun fp s => ∃ m, ReadfpIs O r fp strict n s m ∧ ClosedIs O fp m out
theorem read_iff (n r : Nat) (name : V) (strict : Bool) (s : Mod ω V) (out : Py Unit × Mod ω V) : ReadIs O n r name strict s out ↔ out = read O n r name strict s := by
  unfold ReadIs
  simp only [readfp_iff, exists_eq_left]
  exact then_iff fun _ _ => closed_iff O _ _ _ _

/-! ### Objects and globals -/

/-- `MimeTypes.__init__` after `init()`: copies of the two tables of suffixes and encodings; every standard type, then every other one, by add_type;
then the files in their order. -/
def FreshIs (n r : Nat) (files : List V) (strict : Bool) (s : Mod ω V) (out : Py Unit × Mod ω V) : Prop :=
  ∃ s0, s0 = set r { encodings := s.defaults.encodings, suffixes := s.defaults.suffixes } s ∧
  ∃ m, EachIs (fun (p : Str × Str) => AddTypeIs O r p.2 p.1 true) s.defaults.types s0 m ∧ Then m out fun _ s =>
  ∃ m, EachIs (fun (p : Str × Str) => AddTypeIs O r p.2 p.1 false) s.defaults.common s m ∧ Then m out fun _ s =>
  EachIs (fun f => ReadIs O n r f strict) files s out
/-- The body of `construct` after `init()`. -/
def fresh (n r : Nat) (files : List V) (strict : Bool) : EM (Mod ω V) Unit := do
  (fun s => (.ok (), set r { encodings := s.defaults.encodings, suffixes := s.defaults.suffixes } s) : EM (Mod ω V) Unit)
  let types ← get (·.defaults.types)
  each (fun (ext, type) => addType O r type ext true) types
  let common ← get (·.defaults.common)
  each (fun (ext, type) => addType O r type ext false) common
  each (fun f => read O n r f strict) files
theorem fresh_iff (n r : Nat) (files : List V) (strict : Bool) (s : Mod ω V) (out : Py Unit × Mod ω V) : FreshIs O n r files strict s out ↔ out = fresh O n r files strict s := by
  unfold FreshIs
  have a : ∀ b (l : Dict Str) s m, EachIs (fun (p : Str × Str) => AddTypeIs O r p.2 p.1 b) l s m ↔ m = each (fun (p : Str × Str) => addType O r p.2 p.1 b) l s :=
    fun b l s m => each_iff (fun p s m => addType_iff O r p.2 p.1 b s m) l s m
  have f : ∀ s m, EachIs (fun f => ReadIs O n r f strict) files s m ↔ m = each (fun f => read O n r f strict) files s :=
    fun s m => each_iff (fun f s m => read_iff O n r f strict s m) files s m
  simp only [a, f, exists_eq_left]
  exact then_iff (m := each (fun (p : Str × Str) => addType O r p.2 p.1 true) s.defaults.types)
    (f := fun _ => (do let common ← get (·.defaults.common); each (fun (ext, type) => addType O r type ext false) common; each (fun f => read O n r f strict) files))
    fun _ _ => then_iff (f := fun _ => each (fun f => read O n r f strict) files) fun _ _ => Iff.rfl
theorem construct_eq (i : EM (Mod ω V) Unit) (n r : Nat) (files : List V) (strict : Bool) (s : Mod ω V) (h : s.inited = true) :
    construct O i n r files strict s = fresh O n r files strict s := by
  unfold construct
  rw [bind_run]
  simp only [get, h]
  rfl

/-- `init(files)`. `inited` is True from the first step on. With files, and an object in `_db`, the files are read into it. Else a new object
is made, for which knownfiles, and then the files, are read. Of the files only those that os.path.isfile finds. At the end the four names are bound
to the dicts of the object, and `_db` to it; after an exception they are not. -/
def InitIs (n : Nat) (files : Option (List V)) (s : Mod ω V) (out : Py Unit × Mod ω V) : Prop :=
  let ReadsInto (r : Nat) (files : List V) (s : Mod ω V) : Prop :=
    ∃ m, EachIs (fun f s out => Then (O.isfile f s) out fun b s => (b = true → ReadIs O n r f true s out) ∧ (b = false → out = (.ok (), s))) files s m ∧
      Then m out fun _ s => out = (.ok (), { s with maps := some r, db := some r })
  (∀ l r, files = some l → s.db = some r → ReadsInto r l { s with inited := true }) ∧
  (files = none ∨ s.db = none → ∃ m, FreshIs O n s.next [] true { s with inited := true, next := s.next + 1 } m ∧ Then m out fun _ s' =>
    ReadsInto s.next (s'.known ++ files.getD []) s')
theorem new_run (i : EM (Mod ω V) Unit) (n : Nat) (files : List V) (strict : Bool) (s : Mod ω V) (h : s.inited = true) :
    new O i n files strict s = match fresh O n s.next files strict { s with next := s.next + 1 } with | (.error e, s) => (.error e, s) | (.ok _, s') => (.ok s.next, s') := by
  have e := construct_eq O i n s.next files strict { s with next := s.next + 1 } h
  rw [← e]
  show (construct O i n s.next files strict >>= fun _ => pure s.next) { s with next := s.next + 1 } = _
  rw [bind_run]
  rcases construct O i n s.next files strict { s with next := s.next + 1 } with ⟨_ | _, _⟩ <;> rfl
theorem bind_get_pure {α β γ δ : Type} (m : EM (Mod ω V) α) (k : Mod ω V → γ) (f : γ → β) (t : α × β → EM (Mod ω V) δ) (s : Mod ω V) :
    ((do let r ← m; let x ← get k; pure (r, f x)) >>= t) s = (do let r ← m; let x ← get k; t (r, f x) : EM (Mod ω V) δ) s := by
  rw [bind_run, bind_run, bind_run]
  rcases m s with ⟨_ | _, _⟩ <;> rfl
theorem init_new (n : Nat) (files : Option (List V)) (s : Mod ω V) (h : files = none ∨ s.db = none) : init O n files s =
    (do let r ← new O (raise .modelFuel) n [] true
        let known ← get (·.known)
        each (fun f => do if ← O.isfile f then read O n r f true else pure ()) (match files with | none => known | some l => known ++ l)
        fun s => (.ok (), { s with maps := some r, db := some r }) : EM (Mod ω V) Unit) { s with inited := true } := by
  obtain ⟨heap, next, inited, db, maps, defaults, known, ext⟩ := s
  rcases files with _ | l
  · exact bind_get_pure _ _ (fun known => known) _ _
  · obtain rfl : db = none := h.resolve_left nofun
    exact bind_get_pure _ _ (fun known => known ++ l) _ _
theorem init_old (n : Nat) (l : List V) (r : Nat) (s : Mod ω V) (h : s.db = some r) : init O n (some l) s =
    (do each (fun f => do if ← O.isfile f then read O n r f true else pure ()) l
        fun s => (.ok (), { s with maps := some r, db := some r }) : EM (Mod ω V) Unit) { s with inited := true } := by
  obtain ⟨heap, next, inited, db, maps, defaults, known, ext⟩ := s
  obtain rfl : db = some r := h
  rfl
theorem init_iff (n : Nat) (files : Option (List V)) (s : Mod ω V) (out : Py Unit × Mod ω V) : InitIs O n files s out ↔ out = init O n files s := by
  have reads : ∀ (r : Nat) (files : List V) (s : Mod ω V),
      (∃ m, EachIs (fun f s out => Then (O.isfile f s) out fun b s => (b = true → ReadIs O n r f true s out) ∧ (b = false → out = (.ok (), s))) files s m ∧
        Then m out fun _ s => out = (.ok (), { s with maps := some r, db := some r })) ↔
      out = (do each (fun f => do if ← O.isfile f then read O n r f true else pure ()) files
                fun s => (.ok (), { s with maps := some r, db := some r }) : EM (Mod ω V) Unit) s := by
    intro r files s
    have : ∀ l s m, EachIs (fun f s out => Then (O.isfile f s) out fun b s => (b = true → ReadIs O n r f true s out) ∧ (b = false → out = (.ok (), s))) l s m ↔
        m = each (fun f => do if ← O.isfile f then read O n r f true else pure ()) l s :=
      each_iff fun f s m => then_iff fun b s => bool_iff (read_iff O _ _ _ _ _ _) Iff.rfl
    simp only [this, exists_eq_left]
    exact then_iff fun _ _ => Iff.rfl
  unfold InitIs
  dsimp only
  simp only [reads, fresh_iff, exists_eq_left]
  have made : ∀ (g : Nat → List V → EM (Mod ω V) Unit) (h : List V → List V), (Then (fresh O n s.next [] true { s with inited := true, next := s.next + 1 }) out fun _ s' => out = g s.next (h s'.known) s') ↔
      out = (do let r ← new O (raise .modelFuel) n [] true; let known ← get (·.known); g r (h known) : EM (Mod ω V) Unit) { s with inited := true } := by
    intro g h
    rw [bind_run, new_run O _ n [] true _ rfl]
    refine (then_iff (f := fun _ => (do let known ← get (·.known); g s.next (h known) : EM (Mod ω V) Unit)) fun _ _ => Iff.rfl).trans ?_
    rw [bind_run]
    dsimp only
    rcases fresh O n s.next [] true { s with inited := true, next := s.next + 1 } with ⟨_ | _, _⟩ <;> exact Iff.rfl
  let g := fun (r : Nat) (files : List V) => (do
    each (fun f => do if ← O.isfile f then read O n r f true else pure ()) files
    fun s => (.ok (), { s with maps := some r, db := some r }) : EM (Mod ω V) Unit)
  rcases files with _ | l
  · refine (⟨fun h => h.2 (.inl rfl), fun h => ⟨nofun, fun _ => h⟩⟩ : _ ↔ _).trans ((made g (· ++ [])).trans ?_)
    simp only [List.append_nil]
    exact Iff.of_eq (congrArg (out = ·) (init_new O n none s (.inl rfl)).symm)
  · rcases Option.eq_none_or_eq_some s.db with c | ⟨r, c⟩
    case inr =>
      refine (⟨fun h => h.1 l r rfl c, fun h => ⟨fun l' r' h1 h2 => by cases h1; cases c.symm.trans h2; exact h, fun h => (h.elim nofun fun h => absurd (c.symm.trans h) nofun)⟩⟩ : _ ↔ _).trans ?_
      exact Iff.of_eq (congrArg (out = ·) (init_old O n l r s c).symm)
    case inl =>
      refine (⟨fun h => h.2 (.inr c), fun h => ⟨fun _ _ _ h => absurd (c.symm.trans h) nofun, fun _ => h⟩⟩ : _ ↔ _).trans ((made g (· ++ l)).trans ?_)
      exact Iff.of_eq (congrArg (out = ·) (init_new O n (some l) s (.inr c)).symm)

/-- `MimeTypes(files, strict)`: `init()` first if the module is not inited. -/
def ConstructIs (n r : Nat) (files : List V) (strict : Bool) (s : Mod ω V) (out : Py Unit × Mod ω V) : Prop :=
  (s.inited = true → FreshIs O n r files strict s out) ∧
  (s.inited = false → ∃ m, InitIs O n none s m ∧ Then m out fun _ s => FreshIs O n r files strict s out)
theorem construct_iff (n r : Nat) (files : List V) (strict : Bool) (s : Mod ω V) (out : Py Unit × Mod ω V) :
    ConstructIs O n r files strict s out ↔ out = construct O (init O n none) n r files strict s := by
  unfold ConstructIs
  simp only [fresh_iff, init_iff, exists_eq_left]
  cases c : s.inited
  · refine (⟨fun h => h.2 rfl, fun h => ⟨nofun, fun _ => h⟩⟩ : _ ↔ _).trans ((then_iff (f := fun _ => fresh O n r files strict) fun _ _ => Iff.rfl).trans ?_)
    refine Iff.of_eq (congrArg (out = ·) ?_)
    unfold construct
    rw [bind_run (get _)]
    simp only [get, c]
    rfl
  · rw [construct_eq O _ n r files strict s c]
    exact ⟨fun h => h.1 rfl, fun h => ⟨fun _ => h, nofun⟩⟩

theorem init_db (n : Nat) (files : Option (List V)) (s s' : Mod ω V) (h : init O n files s = (.ok (), s')) : ∃ r, s'.db = some r := by
  have h := (init_iff O n files s _).2 h.symm
  have fin : ∀ (r : Nat) (m : Py Unit × Mod ω V), Then m (.ok (), s') (fun _ s => ((.ok (), s') : Py Unit × Mod ω V) = (.ok (), { s with maps := some r, db := some r })) → ∃ r, s'.db = some r := by
    rintro r ⟨e | u, t⟩ h
    · exact absurd (congrArg Prod.fst (h.1 e t rfl)) nofun
    · exact ⟨r, congrArg (fun x : Py Unit × Mod ω V => x.2.db) (h.2 u t rfl)⟩
  have two : files = none ∨ s.db = none → ∃ r, s'.db = some r := by
    intro c
    obtain ⟨⟨e | u, t⟩, _, h⟩ := h.2 c
    · exact absurd (congrArg Prod.fst (h.1 e t rfl)) nofun
    · obtain ⟨m, _, h⟩ := h.2 u t rfl
      exact fin _ m h
  rcases files with _ | l
  · exact two (.inl rfl)
  · rcases Option.eq_none_or_eq_some s.db with c | ⟨r, c⟩
    · exact two (.inr c)
    · obtain ⟨m, _, h⟩ := h.1 l r rfl c
      exact fin _ m h
/-- The method on the object in `_db`, after `init()` if there is none. -/
def OnDbIs {α : Type} (n : Nat) (P : Nat → Mod ω V → Py α × Mod ω V → Prop) (s : Mod ω V) (out : Py α × Mod ω V) : Prop :=
  (∀ r, s.db = some r → P r s out) ∧
  (s.db = none → ∃ m, InitIs O n none s m ∧ Then m out fun _ s => ∃ r, s.db = some r ∧ P r s out)
theorem onDb_iff {α : Type} {P : Nat → Mod ω V → Py α × Mod ω V → Prop} {f : Nat → EM (Mod ω V) α} (h : ∀ r s out, P r s out ↔ out = f r s) (n : Nat)
    (s : Mod ω V) (out : Py α × Mod ω V) : OnDbIs O n P s out ↔ out = onDb O n f s := by
  unfold OnDbIs
  simp only [h, init_iff, exists_eq_left]
  have after : ∀ (s : Mod ω V) r, s.db = some r → (do match ← get (·.db) with | some r => f r | none => raise (.named "AttributeError" "~") : EM (Mod ω V) α) s = f r s := by
    intro s r h
    rw [bind_run]; simp only [get, h]
  rcases Option.eq_none_or_eq_some s.db with c | ⟨r, c⟩
  · refine (⟨fun h => h.2 c, fun h => ⟨fun _ h' => absurd (c.symm.trans h') nofun, fun _ => h⟩⟩ : _ ↔ _).trans ?_
    have e : onDb O n f s = (init O n none >>= fun _ => (do match ← get (·.db) with | some r => f r | none => raise (.named "AttributeError" "~") : EM (Mod ω V) α)) s := by
      unfold onDb
      rw [bind_run (get _)]
      simp only [get, c]
      rfl
    rw [e, bind_run]
    cases i : init O n none s with
    | mk a t => cases a with
      | error e => exact ⟨fun h => h.1 e t rfl, fun h => ⟨by rintro _ _ ⟨⟩; exact h, nofun⟩⟩
      | ok u =>
        obtain ⟨r, hr⟩ := init_db O n none s t i
        dsimp only
        rw [after t r hr]
        refine ⟨fun h => ?_, fun h => ⟨nofun, by rintro _ _ ⟨⟩; exact ⟨r, hr, h⟩⟩⟩
        obtain ⟨r', h1, h2⟩ := h.2 u t rfl
        cases hr.symm.trans h1; exact h2
  · refine (⟨fun h => h.1 r c, fun h => ⟨fun _ h' => by cases c.symm.trans h'; exact h, fun h' => absurd (c.symm.trans h') nofun⟩⟩ : _ ↔ _).trans ?_
    refine Iff.of_eq (congrArg (out = ·) ?_)
    unfold onDb
    rw [bind_run (get _)]
    simp only [get, c]
    exact (after s r c).symm

/-- None if the file cannot be opened, an OSError; else a new object reads it, and is the result; the file is closed. -/
def ReadMimeTypesIs (n : Nat) (file : V) (s : Mod ω V) (out : Py (Option Nat) × Mod ω V) : Prop :=
  (∀ e s', O.open_ file s = (.error e, s') → (O.isOS e = true → out = (.ok none, s')) ∧ (O.isOS e = false → out = (.error e, s'))) ∧
  ∀ fp s', O.open_ file s = (.ok fp, s') → ∃ m, (∃ m1, ConstructIs O n s'.next [] true { s' with next := s'.next + 1 } m1 ∧ Then m1 m fun _ t =>
    ∃ m2, ReadfpIs O s'.next fp true n t m2 ∧ Then m2 m fun _ t => m = (.ok (some s'.next), t)) ∧ ClosedIs O fp m out
theorem readMimeTypes_iff (n : Nat) (file : V) (s : Mod ω V) (out : Py (Option Nat) × Mod ω V) : ReadMimeTypesIs O n file s out ↔ out = readMimeTypes O n file s := by
  unfold ReadMimeTypesIs readMimeTypes
  simp only [construct_iff, readfp_iff, exists_eq_left]
  rcases O.open_ file s with ⟨e | fp, t⟩
  · refine (⟨fun h => h.1 e t rfl, fun h => ⟨by rintro _ _ ⟨⟩; exact h, nofun⟩⟩ : _ ↔ _).trans ?_
    show _ ↔ out = if O.isOS e then (.ok none, t) else (.error e, t)
    cases O.isOS e
    · exact ⟨fun h => h.2 rfl, fun h => ⟨nofun, fun _ => h⟩⟩
    · exact ⟨fun h => h.1 rfl, fun h => ⟨fun _ => h, nofun⟩⟩
  · refine (⟨fun h => h.2 fp t rfl, fun h => ⟨nofun, by rintro _ _ ⟨⟩; exact h⟩⟩ : _ ↔ _).trans ?_
    have e : ∀ m : Py (Option Nat) × Mod ω V, (Then (construct O (init O n none) n t.next [] true { t with next := t.next + 1 }) m fun _ t' =>
        Then (readfp O n t.next fp true t') m fun _ t' => m = (.ok (some t.next), t')) ↔
        m = (do let r ← new O (init O n none) n [] true; readfp O n r fp true; pure (some r) : EM (Mod ω V) (Option Nat)) t := by
      intro m
      refine (then_iff (f := fun _ => (do readfp O n t.next fp true; pure (some t.next) : EM (Mod ω V) (Option Nat))) fun _ _ => then_iff fun _ _ => Iff.rfl).trans ?_
      refine Iff.of_eq (congrArg (m = ·) ?_)
      rw [bind_run, bind_run (new O (init O n none) n [] true)]
      have e1 : new O (init O n none) n [] true t = (construct O (init O n none) n t.next [] true >>= fun _ => pure t.next) { t with next := t.next + 1 } := rfl
      rw [e1, bind_run (construct O (init O n none) n t.next [] true)]
      rcases construct O (init O n none) n t.next [] true { t with next := t.next + 1 } with ⟨_ | _, _⟩ <;> rfl
    simp only [e, exists_eq_left]
    exact closed_iff O fp _ t out

/-! ### The command line -/

def LineExtIs (n : Nat) (strict : Bool) (t : Str) (s : Mod ω V) (out : Py Str × Mod ω V) : Prop :=
  ∃ m, OnDbIs O n (fun r => GuessExtIs O r t strict) s m ∧ Then m out fun g s =>
    (g = none ∨ g = some [] → out = (.ok (cs "error: unknown type " ++ t), s)) ∧ ∀ e, g = some e → e ≠ [] → out = (.ok e, s)
theorem lineExt_iff (n : Nat) (strict : Bool) (t : Str) (s : Mod ω V) (out : Py Str × Mod ω V) : LineExtIs O n strict t s out ↔ out = lineExt O n strict t s := by
  unfold LineExtIs
  have h := fun m => onDb_iff O (P := fun r => GuessExtIs O r t strict) (fun r => guessExt_iff O r t strict) n s m
  simp only [h, exists_eq_left]
  refine then_iff fun g s => ?_
  rcases g with _ | e
  · exact ⟨fun h => h.1 (.inl rfl), fun h => ⟨fun _ => h, nofun⟩⟩
  · by_cases c : e = []
    · subst c; exact ⟨fun h => h.1 (.inr rfl), fun h => ⟨fun _ => h, by rintro _ ⟨⟩ h; exact absurd rfl h⟩⟩
    · show _ ↔ out = (.ok (if e ≠ [] then e else _), s)
      rw [ite_eq_left c]
      exact ⟨fun h => h.2 e rfl c, fun h => ⟨by rintro (h | h) <;> cases h; exact absurd rfl c, by rintro _ ⟨⟩ _; exact h⟩⟩
def LineTypeIs (n : Nat) (strict : Bool) (t : Str) (s : Mod ω V) (out : Py Str × Mod ω V) : Prop :=
  ∃ m, OnDbIs O n (fun r => GuessTypeIs O n r (O.str t) strict) s m ∧ Then m out fun g s =>
    (g.1 = none ∨ g.1 = some [] → out = (.ok (cs "error: media type unknown for " ++ t), s)) ∧
    ∀ e, g.1 = some e → e ≠ [] → out = (.ok (cs "type: " ++ e ++ cs " encoding: " ++ g.2.getD (cs "None")), s)
theorem lineType_iff (n : Nat) (strict : Bool) (t : Str) (s : Mod ω V) (out : Py Str × Mod ω V) : LineTypeIs O n strict t s out ↔ out = lineType O n strict t s := by
  unfold LineTypeIs
  have h := fun m => onDb_iff O (P := fun r => GuessTypeIs O n r (O.str t) strict) (fun r => guessType_iff O n r (O.str t) strict) n s m
  simp only [h, exists_eq_left]
  refine then_iff fun g s => ?_
  rcases g with ⟨_ | e, c⟩
  · exact ⟨fun h => h.1 (.inl rfl), fun h => ⟨fun _ => h, nofun⟩⟩
  · by_cases c : e = []
    · subst c; exact ⟨fun h => h.1 (.inr rfl), fun h => ⟨fun _ => h, by rintro _ ⟨⟩ h; exact absurd rfl h⟩⟩
    · show _ ↔ out = (.ok (if e ≠ [] then _ else _), s)
      rw [ite_eq_left c]
      exact ⟨fun h => h.2 e rfl c, fun h => ⟨by rintro (h | h) <;> cases h; exact absurd rfl c, by rintro _ ⟨⟩ _; exact h⟩⟩
/-- A line for each type, in order; the first exception ends it. -/
def MainIs (n : Nat) (s : Mod ω V) (out : Py (List Str) × Mod ω V) : Prop :=
  Then (O.parseArgs s) out fun p s => (p.1 = true → MapIs (LineExtIs O n (!p.2.1)) p.2.2 s out) ∧ (p.1 = false → MapIs (LineTypeIs O n (!p.2.1)) p.2.2 s out)
theorem main_iff (n : Nat) (s : Mod ω V) (out : Py (List Str) × Mod ω V) : MainIs O n s out ↔ out = main O n s := by
  unfold MainIs
  have h1 := fun b l s out => map_iff (fun t s out => lineExt_iff O n b t s out) l s out
  have h2 := fun b l s out => map_iff (fun t s out => lineType_iff O n b t s out) l s out
  simp only [h1, h2]
  refine then_iff fun p s => ?_
  obtain ⟨x, l, ts⟩ := p
  cases x
  · exact ⟨fun h => h.2 rfl, fun h => ⟨nofun, fun _ => h⟩⟩
  · exact ⟨fun h => h.1 rfl, fun h => ⟨fun _ => h, nofun⟩⟩
end
end PyLean.CoreLibs.MimeMod
