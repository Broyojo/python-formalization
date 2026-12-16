import PyLean.UnicodeObj.FormatStrTwinBase

/-!
`str.format` (Objects/stringlib/unicode_format.h) against its pure-Python twin `string.Formatter`
(Lib/string/__init__.py:206-323, the `TextLibs.StringMod` model with every method the default one),
CPython 3.15.2.

`string.Formatter().format(s, *args, **kwargs)` is built on `_string.formatter_parser` (the items of
`formatteriter_next`) and `_string.formatter_field_name_split`, and does the numbering, the lookups,
the conversions and the nesting in Python. The C code does them itself.
-/

namespace PyLean.UnicodeObj

open PyLean
open PyLean.TextLibs.StringMod (FB FKey FS AutoIdx FSelf PRun fFormat fVformat fVformatI vfLoop parserRun
  fnsFirst fnsRest renumber decStr walkRest fGetField fGetValue fConvertField fFormatField fCheckUnused
  fParse defaultSelf buildSelf baseDefault defaultVI addKey errManualToAuto errAutoToManual)

def recErr : PyExc := .valueError "Max string recursion exceeded"

/-- The keyword arguments of `str.format(**kwargs)`: none, or the dict. -/
def kwOf (kwargs : List (Str × GObj)) : Option KwMap :=
  if kwargs.isEmpty then Option.none else some (dictKw kwargs)

/-- The two exceptions the twins word differently: a positional index past the end of `args`
(`get_field_object` rewrites the `IndexError`, `Formatter.get_value` lets `args[key]` raise its
own), and an unknown conversion (`do_conversion` writes a character outside 33..126 in hex,
`Formatter.convert_field` writes it as it is). -/
def TwinErr (e1 e2 : PyExc) : Prop :=
  e1 = e2 ∨
  (∃ n : Nat, e1 = .indexError s!"Replacement index {n} out of range for positional args tuple" ∧
    e2 = .indexError "tuple index out of range") ∨
  (∃ c : Nat, e1 = unknownConversion c ∧ e2 = .valueError ("Unknown conversion specifier " ++ toLeanString [c]))

def Rel {α β : Type} (P : α → β → Prop) : Py α → Py β → Prop
  | .ok a, .ok b => P a b
  | .error e1, .error e2 => TwinErr e1 e2
  | _, _ => False

/-- `str.format`'s result and `Formatter`'s: the same text, or the same exception up to
`TwinErr`. -/
def TwinRel (c p : Py Str) : Prop := Rel (· = ·) c p

/-- `Rel`, or the C side raised `Max string recursion exceeded` and `b` holds. -/
def RelR (b : Prop) {α β : Type} (P : α → β → Prop) (x : Py α) (y : Py β) : Prop :=
  (x = .error recErr ∧ b) ∨ Rel P x y

theorem relR_bind {b : Prop} {α β γ δ : Type} {P : α → β → Prop} {Q : γ → δ → Prop} {x : Py α} {y : Py β}
    {f : α → Py γ} {g : β → Py δ} (h : RelR b P x y) (hf : ∀ a b', P a b' → RelR b Q (f a) (g b')) :
    RelR b Q (x >>= f) (y >>= g) := by
  rcases h with ⟨rfl, hb⟩ | h
  · left; exact ⟨rfl, hb⟩
  · cases x with
    | error e =>
      cases y with
      | error e' => right; exact h
      | ok b => exact absurd h id
    | ok a =>
      cases y with
      | error e' => exact absurd h id
      | ok b => exact hf a b h

theorem relR_mono {b b' : Prop} {α β : Type} {P Q : α → β → Prop} {x : Py α} {y : Py β} (h : RelR b P x y)
    (hPQ : ∀ a b, P a b → Q a b) (hbb : b → b') : RelR b' Q x y := by
  rcases h with h | h
  · left; exact ⟨h.1, hbb h.2⟩
  · right
    cases x <;> cases y <;> simp only [Rel] at h ⊢
    · exact h
    · exact hPQ _ _ h

theorem relR_eq {b : Prop} {α : Type} {P : α → α → Prop} (hP : ∀ a, P a a) (x : Py α) : RelR b P x x := by
  right; cases x
  · exact Or.inl rfl
  · exact hP _

theorem relR_err {b : Prop} {α β : Type} {P : α → β → Prop} (e : PyExc) (y : Py β) (h : y = .error e) :
    RelR b P (.error e : Py α) y := by
  subst h; right; exact Or.inl rfl

/-- The numbering states: C's `AutoNumber` and `Formatter`'s `auto_arg_index`. -/
def AR (st : FSt) (ai : AutoIdx) : Prop :=
  (st.an = .init ∧ st.n = 0 ∧ ai = .idx 0) ∨ (st.an = .auto ∧ 1 ≤ st.n ∧ ai = .idx st.n) ∨
  (st.an = .manual ∧ ai = .off)

/-! ## The Python steps of a field -/

/-- `_vformat`'s steps from the field name to the object: the first part, the numbering, then
`self.get_field`. -/
def pyPre (self : FSelf GObj) (args kwargs : GObj) (fn : Str) (ai : AutoIdx) : Py (GObj × AutoIdx × FKey) :=
  fnsFirst fn >>= fun first => renumber first fn ai >>= fun p =>
    self.getField p.1 args kwargs >>= fun q => .ok (q.1, p.2, q.2)

theorem vfLoop_field (self : FSelf GObj) (args kwargs : GObj) (depth : Int) (lit fn : Str)
    (sp cv : Option Str) (rest : List PyLean.TextLibs.StringMod.Item) (stop : Option PyExc)
    (res : List Str) (ai : AutoIdx) (used : List FKey) :
    vfLoop self args kwargs depth ((lit, some fn, sp, cv) :: rest) stop res ai used =
      (pyPre self args kwargs fn ai >>= fun p =>
       self.convertField p.1 cv >>= fun obj' =>
       self.vformatI (FS.ofOpt sp) args kwargs (addKey used p.2.2) (depth - 1) p.2.1 >>= fun q =>
       self.formatField obj' q.1 >>= fun text =>
       vfLoop self args kwargs depth rest stop ((if lit ≠ [] then res ++ [lit] else res) ++ [text]) q.2.1 q.2.2) := by
  simp only [vfLoop, pyPre, bind, Except.bind]
  rcases fnsFirst fn with e | first
  · rfl
  · dsimp only
    rcases renumber first fn ai with e | ⟨fn', ai'⟩
    · rfl
    · dsimp only
      rcases self.getField fn' args kwargs with e | ⟨obj, k⟩
      · rfl
      · rfl

/-! ## The lookup -/

theorem dictKw_last (kwargs : List (Str × GObj)) (keys : List Str) (first : Str) :
    dictKw kwargs (keys ++ [first]) = getitemG (.dict kwargs) (.name first) := by
  simp only [dictKw, List.getLastD_eq_getLast?, List.getLast?_append, List.getLast?_singleton,
    Option.some_or, Option.getD_some]
  rfl

theorem tw_append_all (p : Nat → Bool) (a b : List Nat) (h : ∀ c ∈ a, p c = true) :
    (a ++ b).takeWhile p = a ++ b.takeWhile p ∧ (a ++ b).dropWhile p = b.dropWhile p := by
  induction a with
  | nil => simp
  | cons x t ih =>
    have hx := h x List.mem_cons_self
    obtain ⟨i1, i2⟩ := ih (fun c hc => h c (List.mem_cons_of_mem _ hc))
    simp [List.takeWhile_cons, List.dropWhile_cons, hx, i1, i2]

/-- `Formatter.get_field` on `str(n)` followed by a field name whose first part is empty: the int
`n`, then the walk of the rest. -/
theorem getField_auto (args kwargs : GObj) (n : Nat) (hn : n ≤ ssizeMax) (fn : Str)
    (hf : fn.takeWhile (fun c => !isFieldStop c) = []) :
    fGetField fbU (baseDefault fbU) (decStr n ++ fn) args kwargs =
      (fbU.getitem args (.int n) >>= fun obj =>
        walkRest fbU ((fn.dropWhile (fun c => !isFieldStop c)).length + 1) obj
          (fn.dropWhile (fun c => !isFieldStop c)) >>= fun obj => .ok (obj, FKey.int n)) := by
  obtain ⟨t1, t2⟩ := tw_append_all (fun c => !isFieldStop c) (decStr n) fn (decStr_notStop n)
  rw [hf, List.append_nil] at t1
  have h1 : fnsFirst (decStr n ++ fn) = .ok (.int n) := by
    simp [fnsFirst, t1, fieldInteger_decStr n hn, bind, Except.bind]
  have h2 : fnsRest (decStr n ++ fn) = fn.dropWhile (fun c => !isFieldStop c) := t2
  simp only [fGetField, h1, h2, bind, Except.bind]
  rfl

/-- `Formatter.get_field` on a field name whose first part reads as `k`. -/
theorem getField_first (args kwargs : GObj) (fn : Str) (k : FKey)
    (hk : fnsFirst fn = .ok k) :
    fGetField fbU (baseDefault fbU) fn args kwargs =
      (fGetValue fbU k args kwargs >>= fun obj =>
        walkRest fbU ((fn.dropWhile (fun c => !isFieldStop c)).length + 1) obj
          (fn.dropWhile (fun c => !isFieldStop c)) >>= fun obj => .ok (obj, k)) := by
  simp only [fGetField, hk, bind, Except.bind]
  rfl

/-- `get_field_object` against `Formatter`'s numbering and `get_field`, for every field name and
every pair of numbering states that correspond. -/
theorem field_twin (b : Prop) (args : List GObj) (kwargs : List (Str × GObj)) (fn : Str) (st : FSt) (ai : AutoIdx)
    (hR : AR st ai) (hn : st.n ≤ ssizeMax) :
    RelR b (fun (a : GObj × FSt) (b : GObj × AutoIdx × FKey) => a.1 = b.1 ∧ AR a.2 b.2.1 ∧ a.2.n ≤ st.n + 1)
      (getFieldObject fn (some args) (kwOf kwargs) st)
      (pyPre (buildSelf fbU (baseDefault fbU)) (.tuple args) (.dict kwargs) fn ai) := by
  have hgf : (buildSelf fbU (baseDefault fbU)).getField = fGetField fbU (baseDefault fbU) := rfl
  simp only [pyPre, hgf]
  generalize hfirst : fn.takeWhile (fun c => !isFieldStop c) = first
  generalize hrest : fn.dropWhile (fun c => !isFieldStop c) = rest
  rcases hfi : fieldInteger first with e | idx0
  · -- `Too many decimal digits`: both raise it before anything else
    have hc : fieldNameSplit fn st = .error e := by
      simp [fieldNameSplit, hfirst, hfi, bind, Except.bind]
    have hp : fnsFirst fn = .error e := by simp [fnsFirst, hfirst, hfi, bind, Except.bind]
    simp only [getFieldObject, hc, hp, bind, Except.bind]
    exact relR_err e _ rfl
  · by_cases hempty : first = []
    · -- an empty first part: automatic numbering
      subst hempty
      have hi : idx0 = Option.none := by
        have : fieldInteger [] = .ok Option.none := rfl
        rw [this] at hfi; cases hfi; rfl
      subst hi
      have hp : fnsFirst fn = .ok (.str []) := by simp [fnsFirst, hfirst, hfi, bind, Except.bind]
      rcases hR with ⟨ha, hn0, rfl⟩ | ⟨ha, hn1, rfl⟩ | ⟨ha, rfl⟩
      · have hc : fieldNameSplit fn st = .ok ([], some st.n, rest, { st with an := .auto, n := st.n + 1 }) := by
          simp [fieldNameSplit, hfirst, hrest, hfi, ha, autonumberStateError, bind, Except.bind, pure, Except.pure]
        have hr : renumber (.str []) fn (.idx 0) = .ok (decStr 0 ++ fn, .idx 1) := rfl
        have hg := getField_auto (.tuple args) (.dict kwargs) 0 (by decide) fn hfirst
        simp only [getFieldObject, hc, hp, hr, hg, hrest, bind, Except.bind, ← walk_eq]
        have hgi : fbU.getitem (.tuple args) (.int ((0 : Nat) : Int)) = getitemG (.tuple args) (.idx 0) := rfl
        rw [hgi, hn0]
        simp only [getitemG]
        rcases args[0]? with _ | x
        · right; exact Or.inr (Or.inl ⟨0, rfl, rfl⟩)
        · simp only
          rcases walkField (rest.length + 1) x rest with e | o
          · exact relR_err e _ rfl
          · right; refine ⟨rfl, Or.inr (Or.inl ⟨rfl, by simp, rfl⟩), by simp⟩
      · have hc : fieldNameSplit fn st = .ok ([], some st.n, rest, { st with an := .auto, n := st.n + 1 }) := by
          simp [fieldNameSplit, hfirst, hrest, hfi, ha, autonumberStateError, bind, Except.bind, pure, Except.pure]
        have hr : renumber (.str []) fn (.idx st.n) = .ok (decStr st.n ++ fn, .idx (st.n + 1)) := rfl
        have hg := getField_auto (.tuple args) (.dict kwargs) st.n hn fn hfirst
        simp only [getFieldObject, hc, hp, hr, hg, hrest, bind, Except.bind, ← walk_eq]
        have hgi : fbU.getitem (.tuple args) (.int (st.n : Int)) = getitemG (.tuple args) (.idx st.n) := by
          simp [fbU]
        rw [hgi]
        simp only [getitemG]
        rcases args[st.n]? with _ | x
        · right; exact Or.inr (Or.inl ⟨st.n, rfl, rfl⟩)
        · simp only
          rcases walkField (rest.length + 1) x rest with e | o
          · exact relR_err e _ rfl
          · right; refine ⟨rfl, Or.inr (Or.inl ⟨rfl, by simp, rfl⟩), by simp⟩
      · have hc : fieldNameSplit fn st = .error errManualToAuto := by
          simp [fieldNameSplit, hfirst, hrest, hfi, ha, autonumberStateError, bind, Except.bind,
            errManualToAuto]
        have hr : renumber (.str []) fn .off = .error errManualToAuto := rfl
        simp only [getFieldObject, hc, hp, hr, bind, Except.bind]
        exact relR_err _ _ rfl
    · have hne : first.isEmpty = false := by cases first <;> simp_all
      rcases idx0 with _ | k
      · -- a name: the mapping, the numbering untouched
        have hc : fieldNameSplit fn st = .ok (first, Option.none, rest, st) := by
          simp [fieldNameSplit, hfirst, hrest, hfi, hne, bind, Except.bind, pure, Except.pure]
        have hp : fnsFirst fn = .ok (.str first) := by simp [fnsFirst, hfirst, hfi, bind, Except.bind]
        have hr : renumber (.str first) fn ai = .ok (fn, ai) := by
          cases first with
          | nil => exact absurd rfl hempty
          | cons _ _ => rfl
        have hg := getField_first (.tuple args) (.dict kwargs) fn (.str first) hp
        simp only [getFieldObject, hc, hp, hr, hg, hrest, bind, Except.bind, ← walk_eq]
        have hgi : fGetValue fbU (.str first) (.tuple args) (.dict kwargs) = getitemG (.dict kwargs) (.name first) := rfl
        rw [hgi]
        by_cases hkw : kwargs.isEmpty = true
        · have hk : kwOf kwargs = Option.none := by simp [kwOf, hkw]
          have hnil : kwargs = [] := by cases kwargs <;> simp_all
          subst hnil
          simp only [hk, getitemG, List.lookup]
          exact relR_err _ _ rfl
        · have hk : kwOf kwargs = some (dictKw kwargs) := by simp [kwOf, hkw]
          simp only [hk, dictKw_last]
          rcases getitemG (.dict kwargs) (.name first) with e | x
          · exact relR_err e _ rfl
          · simp only
            rcases walkField (rest.length + 1) x rest with e | o
            · exact relR_err e _ rfl
            · right; exact ⟨rfl, hR, by simp⟩
      · -- a number: manual numbering
        have hp : fnsFirst fn = .ok (.int k) := by simp [fnsFirst, hfirst, hfi, bind, Except.bind]
        rcases hR with ⟨ha, hn0, rfl⟩ | ⟨ha, hn1, rfl⟩ | ⟨ha, rfl⟩
        · have hc : fieldNameSplit fn st = .ok (first, some k, rest, { st with an := .manual }) := by
            simp [fieldNameSplit, hfirst, hrest, hfi, hne, ha, autonumberStateError, bind, Except.bind,
              pure, Except.pure]
          have hr : renumber (.int k) fn (.idx 0) = .ok (fn, .off) := rfl
          have hg := getField_first (.tuple args) (.dict kwargs) fn (.int k) hp
          simp only [getFieldObject, hc, hp, hr, hg, hrest, bind, Except.bind, ← walk_eq]
          have hgi : fGetValue fbU (.int k) (.tuple args) (.dict kwargs) = getitemG (.tuple args) (.idx k) := by
            simp [fGetValue, fbU]
          rw [hgi]
          simp only [getitemG]
          rcases args[k]? with _ | x
          · right; exact Or.inr (Or.inl ⟨k, rfl, rfl⟩)
          · simp only
            rcases walkField (rest.length + 1) x rest with e | o
            · exact relR_err e _ rfl
            · right; exact ⟨rfl, Or.inr (Or.inr ⟨rfl, rfl⟩), by simp⟩
        · have hc : fieldNameSplit fn st = .error errAutoToManual := by
            simp [fieldNameSplit, hfirst, hrest, hfi, hne, ha, autonumberStateError, bind, Except.bind,
              errAutoToManual]
          obtain ⟨m, hm⟩ : ∃ m, st.n = m + 1 := ⟨st.n - 1, by omega⟩
          have hr : renumber (.int k) fn (.idx st.n) = .error errAutoToManual := by rw [hm]; rfl
          simp only [getFieldObject, hc, hp, hr, bind, Except.bind]
          exact relR_err _ _ rfl
        · have hc : fieldNameSplit fn st = .ok (first, some k, rest, { st with an := .manual }) := by
            simp [fieldNameSplit, hfirst, hrest, hfi, hne, ha, autonumberStateError, bind, Except.bind,
              pure, Except.pure]
          have hr : renumber (.int k) fn .off = .ok (fn, .off) := rfl
          have hg := getField_first (.tuple args) (.dict kwargs) fn (.int k) hp
          simp only [getFieldObject, hc, hp, hr, hg, hrest, bind, Except.bind, ← walk_eq]
          have hgi : fGetValue fbU (.int k) (.tuple args) (.dict kwargs) = getitemG (.tuple args) (.idx k) := by
            simp [fGetValue, fbU]
          rw [hgi]
          simp only [getitemG]
          rcases args[k]? with _ | x
          · right; exact Or.inr (Or.inl ⟨k, rfl, rfl⟩)
          · simp only
            rcases walkField (rest.length + 1) x rest with e | o
            · exact relR_err e _ rfl
            · right; exact ⟨rfl, Or.inr (Or.inr ⟨rfl, rfl⟩), by simp⟩


/-! ## The conversion -/

/-- `do_conversion` against `Formatter.convert_field` on what `formatteriter_next` reports for
the conversion (`None` for none, else the character). -/
theorem conv_twin (b : Prop) (obj : GObj) (conv : Nat) :
    RelR b (· = ·) (convStep obj conv) (fConvertField fbU obj (if conv == 0 then Option.none else some [conv])) := by
  by_cases h0 : conv = 0
  · subst h0
    right; rfl
  · have h0' : (conv == 0) = false := by simpa using h0
    have h0'' : (conv != 0) = true := by simpa using h0
    simp only [convStep, h0', h0'', ↓reduceIte, Bool.false_eq_true, fConvertField, doConversion]
    by_cases h115 : conv = 115
    · subst h115; exact relR_eq (fun _ => rfl) _
    · by_cases h114 : conv = 114
      · subst h114; exact relR_eq (fun _ => rfl) _
      · by_cases h97 : conv = 97
        · subst h97; exact relR_eq (fun _ => rfl) _
        · have e1 : (conv == 114) = false := by simpa using h114
          have e2 : (conv == 115) = false := by simpa using h115
          have e3 : (conv == 97) = false := by simpa using h97
          have f1 : ¬ ([conv] = [115]) := by simpa using h115
          have f2 : ¬ ([conv] = [114]) := by simpa using h114
          have f3 : ¬ ([conv] = [97]) := by simpa using h97
          simp only [e1, e2, e3, f1, f2, f3, Bool.false_eq_true, ↓reduceIte]
          right; exact Or.inr (Or.inr ⟨conv, rfl, rfl⟩)

/-! ## The levels of `Formatter` -/

/-- `Formatter()` with its own `get_field`. -/
def withFieldU : FSelf GObj := { baseDefault fbU with getField := fGetField fbU (baseDefault fbU) }

/-- `Formatter()` as `_vformat` sees itself with `k` levels of fuel left. -/
def selfK (k : Nat) : FSelf GObj := { withFieldU with vformatI := defaultVI withFieldU k }

theorem selfK_vformatI (k : Nat) (fs : FS) (args kwargs : GObj) (used : List FKey) (d : Int) (ai : AutoIdx) :
    (selfK (k + 1)).vformatI fs args kwargs used d ai = fVformatI (selfK k) fs args kwargs used d ai := rfl

/-- A spec with no brace expands to itself, at every depth from 0. -/
theorem plain_spec (k : Nat) (spec : Str) (args kwargs : GObj) (used : List FKey) (d : Int) (ai : AutoIdx)
    (hd : 0 ≤ d) (hs : ∀ c ∈ spec, c ≠ 123 ∧ c ≠ 125) :
    fVformatI (selfK k) (.str spec) args kwargs used d ai = .ok (spec, ai, used) := by
  have hnd : ¬ d < 0 := by omega
  have hp : (selfK k).parse (.str spec) = .ok (parserRun (spec.length + 1) spec) := rfl
  simp only [fVformatI, hnd, ↓reduceIte, hp, bind, Except.bind]
  cases spec with
  | nil => rfl
  | cons c t =>
    have hb : ∀ x ∈ c :: t, (!isBrace x) = true := by
      intro x hx
      have := hs x hx
      simp [isBrace, this.1, this.2]
    have hm := markup_plain (c :: t) (by simp) hb
    have hnil : markupNext [] = .ok Option.none := rfl
    have hr : parserRun ((c :: t).length + 1) (c :: t) = ⟨[(c :: t, Option.none, Option.none, Option.none)], Option.none⟩ := by
      simp only [List.length_cons, parserRun, hm]
      simp [hnil, parserItem]
    rw [hr]
    simp [vfLoop]

/-! ## The `{` a field spends -/

/-- The number of `{` in a string. -/
abbrev nOpen (s : List Nat) : Nat := s.count 123

theorem count_dw_le (p : Nat → Bool) (l : List Nat) : nOpen (l.dropWhile p) ≤ nOpen l :=
  (List.dropWhile_suffix p).sublist.count_le 123

theorem count_tail2 (a b : Nat) (r : List Nat) : nOpen r ≤ nOpen (a :: b :: r) :=
  ((List.sublist_cons_self _ _).trans (List.sublist_cons_self _ _)).count_le 123

theorem specScan_cnt : ∀ (l : List Nat) (c : Nat) (acc : Str) (e : Bool) (sp : Str) (e' : Bool) (r : List Nat),
    specScan l c acc e = .ok (sp, e', r) →
    nOpen sp + nOpen r ≤ nOpen l + nOpen acc ∧ nOpen acc ≤ nOpen sp ∧ (e' = true → e = true ∨ nOpen acc < nOpen sp)
  | [], _, _, _, _, _, _, h => by simp [specScan] at h
  | x :: t, c, acc, e, sp, e', r, h => by
    simp only [specScan] at h
    by_cases h1 : x = 123
    · subst h1
      simp only [beq_self_eq_true, ↓reduceIte] at h
      obtain ⟨a1, a2, _⟩ := specScan_cnt t _ _ _ _ _ _ h
      simp only [nOpen, List.count_append, List.count_cons, List.count_nil, beq_self_eq_true, ↓reduceIte] at a1 a2 ⊢
      exact ⟨by omega, by omega, fun _ => Or.inr (by omega)⟩
    · have hx : (x == 123) = false := by simpa using h1
      simp only [hx, Bool.false_eq_true, ↓reduceIte] at h
      have hc : ∀ a : Str, nOpen (a ++ [x]) = nOpen a := by
        intro a; simp [nOpen, List.count_append, List.count_cons, hx]
      have ht : nOpen (x :: t) = nOpen t := by simp [nOpen, List.count_cons, hx]
      rw [ht]
      split at h
      · split at h
        · simp only [Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact ⟨by omega, Nat.le_refl _, fun h => Or.inl h⟩
        · obtain ⟨a1, a2, a3⟩ := specScan_cnt t _ _ _ _ _ _ h
          rw [hc] at a1 a2 a3; exact ⟨a1, a2, a3⟩
      · obtain ⟨a1, a2, a3⟩ := specScan_cnt t _ _ _ _ _ _ h
        rw [hc] at a1 a2 a3; exact ⟨a1, a2, a3⟩

theorem fieldNameScan_cnt : ∀ (fuel : Nat) (l : List Nat) (acc : Str) (c0 : Nat) (name : Str) (c : Nat)
    (rest : List Nat), fieldNameScan fuel l acc c0 = .ok (name, c, rest) → nOpen rest ≤ nOpen l
  | 0, _, _, _, _, _, _, h => by simp [fieldNameScan] at h
  | _ + 1, [], _, _, _, _, _, h => by
    simp only [fieldNameScan, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, -, rfl⟩ := h; exact Nat.le_refl _
  | fuel + 1, x :: t, acc, c0, name, c, rest, h => by
    have ht : nOpen t ≤ nOpen (x :: t) := (List.sublist_cons_self x t).count_le 123
    simp only [fieldNameScan] at h
    split at h
    · cases h
    · split at h
      · have := fieldNameScan_cnt fuel _ _ _ _ _ _ h
        have := count_dw_le (· != 93) t
        omega
      · split at h
        · simp only [Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨-, -, rfl⟩ := h; exact ht
        · have := fieldNameScan_cnt fuel _ _ _ _ _ _ h
          omega

/-- A field's spec and what follows hold no more `{` than the field's text, and a spec that asks
for expanding holds one. -/
theorem parseField_cnt {t : List Nat} {f : MField} {r : List Nat} (h : parseField t = .ok (f, r)) :
    nOpen (f.spec.getD []) + nOpen r ≤ nOpen t ∧ (f.expand = true → 1 ≤ nOpen (f.spec.getD [])) := by
  have z : nOpen ([] : Str) = 0 := rfl
  unfold parseField at h
  revert h
  rcases hs : fieldNameScan (t.length + 1) t [] 0 with e | ⟨name, c, rest⟩
  · intro h; cases h
  · intro h
    simp only [bind, Except.bind] at h
    have hst := fieldNameScan_cnt _ _ _ _ _ _ _ hs
    by_cases c33 : c == 33
    · rw [if_pos c33] at h
      rcases rest with _ | ⟨conv, _ | ⟨c2, r2⟩⟩
      · cases h
      · simp only at h
        revert h
        rcases hp : specScan [] 1 [] false with e | v
        · intro h; cases h
        · simp [specScan] at hp
      · simp only at h
        have h2 := count_tail2 conv c2 r2
        split at h
        · simp only [Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          dsimp only
          rw [Option.getD_none, z]
          exact ⟨by omega, fun h => nomatch h⟩
        · split at h
          · cases h
          · revert h
            rcases hp : specScan r2 1 [] false with e | ⟨sp, ex, r'⟩
            · intro h; cases h
            · intro h
              simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              obtain ⟨a1, -, a3⟩ := specScan_cnt _ _ _ _ _ _ _ hp
              dsimp only
              rw [Option.getD_some]
              rw [z] at a1 a3
              refine ⟨by omega, fun hx => ?_⟩
              rcases a3 hx with h | h
              · cases h
              · omega
    · rw [if_neg c33] at h
      by_cases c58 : c == 58
      · rw [if_pos c58] at h
        revert h
        rcases hp : specScan rest 1 [] false with e | ⟨sp, ex, r'⟩
        · intro h; cases h
        · intro h
          simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨a1, -, a3⟩ := specScan_cnt _ _ _ _ _ _ _ hp
          dsimp only
          rw [Option.getD_some]
          rw [z] at a1 a3
          refine ⟨by omega, fun hx => ?_⟩
          rcases a3 hx with h | h
          · cases h
          · omega
      · rw [if_neg c58] at h
        split at h
        · cases h
        · simp only [Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          dsimp only
          rw [Option.getD_none, z]
          exact ⟨by omega, fun h => nomatch h⟩

/-- What one step of `MarkupIterator_next` spends: a field spends its `{`, its spec's and its
own. -/
theorem markupNext_cnt {s lit rest : Str} {f : Option MField}
    (h : markupNext s = .ok (some (lit, f, rest))) :
    nOpen rest ≤ nOpen s ∧ ∀ g, f = some g → 1 + nOpen (g.spec.getD []) + nOpen rest ≤ nOpen s ∧
      (g.expand = true → 1 ≤ nOpen (g.spec.getD [])) := by
  unfold markupNext at h
  by_cases he : s.isEmpty = true
  · simp [he, pure, Except.pure] at h
  · simp only [he, Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at h
    have htw := tw_dw (fun c => !isBrace c) s
    revert h htw
    rcases hd : s.dropWhile (fun c => !isBrace c) with _ | ⟨c, _ | ⟨n, r⟩⟩
    · intro h _
      simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, rfl, rfl⟩ := h
      refine ⟨Nat.zero_le _, fun g hg => nomatch hg⟩
    · intro h; simp only at h; split at h <;> cases h
    · intro h htw
      have hb := dw_head (fun c => !isBrace c) s c (n :: r) hd
      have hs := congrArg (List.count 123) htw
      rw [List.count_append] at hs
      have h2 := count_tail2 c n r
      simp only at h
      split at h
      · cases h
      · rename_i h1
        split at h
        · simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨_, rfl, rfl⟩ := h
          exact ⟨by simp only [nOpen] at h2 ⊢; omega, fun g hg => nomatch hg⟩
        · rename_i h2'
          revert h
          rcases hp : parseField (n :: r) with e | ⟨fld, rest'⟩
          · intro h; cases h
          · intro h
            simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨_, rfl, rfl⟩ := h
            obtain ⟨p1, p2⟩ := parseField_cnt hp
            have hc : c = 123 := by
              simp only [isBrace, Bool.not_eq_false', Bool.or_eq_true, beq_iff_eq] at hb
              rcases hb with hb | hb
              · exact hb
              · exfalso
                subst hb
                have hn : n ≠ 125 := fun hn => h2' (by simp [hn])
                exact h1 (by simp [hn, Ne.symm hn])
            have hcn : nOpen (c :: n :: r) = nOpen (n :: r) + 1 := by
              subst hc; simp [nOpen, List.count_cons]
            simp only [nOpen] at hcn p1 p2 ⊢
            refine ⟨by omega, ?_⟩
            intro g hg; cases hg
            exact ⟨by omega, p2⟩

/-! ## The loop -/

theorem pyPre_congr (self : FSelf GObj) (h : self.getField = fGetField fbU (baseDefault fbU))
    (args kwargs : GObj) (fn : Str) (ai : AutoIdx) :
    pyPre self args kwargs fn ai = pyPre (buildSelf fbU (baseDefault fbU)) args kwargs fn ai := by
  simp only [pyPre, h]; rfl

/-- `do_markup` over the items of `MarkupIterator_next` against `_vformat`'s loop over the items of
`formatter_parser`, at one level of nesting, given the next level. -/
theorem loop_twin (args : List GObj) (kwargs : List (Str × GObj)) (E : Str → FSt → Py (Str × FSt))
    (self : FSelf GObj) (depth : Int) (k : Nat)
    (hget : self.getField = fGetField fbU (baseDefault fbU))
    (hconv : self.convertField = fConvertField fbU)
    (hfmt : self.formatField = fFormatField fbU)
    (hplain : ∀ spec used ai, (∀ c ∈ spec, c ≠ 123 ∧ c ≠ 125) →
      self.vformatI (.str spec) (.tuple args) (.dict kwargs) used (depth - 1) ai = .ok (spec, ai, used))
    (hE : ∀ spec st ai used, AR st ai → st.n + spec.length ≤ ssizeMax → 1 ≤ nOpen spec →
      RelR (k ≤ nOpen spec) (fun (a : Str × FSt) (b : Str × AutoIdx × List FKey) => a.1 = b.1 ∧ AR a.2 b.2.1 ∧ a.2.n ≤ st.n + spec.length)
        (E spec st) (self.vformatI (.str spec) (.tuple args) (.dict kwargs) used (depth - 1) ai)) :
    ∀ (fuel : Nat) (s : List Nat) (st : FSt) (ai : AutoIdx) (used : List FKey) (out : Str) (res : List Str),
      AR st ai → st.n + s.length ≤ ssizeMax → out = res.flatten →
      RelR (k + 1 ≤ nOpen s) (fun (a : Str × FSt) (b : Str × AutoIdx × List FKey) => a.1 = b.1 ∧ AR a.2 b.2.1 ∧ a.2.n ≤ st.n + s.length)
        (doMarkup E (some args) (kwOf kwargs) fuel s st out)
        (vfLoop self (.tuple args) (.dict kwargs) depth (parserRun fuel s).items (parserRun fuel s).stop res ai used) := by
  intro fuel
  induction fuel with
  | zero =>
    intro s st ai used out res _ _ _
    exact relR_err _ _ rfl
  | succ fuel ih =>
    intro s st ai used out res hR hb hout
    rcases hm : markupNext s with e | (_ | ⟨lit, field, rest⟩)
    · have hc : doMarkup E (some args) (kwOf kwargs) (fuel + 1) s st out = .error e := by
        simp [doMarkup, hm, bind, Except.bind]
      have hp : parserRun (fuel + 1) s = ⟨[], some e⟩ := by simp [parserRun, hm]
      rw [hc, hp]
      exact relR_err _ _ rfl
    · have hc : doMarkup E (some args) (kwOf kwargs) (fuel + 1) s st out = .ok (out, st) := by
        simp [doMarkup, hm, bind, Except.bind]
      have hp : parserRun (fuel + 1) s = ⟨[], Option.none⟩ := by simp [parserRun, hm]
      rw [hc, hp]
      right
      exact ⟨hout, hR, by simp⟩
    · obtain ⟨hl, hf⟩ := markupNext_cons hm
      obtain ⟨cl, cf⟩ := markupNext_cnt hm
      have hp : parserRun (fuel + 1) s =
          ⟨parserItem lit field :: (parserRun fuel rest).items, (parserRun fuel rest).stop⟩ := by
        simp [parserRun, hm]
      rw [hp]
      cases field with
      | none =>
        have hc : doMarkup E (some args) (kwOf kwargs) (fuel + 1) s st out =
            doMarkup E (some args) (kwOf kwargs) fuel rest st (out ++ lit) := by
          simp [doMarkup, hm, bind, Except.bind]
        rw [hc]
        have hv : vfLoop self (.tuple args) (.dict kwargs) depth
            (parserItem lit Option.none :: (parserRun fuel rest).items) (parserRun fuel rest).stop res ai used =
            vfLoop self (.tuple args) (.dict kwargs) depth (parserRun fuel rest).items (parserRun fuel rest).stop
              (if lit ≠ [] then res ++ [lit] else res) ai used := rfl
        rw [hv]
        have hout' : out ++ lit = (if lit ≠ [] then res ++ [lit] else res).flatten := by
          by_cases hlit : lit = []
          · subst hlit; simp [hout]
          · simp [hlit, hout]
        refine relR_mono (ih rest st ai used (out ++ lit) _ hR (by omega) hout') ?_ (fun h => by omega)
        intro a b ⟨h1, h2, h3⟩
        exact ⟨h1, h2, by omega⟩
      | some g =>
        obtain ⟨hl2, hplainSpec⟩ := hf g rfl
        obtain ⟨cl2, cexp⟩ := cf g rfl
        have hc : doMarkup E (some args) (kwOf kwargs) (fuel + 1) s st out =
            (outputMarkup E (some args) (kwOf kwargs) g st >>= fun p =>
              doMarkup E (some args) (kwOf kwargs) fuel rest p.2 (out ++ lit ++ p.1)) := by
          simp only [doMarkup, hm, bind, Except.bind]
        rw [hc, outputMarkup_eq]
        have hpi : parserItem lit (some g) =
            (lit, some g.name, some (g.spec.getD []), if g.conv == 0 then Option.none else some [g.conv]) := rfl
        rw [hpi, vfLoop_field, pyPre_congr self hget]
        simp only [bind_assoc]
        refine relR_bind (field_twin _ args kwargs g.name st ai hR (by omega)) ?_
        intro p1 p2 ⟨e1, r1, n1⟩
        rw [hconv, ← e1]
        refine relR_bind (conv_twin _ p1.1 g.conv) ?_
        intro o1 o2 eo
        subst eo
        have hfs : FS.ofOpt (some (g.spec.getD [])) = .str (g.spec.getD []) := rfl
        rw [hfs]
        have hspec : RelR (k + 1 ≤ nOpen s) (fun (a : Str × FSt) (b : Str × AutoIdx × List FKey) =>
              a.1 = b.1 ∧ AR a.2 b.2.1 ∧ a.2.n ≤ p1.2.n + (g.spec.getD []).length)
            (specStep E g p1.2)
            (self.vformatI (.str (g.spec.getD [])) (.tuple args) (.dict kwargs) (addKey used p2.2.2) (depth - 1) p2.2.1) := by
          unfold specStep
          by_cases hx : g.expand = true
          · rw [if_pos hx]
            exact relR_mono (hE _ _ _ _ r1 (by omega) (cexp hx)) (fun _ _ h => h) (fun h => by omega)
          · rw [if_neg hx, hplain _ _ _ (hplainSpec (by simpa using hx))]
            right
            exact ⟨rfl, r1, by simp⟩
        refine relR_bind hspec ?_
        intro q1 q2 ⟨eq1, rq, nq⟩
        rw [hfmt, ← eq1]
        have hr : fFormatField fbU o1 q1.1 = renderField o1 q1.1 := (renderFieldIsFormat_proven o1 q1.1).symm
        rw [hr]
        refine relR_bind (relR_eq (fun _ => rfl) (renderField o1 q1.1)) ?_
        intro t1 t2 et
        subst et
        show RelR _ _ (doMarkup E (some args) (kwOf kwargs) fuel rest q1.2 (out ++ lit ++ t1)) _
        have hout' : out ++ lit ++ t1 = ((if lit ≠ [] then res ++ [lit] else res) ++ [t1]).flatten := by
          by_cases hlit : lit = []
          · subst hlit; simp [hout]
          · simp [hlit, hout]
        refine relR_mono (ih rest q1.2 q2.2.1 q2.2.2 _ _ rq (by omega) hout') ?_ (fun h => by omega)
        intro a b ⟨h1, h2, h3⟩
        exact ⟨h1, h2, by omega⟩


/-! ## The twin theorem -/

/-- `str.format(s, *args, **kwargs)` and `string.Formatter().format(s, *args, **kwargs)` agree for
every format string, every argument tuple and every keyword dict over the modelled objects
(user classes with raising or wrong-typed `__format__`, `__str__`, `__repr__`, `__getattr__`,
`__getitem__` included): the same text, or the same exception up to `TwinErr` (an out-of-range
positional index, which `get_field_object` rewrites to `Replacement index N out of range for
positional args tuple` where `Formatter` lets `args[N]` say `tuple index out of range`; an unknown
conversion outside 33..126, which C writes in hex); or else `str.format` raises
`Max string recursion exceeded` for a format string with at least three `{` (a spec nested in a
spec that itself has a `{`). The length bound is the `str` type invariant (`PY_SSIZE_T_MAX`). The
second case is a real difference (`FormatterTwinNested`). A user callback that raises that same
`ValueError` itself is in the first case. -/
def FormatterTwin : Prop :=
  ∀ (s : Str) (args : List GObj) (kwargs : List (Str × GObj)), (s.length : Int) ≤ ssizeMax →
    TwinRel (doStringFormat s args (kwOf kwargs)) (fFormat fbU (defaultSelf fbU) (.str s) args kwargs) ∨
    (doStringFormat s args (kwOf kwargs) = .error recErr ∧ 3 ≤ s.count 123)

/-- The same, with no exception: when fields nest three deep the twins still agree. -/
def FormatterTwinNested : Prop :=
  ∀ (s : Str) (args : List GObj) (kwargs : List (Str × GObj)), (s.length : Int) ≤ ssizeMax →
    TwinRel (doStringFormat s args (kwOf kwargs)) (fFormat fbU (defaultSelf fbU) (.str s) args kwargs)

theorem buildString_zero (args : Option (List GObj)) (kw : Option KwMap) (s : Str) (st : FSt) :
    buildString args kw 0 s st = .error recErr := rfl

theorem formatterTwin_proven : FormatterTwin := by
  intro s args kwargs hlen
  have hC : doStringFormat s args (kwOf kwargs) =
      (doMarkup (buildString (some args) (kwOf kwargs) 1) (some args) (kwOf kwargs) (s.length + 1) s {} [] >>=
        fun p => .ok p.1) := by
    simp only [doStringFormat, buildString, bind, Except.bind]
  have hP : fFormat fbU (defaultSelf fbU) (.str s) args kwargs =
      (vfLoop (selfK 4) (.tuple args) (.dict kwargs) 2 (parserRun (s.length + 1) s).items
        (parserRun (s.length + 1) s).stop [] (.idx 0) [] >>= fun r => .ok r.1) := by
    show fVformat (selfK 5) (.str s) (.tuple args) (.dict kwargs) = _
    have h2 : ¬ ((2 : Int) < 0) := by decide
    have hparse : (selfK 4).parse (.str s) = .ok (parserRun (s.length + 1) s) := rfl
    have hcu : ∀ u, (selfK 5).checkUnused u (.tuple args) (.dict kwargs) = .ok () := fun _ => rfl
    simp only [fVformat, selfK_vformatI, fVformatI, h2, ↓reduceIte, bind, Except.bind, hparse, hcu]
  -- level 1: the spec of a top-level field; any field in it that needs expanding raises
  have hE1 : ∀ (spec : Str) (st : FSt) (ai : AutoIdx) (used : List FKey), AR st ai →
      st.n + spec.length ≤ ssizeMax → 1 ≤ nOpen spec →
      RelR (1 ≤ nOpen spec) (fun (a : Str × FSt) (b : Str × AutoIdx × List FKey) =>
          a.1 = b.1 ∧ AR a.2 b.2.1 ∧ a.2.n ≤ st.n + spec.length)
        (buildString (some args) (kwOf kwargs) 0 spec st)
        ((selfK 3).vformatI (.str spec) (.tuple args) (.dict kwargs) used (1 - 1) ai) := by
    intro spec st ai used _ _ h1
    left; exact ⟨rfl, h1⟩
  have hplain1 : ∀ (spec : Str) (used : List FKey) (ai : AutoIdx), (∀ c ∈ spec, c ≠ 123 ∧ c ≠ 125) →
      (selfK 3).vformatI (.str spec) (.tuple args) (.dict kwargs) used (1 - 1) ai = .ok (spec, ai, used) := by
    intro spec used ai hs
    rw [selfK_vformatI]
    exact plain_spec 2 spec _ _ used _ ai (by decide) hs
  have hE2 : ∀ (spec : Str) (st : FSt) (ai : AutoIdx) (used : List FKey), AR st ai →
      st.n + spec.length ≤ ssizeMax → 1 ≤ nOpen spec →
      RelR (2 ≤ nOpen spec) (fun (a : Str × FSt) (b : Str × AutoIdx × List FKey) =>
          a.1 = b.1 ∧ AR a.2 b.2.1 ∧ a.2.n ≤ st.n + spec.length)
        (buildString (some args) (kwOf kwargs) 1 spec st)
        ((selfK 4).vformatI (.str spec) (.tuple args) (.dict kwargs) used (2 - 1) ai) := by
    intro spec st ai used hR hb _
    rw [selfK_vformatI]
    have h1 : ¬ ((2 - 1 : Int) < 0) := by decide
    have hv : fVformatI (selfK 3) (.str spec) (.tuple args) (.dict kwargs) used (2 - 1) ai =
        vfLoop (selfK 3) (.tuple args) (.dict kwargs) 1 (parserRun (spec.length + 1) spec).items
          (parserRun (spec.length + 1) spec).stop [] ai used := by
      simp only [fVformatI, h1, ↓reduceIte, bind, Except.bind]
      rfl
    have hb1 : buildString (some args) (kwOf kwargs) 1 spec st =
        doMarkup (buildString (some args) (kwOf kwargs) 0) (some args) (kwOf kwargs) (spec.length + 1) spec st [] := rfl
    rw [hv, hb1]
    exact loop_twin args kwargs _ (selfK 3) 1 1 rfl rfl rfl hplain1 hE1 (spec.length + 1) spec st ai used [] []
      hR hb rfl
  have hplain2 : ∀ (spec : Str) (used : List FKey) (ai : AutoIdx), (∀ c ∈ spec, c ≠ 123 ∧ c ≠ 125) →
      (selfK 4).vformatI (.str spec) (.tuple args) (.dict kwargs) used (2 - 1) ai = .ok (spec, ai, used) := by
    intro spec used ai hs
    rw [selfK_vformatI]
    exact plain_spec 3 spec _ _ used _ ai (by decide) hs
  have key := loop_twin args kwargs _ (selfK 4) 2 2 rfl rfl rfl hplain2 hE2 (s.length + 1) s {} (.idx 0) [] [] []
    (Or.inl ⟨rfl, rfl, rfl⟩) (by simpa using hlen) rfl
  have hk := relR_bind (Q := fun (x y : Str) => x = y) (g := fun r => .ok r.1) (f := fun p => .ok p.1) key
    (by intro a b h; right; exact h.1)
  rw [← hC, ← hP] at hk
  rcases hk with ⟨h1, h2⟩ | h
  · right; exact ⟨h1, h2⟩
  · left; exact h

/-- A user object whose `__format__` returns `'x'` for every spec. -/
def fmtX : GObj := .user "U" (fun _ => .ok (.str [120])) (.ok (.str [])) (.ok (.str []))
  (fun n => .error (attrError (.none) n)) Option.none

/-- `'{0:{1:{{}}}}'.format(u, u)` raises `Max string recursion exceeded`, and
`string.Formatter().format('{0:{1:{{}}}}', u, u)` is `'x'`: the escaped braces of the third level
are a field to C (any `{` asks for expansion) and literal text to `Formatter` (which parses the spec
at depth 0 and raises only for a field). Run on 3.15.2 with `datetime.date(2000, 1, 1)` for `u`: C
raises, `Formatter` returns `'{}'`. -/
theorem formatterTwinNested_refuted : ¬ FormatterTwinNested := by
  intro h
  have hc : doStringFormat (lit "{0:{1:{{}}}}") [fmtX, fmtX] (kwOf []) = .error recErr := by decide +kernel
  have hp : fFormat fbU (defaultSelf fbU) (.str (lit "{0:{1:{{}}}}")) [fmtX, fmtX] [] = .ok [120] := by
    decide +kernel
  have := h (lit "{0:{1:{{}}}}") [fmtX, fmtX] [] (by decide +kernel)
  rw [hc, hp] at this
  exact this

end PyLean.UnicodeObj
