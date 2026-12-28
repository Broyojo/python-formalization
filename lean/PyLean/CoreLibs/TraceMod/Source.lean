import PyLean.CoreLibs.TraceMod.Hooks

/-! Lib/trace.py, CPython 3.15.2: the strings and the executable lines of a file, and one file of results. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace PyLean.CoreLibs.TraceMod
open PyLean.CoreLibs.PstatsMod

/-- A token: its type, and the lines where it starts and ends -/
structure Tok where
  type : Nat
  first : Int
  last : Int
  deriving DecidableEq, Repr
/-- Outside: files by number; the tokens that `tokenize.generate_tokens` gives and the exception that ends them, if one does; `tokenize.open`, whose file knows its `encoding`; `compile`, whose code object is given by its lines and constants -/
structure Files (ω : Type) where
  /-- `open(name, encoding=encoding)`, `tokenize.open(name)`, `open(name, 'w', encoding=encoding)` -/
  opens : Txt → Option Txt → ω → R Nat × ω
  source : Txt → ω → R Nat × ω
  create : Txt → Option Txt → ω → R Nat × ω
  tokens : Nat → ω → (List Tok × Option Exc) × ω
  read : Nat → ω → R Txt × ω
  encoding : Nat → Txt
  write : Nat → Txt → ω → Option Exc × ω
  close : Nat → ω → Option Exc × ω
  compile : Txt → Txt → ω → R (List (Option Int) × List Const) × ω
  isOS : Exc → Bool
  str : Exc → ω → R Txt × ω
  repr : Txt → Txt
  stderr : Txt → ω → Option Exc × ω
section
variable {ω : Type} (W : Files ω)
/-- `with f: m`: `f` is closed in any case, and an exception of that wins. -/
def closing {α : Type} (f : Nat) (m : ω → R α × ω) (w : ω) : R α × ω :=
  let r := m w
  match W.close f r.2 with
  | (some e, w) => (.error e, w)
  | (none, w) => (r.1, w)
/-- `print(..., file=sys.stderr)` -/
def complain (t : Txt) (w : ω) : R Unit × ω := match W.stderr t w with
  | (some e, w) => (.error e, w)
  | (none, w) => match W.stderr [10] w with
    | (some e, w) => (.error e, w)
    | (none, w) => (.ok (), w)

/-! ### `_find_strings` -/

/-- `range(a, b + 1)` -/
def lineRange (a b : Int) : List Int := (List.range (b + 1 - a).toNat).map fun k : Nat => a + (k : Int)
/-- The loop, :365-373, with `prev_ttype`; 3 is `token.STRING`, 5 is `token.INDENT`. -/
def stringLines : Nat → List Tok → Dict Int Int → Dict Int Int
  | _, [], d => d
  | prev, t :: l, d => stringLines t.type l (if t.type = 3 then (if prev = 5 then (lineRange t.first t.last).foldl (fun d i => d.set i 1) d else d) else d)
/-- `_find_strings`, :353-374 -/
def findStrings (name : Txt) (encoding : Option Txt) (w : ω) : R (Dict Int Int) × ω := match W.opens name encoding w with
  | (.error e, w) => (.error e, w)
  | (.ok f, w) => closing W f (fun w => match W.tokens f w with
    | ((l, none), w) => (.ok (stringLines 5 l []), w)
    | ((_, some e), w) => (.error e, w)) w
/-- Line `i` belongs to a string token that is the first one of the file or comes right after an INDENT. -/
def Doc (l : List Tok) (i : Int) : Prop := ∃ a t b, l = a ++ t :: b ∧ t.type = 3 ∧ (∀ p, a.getLast? = some p → p.type = 5) ∧ t.first ≤ i ∧ i ≤ t.last
end
abbrev StringsFn := ∀ {ω : Type}, Files ω → Txt → Option Txt → ω → R (Dict Int Int) × ω
/-- What opening raises goes out. The file is closed in any case; an exception of that wins, then one of the tokenizer. Else: a dict with the lines of these strings, each once, with the value 1. -/
def StringsLaw (f : StringsFn) : Prop := ∀ (ω : Type) (W : Files ω) name enc w,
  (∀ e v, W.opens name enc w = (.error e, v) → f W name enc w = (.error e, v)) ∧
  ∀ h v, W.opens name enc w = (.ok h, v) → ∀ l x u, W.tokens h v = ((l, x), u) → ∀ y z, W.close h u = (y, z) → (f W name enc w).2 = z ∧
    (∀ e, y = some e → (f W name enc w).1 = .error e) ∧ (y = none → (∀ e, x = some e → (f W name enc w).1 = .error e) ∧
      (x = none → ∃ d, (f W name enc w).1 = .ok d ∧ d.keys.Nodup ∧ (∀ p ∈ d, p.2 = 1) ∧ ∀ i, i ∈ d.keys ↔ Doc l i))
theorem mem_lineRange (a b i : Int) : i ∈ lineRange a b ↔ a ≤ i ∧ i ≤ b := by
  unfold lineRange
  simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨k, h, rfl⟩; omega
  · rintro ⟨h1, h2⟩; exact ⟨(i - a).toNat, by omega, by omega⟩
/-- One more key with the value 1 -/
def Ones (d : Dict Int Int) : Prop := d.keys.Nodup ∧ ∀ p ∈ d, p.2 = 1
theorem set_ones (d : Dict Int Int) (i : Int) (h : Ones d) : Ones (d.set i 1) ∧ ∀ j, j ∈ (d.set i 1).keys ↔ j ∈ d.keys ∨ j = i := by
  have hk := keys_set d i 1
  refine ⟨⟨?_, ?_⟩, fun j => ?_⟩
  · rw [hk]; exact addTo_nodup [i] d.keys h.1
  · have := h.2
    clear hk h
    induction d with
    | nil => intro p hp; simp [Dict.set] at hp; rw [hp]
    | cons q d ih =>
      intro p hp
      unfold Dict.set at hp
      split at hp
      · rcases List.mem_cons.1 hp with rfl | hp
        · rfl
        · exact this p (by simp [hp])
      · rcases List.mem_cons.1 hp with rfl | hp
        · exact this _ (by simp)
        · exact ih (fun p hp => this p (by simp [hp])) p hp
  · rw [hk]; have := addTo_mem [i] d.keys j; simpa using this
theorem fold_ones (l : List Int) (d : Dict Int Int) (h : Ones d) : Ones (l.foldl (fun d i => d.set i 1) d) ∧ ∀ j, j ∈ (l.foldl (fun d i => Dict.set d i 1) d).keys ↔ j ∈ d.keys ∨ j ∈ l := by
  induction l generalizing d with
  | nil => exact ⟨h, by simp⟩
  | cons i l ih =>
    obtain ⟨h1, h2⟩ := set_ones d i h
    obtain ⟨h3, h4⟩ := ih _ h1
    exact ⟨h3, fun j => by rw [List.foldl_cons, h4, h2]; simp [or_assoc]⟩
theorem stringLines_spec (l : List Tok) (prev : Nat) (d : Dict Int Int) (h : Ones d) : Ones (stringLines prev l d) ∧
    ∀ i, i ∈ (stringLines prev l d).keys ↔ i ∈ d.keys ∨ ∃ a t b, l = a ++ t :: b ∧ t.type = 3 ∧ (∀ p, a.getLast? = some p → p.type = 5) ∧ (a = [] → prev = 5) ∧ t.first ≤ i ∧ i ≤ t.last := by
  induction l generalizing prev d with
  | nil => exact ⟨h, fun i => by simp [stringLines]⟩
  | cons t l ih =>
    have key : ∃ d', stringLines prev (t :: l) d = stringLines t.type l d' ∧ Ones d' ∧ ∀ i, i ∈ d'.keys ↔ i ∈ d.keys ∨ (t.type = 3 ∧ prev = 5 ∧ t.first ≤ i ∧ i ≤ t.last) := by
      by_cases h3 : t.type = 3
      · by_cases h5 : prev = 5
        · obtain ⟨a, b⟩ := fold_ones (lineRange t.first t.last) d h
          exact ⟨_, by rw [stringLines, if_pos h3, if_pos h5], a, fun i => by rw [b, mem_lineRange]; simp [h3, h5]⟩
        · exact ⟨d, by rw [stringLines, if_pos h3, if_neg h5], h, fun i => by simp [h5]⟩
      · exact ⟨d, by rw [stringLines, if_neg h3], h, fun i => by simp [h3]⟩
    obtain ⟨d', e, h1, h2⟩ := key
    obtain ⟨g1, g2⟩ := ih t.type d' h1
    rw [e]
    refine ⟨g1, fun i => ?_⟩
    rw [g2, h2]
    constructor
    · rintro ((h | ⟨h3, h5, hi⟩) | ⟨a, u, b, rfl, h3, hl, ha, hi⟩)
      · exact .inl h
      · exact .inr ⟨[], t, l, rfl, h3, by simp, fun _ => h5, hi⟩
      · refine .inr ⟨t :: a, u, b, rfl, h3, fun p hp => ?_, by simp, hi⟩
        cases a with
        | nil => simp at hp; subst hp; exact ha rfl
        | cons x a => exact hl p (by simpa using hp)
    · rintro (h | ⟨a, u, b, he, h3, hl, ha, hi⟩)
      · exact .inl (.inl h)
      · cases a with
        | nil => cases he; exact .inl (.inr ⟨h3, ha rfl, hi⟩)
        | cons x a =>
          cases he
          refine .inr ⟨a, u, b, rfl, h3, fun p hp => hl p ?_, fun h => ?_, hi⟩
          · cases a with
            | nil => simp at hp
            | cons y a => simpa using hp
          · subst h; exact hl t (by simp)
theorem strings_law : StringsLaw @findStrings := by
  intro ω W name enc w
  refine ⟨fun e v h => by simp only [findStrings, h], fun h v ho l x u ht y z hc => ?_⟩
  cases x with
  | none =>
    cases y with
    | none =>
      have e : findStrings W name enc w = (.ok (stringLines 5 l []), z) := by simp only [findStrings, ho, closing, ht, hc]
      rw [e]
      obtain ⟨a, b⟩ := stringLines_spec l 5 [] ⟨by simp [Dict.keys], by simp⟩
      refine ⟨rfl, (fun _ h => by cases h), fun _ => ⟨(fun _ h => by cases h), fun _ => ⟨_, rfl, a.1, a.2, fun i => ?_⟩⟩⟩
      rw [b]; simp [Dict.keys, Doc]
    | some e =>
      have e' : findStrings W name enc w = (.error e, z) := by simp only [findStrings, ho, closing, ht, hc]
      rw [e']; exact ⟨rfl, (fun _ h => by cases h; rfl), fun h => by cases h⟩
  | some e =>
    cases y with
    | none =>
      have e' : findStrings W name enc w = (.error e, z) := by simp only [findStrings, ho, closing, ht, hc]
      rw [e']; exact ⟨rfl, (fun _ h => by cases h), fun _ => ⟨(fun _ h => by cases h; rfl), fun h => by cases h⟩⟩
    | some e2 =>
      have e' : findStrings W name enc w = (.error e2, z) := by simp only [findStrings, ho, closing, ht, hc]
      rw [e']; exact ⟨rfl, (fun _ h => by cases h; rfl), fun h => by cases h⟩
/-- Two solutions have the same outcome and the same keys. -/
theorem strings_one {f : StringsFn} (h : StringsLaw @f) {ω : Type} (W : Files ω) (n enc w) : (f W n enc w).2 = (findStrings W n enc w).2 ∧
    (∀ e, (f W n enc w).1 = .error e ↔ (findStrings W n enc w).1 = .error e) ∧ ∀ d d', (f W n enc w).1 = .ok d → (findStrings W n enc w).1 = .ok d' → (∀ i, i ∈ d.keys ↔ i ∈ d'.keys) ∧ ∀ p ∈ d, p.2 = 1 := by
  obtain ⟨h1, h2⟩ := h ω W n enc w
  obtain ⟨g1, g2⟩ := strings_law ω W n enc w
  rcases ho : W.opens n enc w with ⟨e | k, v⟩
  · rw [h1 _ _ ho, g1 _ _ ho]; exact ⟨rfl, fun _ => Iff.rfl, fun _ _ h => by cases h⟩
  · rcases ht : W.tokens k v with ⟨⟨l, x⟩, u⟩
    rcases hc : W.close k u with ⟨y, z⟩
    obtain ⟨a1, a2, a3⟩ := h2 _ _ ho _ _ _ ht _ _ hc
    obtain ⟨b1, b2, b3⟩ := g2 _ _ ho _ _ _ ht _ _ hc
    refine ⟨a1.trans b1.symm, ?_⟩
    rcases y with _ | e
    · rcases x with _ | e
      · obtain ⟨d, c1, _, c2, c3⟩ := (a3 rfl).2 rfl
        obtain ⟨d', c1', _, _, c3'⟩ := (b3 rfl).2 rfl
        rw [c1, c1']
        exact ⟨fun _ => ⟨(fun h => by cases h), (fun h => by cases h)⟩, fun a b ha hb => by cases ha; cases hb; exact ⟨fun i => (c3 i).trans (c3' i).symm, c2⟩⟩
      · rw [(a3 rfl).1 e rfl, (b3 rfl).1 e rfl]; exact ⟨fun _ => Iff.rfl, fun _ _ h => by cases h⟩
    · rw [a2 e rfl, b2 e rfl]; exact ⟨fun _ => Iff.rfl, fun _ _ h => by cases h⟩

/-! ### `_find_executable_linenos` -/

section
variable {ω : Type} (W : Files ω)
/-- `_find_executable_linenos`, :376-388 -/
def executable (name : Txt) (w : ω) : R Lines × ω :=
  let r : R (Txt × Txt) × ω := match W.source name w with
    | (.error e, w) => (.error e, w)
    | (.ok f, w) => closing W f (fun w => match W.read f w with | (.ok t, w) => (.ok (t, W.encoding f), w) | (.error e, w) => (.error e, w)) w
  match r with
  | (.error e, w) => if W.isOS e then match W.str e w with
      | (.error e, w) => (.error e, w)
      | (.ok t, w) => match complain W (tx "Not printing coverage data for " ++ W.repr name ++ tx ": " ++ t) w with
        | (.error e, w) => (.error e, w)
        | (.ok _, w) => (.ok [], w)
    else (.error e, w)
  | (.ok (prog, enc), w) => match W.compile prog name w with
    | (.error e, w) => (.error e, w)
    | (.ok (lines, consts), w) => match findStrings W name (some enc) w with
      | (.error e, w) => (.error e, w)
      | (.ok d, w) => (.ok (findLines lines consts (d.keys.map some)), w)
/-- Reading the source: it is opened with `tokenize.open`, read once, and closed whatever happens. -/
inductive ReadSource (name : Txt) (w : ω) : R (Txt × Txt) → ω → Prop
  | noOpen (e v) : W.source name w = (.error e, v) → ReadSource name w (.error e) v
  | noClose (f v r u e z) : W.source name w = (.ok f, v) → W.read f v = (r, u) → W.close f u = (some e, z) → ReadSource name w (.error e) z
  | read (f v r u z) : W.source name w = (.ok f, v) → W.read f v = (r, u) → W.close f u = (none, z) → ReadSource name w (r.map fun t => (t, W.encoding f)) z
end
abbrev ExecFn := ∀ {ω : Type}, Files ω → Txt → ω → R Lines × ω
/-- An OSError while the source is read is told on stderr, and the dict is empty; every other exception goes out. Else the source is compiled, the strings are looked for with the encoding of the source (`findStrings`, which has `StringsLaw`), and the answer is the lines of the code (`FindLaw`) without those of the strings. -/
def ExecLaw (f : ExecFn) : Prop := ∀ (ω : Type) (W : Files ω) name w r v, ReadSource W name w r v →
  (∀ e, r = .error e → W.isOS e = false → f W name w = (.error e, v)) ∧
  (∀ e, r = .error e → W.isOS e = true → (∀ x u, W.str e v = (.error x, u) → f W name w = (.error x, u)) ∧
    ∀ t u, W.str e v = (.ok t, u) → ∀ x z, Steps [W.stderr (tx "Not printing coverage data for " ++ W.repr name ++ tx ": " ++ t), W.stderr [10]] u x z →
      f W name w = ((match x with | some x => .error x | none => .ok []), z)) ∧
  ∀ prog enc, r = .ok (prog, enc) → (∀ e u, W.compile prog name v = (.error e, u) → f W name w = (.error e, u)) ∧
    ∀ lines consts u, W.compile prog name v = (.ok (lines, consts), u) → (∀ e z, findStrings W name (some enc) u = (.error e, z) → f W name w = (.error e, z)) ∧
      ∀ d z, findStrings W name (some enc) u = (.ok d, z) → f W name w = (.ok (once (d.keys.map some) (allLines lines consts)), z)
theorem source_eq {ω : Type} (W : Files ω) {name w r v} (h : ReadSource W name w r v) :
    (match W.source name w with
    | (.error e, w) => (.error e, w)
    | (.ok f, w) => closing W f (fun w => match W.read f w with | (.ok t, w) => (.ok (t, W.encoding f), w) | (.error e, w) => (.error e, w)) w : R (Txt × Txt) × ω) = (r, v) := by
  cases h with
  | noOpen e v h => simp only [h]
  | noClose f v r u e z h1 h2 h3 => rcases r with e' | t <;> simp only [h1, closing, h2, h3]
  | read f v r u z h1 h2 h3 => rcases r with e' | t <;> simp only [h1, closing, h2, h3] <;> rfl
theorem complain_eq {ω : Type} (W : Files ω) {t w x v} (h : Steps [W.stderr t, W.stderr [10]] w x v) : complain W t w = (ended x, v) := by
  cases h with
  | stop _ _ _ e _ g => simp only [complain, g, ended]
  | next _ _ _ v' _ _ g g' =>
    cases g' with
    | stop _ _ _ e _ g2 => simp only [complain, g, g2, ended]
    | next _ _ _ v2 _ _ g2 g3 => cases g3; simp only [complain, g, g2, ended]
theorem exec_law : ExecLaw @executable := by
  intro ω W name w r v h
  have hs := source_eq W h
  refine ⟨fun e hr ho => ?_, fun e hr ho => ⟨fun x u h1 => ?_, fun t u h1 x z h2 => ?_⟩, fun prog enc hr => ⟨fun e u h1 => ?_, fun lines consts u h1 => ⟨fun e z h2 => ?_, fun d z h2 => ?_⟩⟩⟩ <;>
    subst hr <;> unfold executable <;> simp only [hs]
  · simp only [ho, Bool.false_eq_true, ite_false]
  · simp only [ho, ite_true, h1]
  · simp only [ho, ite_true, h1, complain_eq W h2]; cases x <;> rfl
  · simp only [h1]
  · simp only [h1, h2]
  · simp only [h1, h2]; rw [find_law]

/-! ### `write_results_file` -/

/-- `'#pragma NO COVER'` in the line; `line.expandtabs(8)` -/
def pragma : Txt := tx "#pragma NO COVER"
def contains (p : Txt) : Txt → Bool
  | [] => p.isEmpty
  | c :: t => starts p (c :: t) || contains p t
def expand : Nat → Txt → Txt
  | _, [] => []
  | col, c :: t => if c = 9 then List.replicate (8 - col % 8) 32 ++ expand 0 t else if c = 10 ∨ c = 13 then c :: expand 0 t else c :: expand (col + 1) t
section
variable {ω : Type} (W : Files ω)
/-- `for t in l: f.write(t)` -/
def putAll (f : Nat) : List Txt → ω → R Unit × ω
  | [], w => (.ok (), w)
  | t :: l, w => match W.write f t w with | (some e, w) => (.error e, w) | (none, w) => putAll f l w
/-- The loop, :314-327: `lineno`, `n_hits` and `n_lines` -/
def writeLines (f : Nat) (lnotab : Lines) (hit : Dict Int Int) : List Txt → Nat → Int → Int → ω → R (Int × Int) × ω
  | [], _, hits, lines, w => (.ok (hits, lines), w)
  | t :: l, n, hits, lines, w =>
    match hit.get (n : Int) with
    | some c => match decR c with
      | .error e => (.error e, w)
      | .ok s => match putAll W f [rjust 5 s ++ tx ": ", expand 0 t] w with
        | (.error e, w) => (.error e, w)
        | (.ok _, w) => writeLines f lnotab hit l (n + 1) (hits + 1) (lines + 1) w
    | none =>
      if some (n : Int) ∈ lnotab.keys ∧ contains pragma t = false then
        match putAll W f [tx ">>>>>> ", expand 0 t] w with
        | (.error e, w) => (.error e, w)
        | (.ok _, w) => writeLines f lnotab hit l (n + 1) hits (lines + 1) w
      else match putAll W f [spaces 7, expand 0 t] w with
        | (.error e, w) => (.error e, w)
        | (.ok _, w) => writeLines f lnotab hit l (n + 1) hits lines w
/-- `write_results_file`, :299-329 -/
def writeFile (path : Txt) (source : List Txt) (lnotab : Lines) (hit : Dict Int Int) (encoding : Option Txt) (w : ω) : R (Int × Int) × ω :=
  match W.create path encoding w with
  | (.error e, w) => if W.isOS e then match W.str e w with
      | (.error e, w) => (.error e, w)
      | (.ok t, w) => match complain W (tx "trace: Could not open " ++ W.repr path ++ tx " for writing: " ++ t ++ tx " - skipping") w with
        | (.error e, w) => (.error e, w)
        | (.ok _, w) => (.ok (0, 0), w)
    else (.error e, w)
  | (.ok f, w) => closing W f (writeLines W f lnotab hit source 1 0 0) w

/-- What a line is: run so many times; executable, not run and without the pragma; or anything else. The number is the line's, from 1 on. -/
inductive Mark where
  | ran (n : Int) | missed | other
  deriving DecidableEq
def IsMark (lnotab : Lines) (hit : Dict Int Int) (n : Int) (t : Txt) : Mark → Prop
  | .ran c => hit.get n = some c
  | .missed => n ∉ hit.keys ∧ some n ∈ lnotab.keys ∧ ¬∃ a b, t = a ++ pragma ++ b
  | .other => n ∉ hit.keys ∧ (some n ∉ lnotab.keys ∨ ∃ a b, t = a ++ pragma ++ b)
/-- What stands before the line; a count of more than 4300 digits has no text. -/
def Mark.front : Mark → Txt
  | .ran c => rjust 5 (dec c) ++ tx ": " | .missed => tx ">>>>>> " | .other => tx "       "
def Mark.long : Mark → Prop | .ran c => Long c | _ => False
instance (m : Mark) : Decidable m.long := by unfold Mark.long; split <;> infer_instance
/-- The writes for lines with these marks, each line after what stands before it, with its tabs expanded -/
def rows (l : List (Txt × Mark)) : List Txt := l.flatMap fun p => [p.2.front, expand 0 p.1]
def Marks (lnotab : Lines) (hit : Dict Int Int) (l : List (Txt × Mark)) : Prop := ∀ i (h : i < l.length), IsMark lnotab hit ((i : Int) + 1) l[i].1 l[i].2
/-- The lines are written one after the other; the first exception, of `write` or of a count that is too long, ends it. The answer is the number of lines that ran, and of those that ran or could have run. -/
inductive Body (f : Nat) (l : List (Txt × Mark)) (w : ω) : R (Int × Int) → ω → Prop
  | all (v) : (∀ p ∈ l, ¬p.2.long) → Steps ((rows l).map (W.write f)) w none v → Body f l w (.ok ((l.countP fun p => match p.2 with | .ran _ => true | _ => false : Nat), (l.countP fun p => p.2 ≠ .other : Nat))) v
  | long (a p b v) : l = a ++ p :: b → (∀ p ∈ a, ¬p.2.long) → p.2.long → Steps ((rows a).map (W.write f)) w none v → Body f l w (.error tooLong) v
  | raised (a b e v) : l = a ++ b → (∀ p ∈ a, ¬p.2.long) → Steps ((rows a).map (W.write f)) w (some e) v → Body f l w (.error e) v
end
abbrev FileFn := ∀ {ω : Type}, Files ω → Txt → List Txt → Lines → Dict Int Int → Option Txt → ω → R (Int × Int) × ω
/-- An OSError of opening is told on stderr, and the answer is (0, 0); every other exception goes out. The file is closed in any case, and an exception of that wins. -/
def FileLaw (f : FileFn) : Prop := ∀ (ω : Type) (W : Files ω) path source lnotab hit enc w,
  (∀ e v, W.create path enc w = (.error e, v) → (W.isOS e = false → f W path source lnotab hit enc w = (.error e, v)) ∧
    (W.isOS e = true → (∀ x u, W.str e v = (.error x, u) → f W path source lnotab hit enc w = (.error x, u)) ∧
      ∀ t u, W.str e v = (.ok t, u) → ∀ x z, Steps [W.stderr (tx "trace: Could not open " ++ W.repr path ++ tx " for writing: " ++ t ++ tx " - skipping"), W.stderr [10]] u x z →
        f W path source lnotab hit enc w = ((match x with | some x => .error x | none => .ok (0, 0)), z))) ∧
  ∀ h v, W.create path enc w = (.ok h, v) → ∀ l, l.map (·.1) = source → Marks lnotab hit l → ∀ r u, Body W h l v r u →
    (∀ e z, W.close h u = (some e, z) → f W path source lnotab hit enc w = (.error e, z)) ∧ ∀ z, W.close h u = (none, z) → f W path source lnotab hit enc w = (r, z)
theorem contains_iff (p t : Txt) : contains p t = true ↔ ∃ a b, t = a ++ p ++ b := by
  induction t with
  | nil =>
    simp only [contains, List.isEmpty_iff]
    constructor
    · rintro rfl; exact ⟨[], [], rfl⟩
    · rintro ⟨a, b, h⟩; have := congrArg List.length h; simp at this; exact List.length_eq_zero_iff.1 (by omega)
  | cons c t ih =>
    simp only [contains, Bool.or_eq_true, starts_iff, ih]
    constructor
    · rintro (⟨r, h⟩ | ⟨a, b, h⟩)
      · exact ⟨[], r, h⟩
      · exact ⟨c :: a, b, by simp [h]⟩
    · rintro ⟨a, b, h⟩
      cases a with
      | nil => exact .inl ⟨b, h⟩
      | cons x a => simp at h; exact .inr ⟨a, b, by simp [h.2]⟩
/-- One row -/
theorem mark_row {ω : Type} (W : Files ω) (f : Nat) {lnotab hit n t m} (h : IsMark lnotab hit (n : Nat) t m) (l hits lines w) :
    writeLines W f lnotab hit (t :: l) n hits lines w = if m.long then (.error tooLong, w) else match putAll W f [m.front, expand 0 t] w with
      | (.error e, w) => (.error e, w)
      | (.ok _, w) => writeLines W f lnotab hit l (n + 1) (hits + match m with | .ran _ => 1 | _ => 0) (lines + if m = .other then 0 else 1) w := by
  cases m with
  | ran c =>
    have h : hit.get (n : Int) = some c := h
    rw [writeLines]; simp only [h, decR, Mark.long]
    by_cases hl : Long c
    · simp only [if_pos hl]; try rfl
    · simp only [if_neg hl]; rfl
  | missed =>
    obtain ⟨h1, h2, h3⟩ := h
    have : contains pragma t = false := by cases hc : contains pragma t with | false => rfl | true => exact absurd ((contains_iff _ _).1 hc) h3
    rw [writeLines]; simp only [get_none _ _ h1, Mark.long, if_false]
    rw [if_pos ⟨h2, this⟩]; simp only [Int.add_zero]; rfl
  | other =>
    obtain ⟨h1, h2⟩ := h
    rw [writeLines]; simp only [get_none _ _ h1, Mark.long, if_false]
    rw [if_neg (by rintro ⟨a, b⟩; rcases h2 with h2 | h2
                   · exact h2 a
                   · rw [(contains_iff _ _).2 h2] at b; cases b)]
    simp only [Int.add_zero, if_true]; rfl
theorem putAll_eq {ω : Type} (W : Files ω) (f : Nat) (l : List Txt) {w x v} (h : Steps (l.map (W.write f)) w x v) : putAll W f l w = (ended x, v) := by
  induction l generalizing w with
  | nil => cases h; rfl
  | cons t l ih =>
    cases h with
    | next _ _ _ v' _ _ g g' => simp only [putAll, g, ih g']
    | stop _ _ _ e _ g => simp only [putAll, g, ended]
theorem steps_split {ω : Type} {a b : List (ω → Option Exc × ω)} {w x v} (h : Steps (a ++ b) w x v) : (∃ e, x = some e ∧ Steps a w x v) ∨ ∃ u, Steps a w none u ∧ Steps b u x v := by
  induction a generalizing w with
  | nil => exact .inr ⟨w, .done w, h⟩
  | cons s a ih =>
    cases h with
    | next _ _ _ v' _ _ g g' =>
      rcases ih g' with ⟨e, rfl, h⟩ | ⟨u, h1, h2⟩
      · exact .inl ⟨e, rfl, .next _ _ _ _ _ _ g h⟩
      · exact .inr ⟨u, .next _ _ _ _ _ _ g h1, h2⟩
    | stop _ _ _ e _ g => exact .inl ⟨e, rfl, .stop _ _ _ _ _ g⟩
theorem marks_tail {lnotab hit} {p : Txt × Mark} {l : List (Txt × Mark)} {n : Nat} (h : ∀ i (hi : i < (p :: l).length), IsMark lnotab hit (((i + n : Nat) : Int)) (p :: l)[i].1 (p :: l)[i].2) :
    IsMark lnotab hit (n : Nat) p.1 p.2 ∧ ∀ i (hi : i < l.length), IsMark lnotab hit (((i + (n + 1) : Nat) : Int)) l[i].1 l[i].2 := by
  refine ⟨by have := h 0 (by simp); rw [Nat.zero_add] at this; exact this, fun i hi => ?_⟩
  have := h (i + 1) (by simpa using hi)
  simpa [Nat.add_assoc, Nat.add_comm 1 n] using this
theorem body_eq {ω : Type} (W : Files ω) (f : Nat) {lnotab hit} : ∀ (l : List (Txt × Mark)) (n : Nat) (a b : Int) (w : ω) (r v), (∀ i (hi : i < l.length), IsMark lnotab hit (((i + n : Nat) : Int)) l[i].1 l[i].2) →
    Body W f l w r v → writeLines W f lnotab hit (l.map (·.1)) n a b w = (r.map fun p => (a + p.1, b + p.2), v)
  | [], n, a, b, w, r, v, _, h => by
    cases h with
    | all v h1 h2 => cases h2; simp [writeLines, Except.map]
    | long a p b v h => simp at h
    | raised a b e v h1 h2 h3 => simp at h1; obtain ⟨rfl, rfl⟩ := h1; cases h3
  | p :: l, n, a, b, w, r, v, hm, h => by
    obtain ⟨m1, m2⟩ := marks_tail hm
    rw [List.map_cons, mark_row W f m1]
    cases h with
    | all v h1 h2 =>
      rw [if_neg (h1 p (by simp))]
      have h2 : Steps (([p.2.front, expand 0 p.1].map (W.write f)) ++ (rows l).map (W.write f)) w none v := by simpa [rows] using h2
      rcases steps_split h2 with ⟨e, h, _⟩ | ⟨u, h3, h4⟩
      · cases h
      · rw [putAll_eq W f _ h3]
        dsimp only [ended]
        rw [body_eq W f l (n + 1) _ _ u _ v m2 (.all v (fun q hq => h1 q (by simp [hq])) h4)]
        obtain ⟨t, m⟩ := p
        cases m <;> simp [Except.map, List.countP_cons] <;> omega
    | long a' q b' v h1 h2 h3 h4 =>
      cases a' with
      | nil => cases h1; rw [if_pos h3]; cases h4; rfl
      | cons x a' =>
        cases h1
        rw [if_neg (h2 p (by simp))]
        have h4 : Steps (([p.2.front, expand 0 p.1].map (W.write f)) ++ (rows a').map (W.write f)) w none v := by simpa [rows] using h4
        rcases steps_split h4 with ⟨e, h, _⟩ | ⟨u, h5, h6⟩
        · cases h
        · rw [putAll_eq W f _ h5]
          dsimp only [ended]
          rw [body_eq W f _ (n + 1) _ _ u _ v m2 (.long a' q b' v rfl (fun q hq => h2 q (by simp [hq])) h3 h6)]; rfl
    | raised a' b' e v h1 h2 h3 =>
      cases a' with
      | nil => cases h3
      | cons x a' =>
        cases h1
        rw [if_neg (h2 p (by simp))]
        have h3 : Steps (([p.2.front, expand 0 p.1].map (W.write f)) ++ (rows a').map (W.write f)) w (some e) v := by simpa [rows] using h3
        rcases steps_split h3 with ⟨e', h, h5⟩ | ⟨u, h5, h6⟩
        · rw [putAll_eq W f _ h5]; rfl
        · rw [putAll_eq W f _ h5]
          dsimp only [ended]
          rw [body_eq W f _ (n + 1) _ _ u _ v m2 (.raised a' b' e v rfl (fun q hq => h2 q (by simp [hq])) h6)]; rfl
theorem file_law : FileLaw @writeFile := by
  intro ω W path source lnotab hit enc w
  refine ⟨fun e v h => ⟨fun ho => ?_, fun ho => ⟨fun x u h1 => ?_, fun t u h1 x z h2 => ?_⟩⟩, fun h v ho l hl hm r u hb => ?_⟩
  · simp only [writeFile, h, ho, Bool.false_eq_true, ite_false]
  · simp only [writeFile, h, ho, ite_true, h1]
  · simp only [writeFile, h, ho, ite_true, h1, complain_eq W h2]; cases x <;> rfl
  · have := body_eq W h l 1 0 0 v r u (fun i hi => by simpa using hm i hi) hb
    rw [hl] at this
    refine ⟨fun e z hc => ?_, fun z hc => ?_⟩
    · simp only [writeFile, ho, closing, this, hc]
    · simp only [writeFile, ho, closing, this, hc]; congr 1; cases r <;> simp [Except.map]
end PyLean.CoreLibs.TraceMod
