import PyLean.BytesObj.Bytes.Search
import PyLean.BytesObj.Bytes.Specs2

/-!
What the search functions of Objects/bytes_methods.c give, for every argument: the result, the exact
exception, and the requests made to the argument in order (so that a buffer that was got is released
once, and one that was refused never). Each `...For` proposition takes the function as a parameter;
`SearchWrong.lean` refutes it for wrong functions.

Bounds are the `start` and `end` of the methods (`argStart`, `argEnd`: `None` or a clamped int), which
covers every `Py_ssize_t`. `Bytes256` is the type invariant of a byte string.
-/

namespace PyLean.BytesObj.Bytes.Search

open PyLean PyLean.StrSearch PyLean.BytesObj.Bytes

def Bytes256 (s : Seq) : Prop := ∀ x ∈ s, x < 256

/-! ## `%.Ns` -/

/-- The UTF-8 length. -/
def utf8Len (cs : List Char) : Nat := (cs.map Char.utf8Size).sum

/-- `t` is the longest beginning of `s` that has at most `n` bytes in UTF-8. -/
def IsCut (n : Nat) (s t : String) : Prop :=
  t.toList <+: s.toList ∧ utf8Len t.toList ≤ n ∧
    ∀ u : List Char, u <+: s.toList → utf8Len u ≤ n → u.length ≤ t.toList.length

theorem cutChars_prefix (n : Nat) (cs : List Char) : cutChars n cs <+: cs := by
  induction cs generalizing n with
  | nil => simp [cutChars]
  | cons c cs ih =>
    unfold cutChars
    split
    · exact List.cons_prefix_cons.mpr ⟨rfl, ih _⟩
    · exact List.nil_prefix

theorem cutChars_fits (n : Nat) (cs : List Char) : utf8Len (cutChars n cs) ≤ n := by
  induction cs generalizing n with
  | nil => simp [cutChars, utf8Len]
  | cons c cs ih =>
    unfold cutChars
    split
    · have := ih (n - c.utf8Size)
      simp only [utf8Len, List.map_cons, List.sum_cons] at this ⊢
      omega
    · simp [utf8Len]

theorem cutChars_max (n : Nat) (cs u : List Char) (hu : u <+: cs) (hn : utf8Len u ≤ n) :
    u.length ≤ (cutChars n cs).length := by
  induction cs generalizing n u with
  | nil => rw [List.prefix_nil.mp hu]; simp
  | cons c cs ih =>
    cases u with
    | nil => simp
    | cons d u =>
      obtain ⟨rfl, hu'⟩ := List.cons_prefix_cons.mp hu
      simp only [utf8Len, List.map_cons, List.sum_cons] at hn
      unfold cutChars
      rw [if_pos (by omega)]
      have := ih (n - d.utf8Size) u hu' (by simp only [utf8Len]; omega)
      simp only [List.length_cons]
      omega

theorem cut_isCut (n : Nat) (s : String) : IsCut n s (cut n s) := by
  unfold IsCut cut
  rw [String.toList_ofList]
  exact ⟨cutChars_prefix _ _, cutChars_fits _ _, cutChars_max _ _⟩

/-! ## `parse_args_finds_byte` -/

/-- `parse_args_finds_byte`, for every object and every function name:
* an object with a buffer is kept, without asking it anything, whatever its `__index__`;
* otherwise `__index__` is asked: a value in `range(256)` is the byte, any other value (of any size)
  is `ValueError('byte must be in range(0, 256)')`, and an exception is passed on;
* an object with neither gets the `TypeError` with its type name, at most 200 bytes of it. -/
def ParseArgsFor (f : String → SArg → Tr Parsed) : Prop :=
  ∀ (fname : String) (x : SArg),
    (x.buffer ≠ none → f fname x = (.ok .keep, [])) ∧
    (x.buffer = none →
      (∀ v : Int, x.index = some (.ok v) →
        (∀ c : Nat, c < 256 → v = c → f fname x = (.ok (.byte c), [.index x.id])) ∧
        (v < 0 ∨ 256 ≤ v →
          f fname x = (.error (.valueError "byte must be in range(0, 256)"), [.index x.id]))) ∧
      (∀ e, x.index = some (.error e) → f fname x = (.error e, [.index x.id])) ∧
      (x.index = none → ∃ t, IsCut 200 x.typeName t ∧
        f fname x =
          (.error (.typeError ("argument should be integer or bytes-like object, not '" ++ t ++ "'")), [])))

def ParseArgsSpec : Prop := ParseArgsFor parseArgsFindsByte

theorem clamp_small (c : Nat) (h : c < 256) : clampSsize (c : Int) = c := by
  unfold clampSsize ssizeMin ssizeMax; omega

theorem clamp_big (v : Int) (h : v < 0 ∨ 256 ≤ v) : clampSsize v < 0 ∨ clampSsize v > 255 := by
  unfold clampSsize ssizeMin ssizeMax; omega

theorem parse_keep (n : String) (x : SArg) (r : Py Seq) (h : x.buffer = some r) :
    parseArgsFindsByte n x = (.ok .keep, []) := by
  simp [parseArgsFindsByte, h]

theorem parse_byte (n : String) (x : SArg) (c : Nat) (hc : c < 256) (h : x.buffer = none)
    (hi : x.index = some (.ok (c : Int))) : parseArgsFindsByte n x = (.ok (.byte c), [.index x.id]) := by
  have h1 : ¬ ((c : Int) < 0 ∨ (c : Int) > 255) := by omega
  simp only [parseArgsFindsByte, h, hi, asSsizeNull, clamp_small c hc, Option.isSome_none,
    Option.isSome_some, Bool.false_eq_true, Bool.not_true, ↓reduceIte, Tr.bind_ok, h1, Tr.pure_eq,
    Int.toNat_natCast, List.append_nil]

theorem parse_range (n : String) (x : SArg) (v : Int) (hv : v < 0 ∨ 256 ≤ v) (h : x.buffer = none)
    (hi : x.index = some (.ok v)) :
    parseArgsFindsByte n x = (.error (.valueError "byte must be in range(0, 256)"), [.index x.id]) := by
  simp only [parseArgsFindsByte, h, hi, asSsizeNull, Option.isSome_none,
    Option.isSome_some, Bool.false_eq_true, Bool.not_true, ↓reduceIte, Tr.bind_ok, clamp_big v hv,
    Tr.raise_eq, List.append_nil]

theorem parse_raise (n : String) (x : SArg) (e : PyExc) (h : x.buffer = none)
    (hi : x.index = some (.error e)) : parseArgsFindsByte n x = (.error e, [.index x.id]) := by
  simp only [parseArgsFindsByte, h, hi, asSsizeNull, Option.isSome_none,
    Option.isSome_some, Bool.false_eq_true, Bool.not_true, ↓reduceIte, Tr.bind_error]

/-- The `TypeError` for an object that is neither. -/
def neitherMsg (x : SArg) : PyExc :=
  .typeError ("argument should be integer or bytes-like object, not '" ++ cut 200 x.typeName ++ "'")

theorem parse_neither (n : String) (x : SArg) (h : x.buffer = none) (hi : x.index = none) :
    parseArgsFindsByte n x = (.error (neitherMsg x), []) := by
  simp only [parseArgsFindsByte, h, hi, Option.isSome_none, Bool.false_eq_true, Bool.not_false,
    ↓reduceIte, Tr.raise_eq, neitherMsg]

theorem parseArgsSpec_proven : ParseArgsSpec := by
  intro n x
  refine ⟨fun h => ?_, fun h => ⟨fun v hi => ⟨fun c hc hv => ?_, fun hv => ?_⟩, fun e hi => ?_, fun hi => ?_⟩⟩
  · cases hb : x.buffer with
    | none => exact absurd hb h
    | some r => exact parse_keep n x r hb
  · subst hv; exact parse_byte n x c hc h hi
  · exact parse_range n x v hv h hi
  · exact parse_raise n x e h hi
  · exact ⟨_, cut_isCut _ _, parse_neither n x h hi⟩

/-! ## A search function with one argument -/

/-- What `find`, `index`, `count` and their kin do with their first argument, given what they compute
(`R t r`: `r` is a right result for the bytes `t`):
* an object with a buffer: its bytes are searched for, and the buffer is released after the search;
  an exception of the buffer request is the result, and nothing is released;
* no buffer, an `__index__` value in `range(256)`: the one byte is searched for; any other value is
  the `ValueError`; an exception from `__index__` is the result;
* neither: the `TypeError` with the type name (at most 200 bytes of it). -/
def SearchArgFor (f : SArg → Tr Int) (R : Seq → Py Int → Prop) : Prop :=
  ∀ x : SArg,
    (∀ t, x.buffer = some (.ok t) → Bytes256 t →
      ∃ r, f x = (r, [.getBuffer x.id, .release x.id]) ∧ R t r) ∧
    (∀ e, x.buffer = some (.error e) → f x = (.error e, [.getBuffer x.id])) ∧
    (x.buffer = none →
      (∀ v : Int, x.index = some (.ok v) →
        (∀ c : Nat, c < 256 → v = c → ∃ r, f x = (r, [.index x.id]) ∧ R [c] r) ∧
        (v < 0 ∨ 256 ≤ v →
          f x = (.error (.valueError "byte must be in range(0, 256)"), [.index x.id]))) ∧
      (∀ e, x.index = some (.error e) → f x = (.error e, [.index x.id])) ∧
      (x.index = none → ∃ t, IsCut 200 x.typeName t ∧
        f x = (.error (.typeError ("argument should be integer or bytes-like object, not '" ++ t ++ "'")),
          [])))

/-- The normalised bounds. -/
def lo (s : Seq) (st en : Option Int) : Int := (adjustIndices (argStart st) (argEnd en) s.length).1
def hi (s : Seq) (st en : Option Int) : Int := (adjustIndices (argStart st) (argEnd en) s.length).2

/-- `r` is the least (`fwd`) or the greatest place of `t` in `s` within the bounds, or -1 when there
is none. -/
def Extreme (s : Seq) (st en : Option Int) (fwd : Bool) (t : Seq) (r : Int) : Prop :=
  (r = -1 ∧ ∀ i, ¬ InRange s t (lo s st en) (hi s st en) i) ∨
    ∃ i : Nat, r = i ∧ InRange s t (lo s st en) (hi s st en) i ∧
      ∀ j, InRange s t (lo s st en) (hi s st en) j → if fwd then i ≤ j else j ≤ i

/-- `find` and `rfind` (`fwd = false`): the place, or -1. -/
def FindFor (fwd : Bool) (f : Seq → SArg → Int → Int → Tr Int) : Prop :=
  ∀ (s : Seq) (st en : Option Int), Bytes256 s →
    SearchArgFor (fun x => f s x (argStart st) (argEnd en))
      fun t r => ∃ i, r = .ok i ∧ Extreme s st en fwd t i

/-- `index` and `rindex`: the place, or `ValueError('subsection not found')` where there is none. -/
def IndexFor (fwd : Bool) (f : Seq → SArg → Int → Int → Tr Int) : Prop :=
  ∀ (s : Seq) (st en : Option Int), Bytes256 s →
    SearchArgFor (fun x => f s x (argStart st) (argEnd en))
      fun t r => ∃ i, Extreme s st en fwd t i ∧
        r = if i = -1 then .error (.valueError "subsection not found") else .ok i

/-- `find_internal`, for every `function_name`: `find` for `dir > 0` and `rfind` otherwise. -/
def FindInternalFor (f : Seq → String → SArg → Int → Int → Int → Tr Int) : Prop :=
  ∀ (fname : String) (dir : Int), FindFor (decide (dir > 0)) fun s x st en => f s fname x st en dir

def FindInternalSpec : Prop := FindInternalFor findInternal
def FindArgSpec : Prop :=
  FindFor true pyBytesFind ∧ FindFor false pyBytesRfind ∧
    IndexFor true pyBytesIndex ∧ IndexFor false pyBytesRindex

/-- The computation of `find_internal` on the bytes. -/
def findRes (s sub : Seq) (start «end» : Int) (fwd : Bool) : Int :=
  match bytesFindInternal s (.buf sub) start «end» fwd with
  | .ok r => r
  | .error _ => 0

theorem findBody_eq (s sub : Seq) (start «end» : Int) (dir : Int) :
    (let start' := (adjustIndices start «end» s.length).1
     let end' := (adjustIndices start «end» s.length).2
     if end' - start' < sub.length then (-1 : Int)
     else if sub.length = 1 then
       let r := findChar (window s start' (end' - start')) sub.head! (decide (dir > 0))
       if r ≥ 0 then r + start' else r
     else if dir > 0 then stringlibFind (window s start' (end' - start')) sub start'
     else stringlibRFind (window s start' (end' - start')) sub start') =
    findRes s sub start «end» (decide (dir > 0)) := by
  simp only [findRes, bytesFindInternal, parseFindsByte, bind, Except.bind, pure, Except.pure]
  by_cases h1 : (adjustIndices start «end» s.length).2 - (adjustIndices start «end» s.length).1 < sub.length
  · simp only [h1, ↓reduceIte]
  · by_cases h2 : sub.length = 1
    · simp only [h1, h2, ↓reduceIte]
      by_cases h3 : (adjustIndices start «end» s.length).2 - (adjustIndices start «end» s.length).1 <
          ((1 : Nat) : Int)
      · rw [h2] at h1; exact absurd h3 h1
      · simp only [h3, ↓reduceIte]
    · by_cases hd : dir > 0
      · simp only [h1, h2, hd, ↓reduceIte, decide_true]
      · simp only [h1, h2, hd, ↓reduceIte, decide_false, Bool.false_eq_true]

theorem findRes_extreme (s t : Seq) (st en : Option Int) (fwd : Bool) (hs : Bytes256 s) (ht : Bytes256 t) :
    Extreme s st en fwd t (findRes s t (argStart st) (argEnd en) fwd) := by
  have h := bytesFindExtreme_proven s t st en hs ht
  dsimp only at h
  obtain ⟨⟨r1, h1, e1⟩, ⟨r2, h2, e2⟩, _⟩ := h
  cases fwd with
  | true =>
    have h1' : bytesFindInternal s (.buf t) (argStart st) (argEnd en) true = .ok r1 := h1
    simp only [findRes, h1']
    simpa [Extreme, lo, hi] using e1
  | false =>
    have h2' : bytesFindInternal s (.buf t) (argStart st) (argEnd en) false = .ok r2 := h2
    simp only [findRes, h2']
    simpa [Extreme, lo, hi] using e2

theorem findInternal_buf (s : Seq) (n : String) (x : SArg) (t : Seq) (st en dir : Int)
    (h : x.buffer = some (.ok t)) :
    findInternal s n x st en dir =
      (.ok (findRes s t st en (decide (dir > 0))), [.getBuffer x.id, .release x.id]) := by
  rw [← findBody_eq]
  simp only [findInternal, parse_keep n x _ h, needle, getBuffer, h, releaseIf, release, Tr.bind_ok,
    Tr.pure_eq, List.nil_append, List.append_nil, List.singleton_append]

theorem findInternal_byte (s : Seq) (n : String) (x : SArg) (c : Nat) (hc : c < 256) (st en dir : Int)
    (h : x.buffer = none) (hx : x.index = some (.ok (c : Int))) :
    findInternal s n x st en dir = (.ok (findRes s [c] st en (decide (dir > 0))), [.index x.id]) := by
  rw [← findBody_eq]
  simp only [findInternal, parse_byte n x c hc h hx, needle, releaseIf, Tr.bind_ok,
    Tr.pure_eq, List.append_nil]

theorem findInternal_buf_err (s : Seq) (n : String) (x : SArg) (e : PyExc) (st en dir : Int)
    (h : x.buffer = some (.error e)) :
    findInternal s n x st en dir = (.error e, [.getBuffer x.id]) := by
  simp only [findInternal, parse_keep n x _ h, needle, getBuffer, h, Tr.bind_ok, Tr.bind_error,
    List.nil_append]

theorem findInternal_err (s : Seq) (n : String) (x : SArg) (e : PyExc) (t : List Ev) (st en dir : Int)
    (h : parseArgsFindsByte n x = (.error e, t)) : findInternal s n x st en dir = (.error e, t) := by
  simp only [findInternal, h, Tr.bind_error]

theorem byte256 {c : Nat} (hc : c < 256) : Bytes256 [c] := by
  intro x hx; simp only [List.mem_singleton] at hx; omega

theorem findInternalSpec_proven : FindInternalSpec := by
  intro n dir s st en hs x
  dsimp only
  refine ⟨fun t h ht => ?_, fun e h => findInternal_buf_err s n x e _ _ dir h, fun h =>
    ⟨fun v hx => ⟨fun c hc hv => ?_, fun hv => ?_⟩, fun e hx => ?_, fun hx => ?_⟩⟩
  · exact ⟨_, findInternal_buf s n x t _ _ dir h, _, rfl, findRes_extreme s t st en _ hs ht⟩
  · subst hv
    exact ⟨_, findInternal_byte s n x c hc _ _ dir h hx, _, rfl, findRes_extreme s [c] st en _ hs (byte256 hc)⟩
  · exact findInternal_err _ _ _ _ _ _ _ _ (parse_range n x v hv h hx)
  · exact findInternal_err _ _ _ _ _ _ _ _ (parse_raise n x e h hx)
  · exact ⟨_, cut_isCut _ _, findInternal_err _ _ _ _ _ _ _ _ (parse_neither n x h hx)⟩

/-- `index` from `find`: the only change is at -1. -/
theorem index_of_find (fwd : Bool) (f g : Seq → SArg → Int → Int → Tr Int) (hf : FindFor fwd f)
    (hg : ∀ s x st en, g s x st en = (f s x st en >>= fun r =>
      if r = -1 then Tr.raise (.valueError "subsection not found") else pure r)) : IndexFor fwd g := by
  intro s st en hs x
  obtain ⟨h1, h2, h3⟩ := hf s st en hs x
  dsimp only at h1 h2 h3 ⊢
  have hv : ∀ (i : Int) (t : List Ev),
      ((.ok i, t) >>= (fun r => if r = -1 then Tr.raise (.valueError "subsection not found") else pure r) :
        Tr Int) = (if i = -1 then .error (.valueError "subsection not found") else .ok i, t) := by
    intro i t
    by_cases h : i = -1 <;> simp [h]
  refine ⟨fun t h ht => ?_, fun e h => ?_, fun h =>
    ⟨fun v hx => ⟨fun c hc hv' => ?_, fun hv' => ?_⟩, fun e hx => ?_, fun hx => ?_⟩⟩
  · obtain ⟨r, e, i, rfl, hi⟩ := h1 t h ht
    exact ⟨_, by rw [hg, e, hv], i, hi, rfl⟩
  · rw [hg, h2 e h]; rfl
  · obtain ⟨r, e, i, rfl, hi⟩ := (h3 h).1 v hx |>.1 c hc hv'
    exact ⟨_, by rw [hg, e, hv], i, hi, rfl⟩
  · rw [hg, ((h3 h).1 v hx).2 hv']; rfl
  · rw [hg, (h3 h).2.1 e hx]; rfl
  · obtain ⟨t, ht, e⟩ := (h3 h).2.2 hx
    exact ⟨t, ht, by rw [hg, e]; rfl⟩

theorem findArgSpec_proven : FindArgSpec :=
  ⟨findInternalSpec_proven "find" 1, findInternalSpec_proven "rfind" (-1),
    index_of_find true (fun s x st en => findInternal s "index" x st en 1) pyBytesIndex
      (findInternalSpec_proven "index" 1) fun _ _ _ _ => rfl,
    index_of_find false (fun s x st en => findInternal s "rindex" x st en (-1)) pyBytesRindex
      (findInternalSpec_proven "rindex" (-1)) fun _ _ _ _ => rfl⟩

/-! ## count -/

/-- `r` counts `t` in `s` within the bounds: the rounds of the loop that repeats `find` from the end
of the previous match, and for an empty `t` the number of places. -/
def Counts (s : Seq) (st en : Option Int) (t : Seq) (r : Int) : Prop :=
  (t ≠ [] → r = countByFind s t en (s.length + 1) st) ∧
  (t = [] → r = if hi s st en < lo s st en then 0 else hi s st en - lo s st en + 1)

/-- `count`. Hypotheses: bytes, and `len(s) < sys.maxsize`, true of every object. -/
def CountFor (f : Seq → SArg → Int → Int → Tr Int) : Prop :=
  ∀ (s : Seq) (st en : Option Int), Bytes256 s → (s.length : Int) < ssizeMax →
    SearchArgFor (fun x => f s x (argStart st) (argEnd en))
      fun t r => ∃ n, r = .ok n ∧ Counts s st en t n

def CountArgSpec : Prop := CountFor pyBytesCount

def countRes (s sub : Seq) (start «end» : Int) : Int :=
  stringlibCount (window s (adjustIndices start «end» s.length).1
      ((adjustIndices start «end» s.length).2 - (adjustIndices start «end» s.length).1))
    ((adjustIndices start «end» s.length).2 - (adjustIndices start «end» s.length).1) sub ssizeMax

theorem countRes_counts (s t : Seq) (st en : Option Int) (hs : Bytes256 s) (ht : Bytes256 t)
    (hl : (s.length : Int) < ssizeMax) : Counts s st en t (countRes s t (argStart st) (argEnd en)) := by
  have h := bytesCountSpec_proven s t st en hs ht hl
  have he : ∀ u, bytesCountObj s (.bytes u) st en = .ok (countRes s u (argStart st) (argEnd en)) :=
    fun u => rfl
  dsimp only at h
  rw [he, he] at h
  refine ⟨fun hne => ?_, fun h0 => ?_⟩
  · have := h.1 hne; injection this
  · subst h0; have := h.2; injection this

theorem count_err (s : Seq) (x : SArg) (e : PyExc) (t : List Ev) (st en : Int)
    (h : parseArgsFindsByte "count" x = (.error e, t)) : pyBytesCount s x st en = (.error e, t) := by
  simp only [pyBytesCount, h, Tr.bind_error]

theorem count_buf (s : Seq) (x : SArg) (t : Seq) (st en : Int) (h : x.buffer = some (.ok t)) :
    pyBytesCount s x st en = (.ok (countRes s t st en), [.getBuffer x.id, .release x.id]) := by
  simp only [pyBytesCount, countRes, parse_keep _ x _ h, needle, getBuffer, h, releaseIf, release, Tr.bind_ok,
    Tr.pure_eq, List.nil_append, List.append_nil, List.singleton_append]

theorem count_byte (s : Seq) (x : SArg) (c : Nat) (hc : c < 256) (st en : Int) (h : x.buffer = none)
    (hx : x.index = some (.ok (c : Int))) :
    pyBytesCount s x st en = (.ok (countRes s [c] st en), [.index x.id]) := by
  simp only [pyBytesCount, countRes, parse_byte _ x c hc h hx, needle, releaseIf, Tr.bind_ok,
    Tr.pure_eq, List.append_nil]

theorem count_buf_err (s : Seq) (x : SArg) (e : PyExc) (st en : Int) (h : x.buffer = some (.error e)) :
    pyBytesCount s x st en = (.error e, [.getBuffer x.id]) := by
  simp only [pyBytesCount, parse_keep _ x _ h, needle, getBuffer, h, Tr.bind_ok, Tr.bind_error,
    List.nil_append]

theorem countArgSpec_proven : CountArgSpec := by
  intro s st en hs hl x
  dsimp only
  refine ⟨fun t h ht => ?_, fun e h => count_buf_err s x e _ _ h, fun h =>
    ⟨fun v hx => ⟨fun c hc hv => ?_, fun hv => ?_⟩, fun e hx => ?_, fun hx => ?_⟩⟩
  · exact ⟨_, count_buf s x t _ _ h, _, rfl, countRes_counts s t st en hs ht hl⟩
  · subst hv
    exact ⟨_, count_byte s x c hc _ _ h hx, _, rfl, countRes_counts s [c] st en hs (byte256 hc) hl⟩
  · exact count_err _ _ _ _ _ _ (parse_range _ x v hv h hx)
  · exact count_err _ _ _ _ _ _ (parse_raise _ x e h hx)
  · exact ⟨_, cut_isCut _ _, count_err _ _ _ _ _ _ (parse_neither _ x h hx)⟩

/-! ## in -/

/-- `x in b`. `__index__` is asked first, also of an object with a buffer: a value in `range(256)` is
byte membership and any other value the `ValueError`. When there is no value (no `__index__`, or it
raised, whatever it raised) the buffer protocol is asked: `x`'s bytes occur in `b`, with the buffer
released, or the exception of the buffer request, or, for an object without a buffer,
`TypeError("a bytes-like object is required, not 'T'")` with at most 100 bytes of the name. -/
def ContainsFor (f : Seq → SArg → Tr Bool) : Prop :=
  ∀ (s : Seq) (x : SArg),
    (∀ v : Int, x.index = some (.ok v) →
      (∀ c : Nat, c < 256 → v = c → ∃ r, f s x = (.ok r, [.index x.id]) ∧ (r = true ↔ c ∈ s)) ∧
      (v < 0 ∨ 256 ≤ v →
        f s x = (.error (.valueError "byte must be in range(0, 256)"), [.index x.id]))) ∧
    ((x.index = none ∨ ∃ e, x.index = some (.error e)) →
      (∀ t, x.buffer = some (.ok t) →
        ∃ r, f s x = (.ok r, [.index x.id, .getBuffer x.id, .release x.id]) ∧ (r = true ↔ ∃ i, Occ s t i)) ∧
      (∀ e, x.buffer = some (.error e) → f s x = (.error e, [.index x.id, .getBuffer x.id])) ∧
      (x.buffer = none → ∃ t, IsCut 100 x.typeName t ∧
        f s x = (.error (.typeError ("a bytes-like object is required, not '" ++ t ++ "'")),
          [.index x.id, .getBuffer x.id])))

def ContainsArgSpec : Prop := ContainsFor pyBytesContains

theorem containsArgSpec_proven : ContainsArgSpec := by
  intro s x
  refine ⟨fun v hx => ⟨fun c hc hv => ?_, fun hv => ?_⟩, fun hx => ?_⟩
  · subst hv
    have h1 : ¬ ((c : Int) < 0 ∨ (c : Int) ≥ 256) := by omega
    refine ⟨s.contains c, ?_, by simp⟩
    simp only [pyBytesContains, asSsizeNull, hx, clamp_small c hc, Tr.attempt_eq, Tr.bind_ok, h1,
      ↓reduceIte, Tr.pure_eq, Int.toNat_natCast, List.append_nil]
  · have h1 : clampSsize v < 0 ∨ clampSsize v ≥ 256 := by
      have := clamp_big v hv; omega
    simp only [pyBytesContains, asSsizeNull, hx, Tr.attempt_eq, Tr.bind_ok, h1,
      ↓reduceIte, Tr.raise_eq, List.append_nil]
  · have hidx : ∃ e, asSsizeNull x = (.error e, [.index x.id]) := by
      rcases hx with h | ⟨e, h⟩
      · exact ⟨_, by simp only [asSsizeNull, h]; rfl⟩
      · exact ⟨e, by simp only [asSsizeNull, h]⟩
    obtain ⟨e0, h0⟩ := hidx
    refine ⟨fun t h => ?_, fun e h => ?_, fun h => ⟨_, cut_isCut _ _, ?_⟩⟩
    · obtain ⟨r, hr, hi⟩ := containsSub_proven s t
      have hr' : (.ok (decide (stringlibFind s t 0 ≥ 0)) : Py Bool) = .ok r := hr
      refine ⟨r, ?_, hi⟩
      simp only [pyBytesContains, h0, Tr.attempt_eq, Tr.bind_ok, getBuffer, h, release, Tr.pure_eq, hr',
        List.append_nil, List.cons_append, List.nil_append]
    · simp only [pyBytesContains, h0, Tr.attempt_eq, Tr.bind_ok, getBuffer, h, Tr.bind_error,
        List.cons_append, List.nil_append]
    · simp only [pyBytesContains, h0, Tr.attempt_eq, Tr.bind_ok, getBuffer, h, Tr.bind_error,
        List.cons_append, List.nil_append]

/-! ## startswith, endswith -/

/-- `t` stands at the beginning of `s[lo:hi]`. -/
def StartsAt (s : Seq) (st en : Option Int) (t : Seq) : Prop :=
  lo s st en + t.length ≤ hi s st en ∧ Occ s t (lo s st en).toNat

/-- `t` stands at the end of `s[lo:hi]`. -/
def EndsAt (s : Seq) (st en : Option Int) (t : Seq) : Prop :=
  lo s st en + t.length ≤ hi s st en ∧ Occ s t (hi s st en - t.length).toNat

/-- `Gives x r evs`: asked for its bytes, `x` gives `r`, and `evs` are the requests. A `bytes` gives
its stored bytes and is asked nothing; any other object is asked for a buffer, which is released;
an object without one gives the `TypeError` with at most 100 bytes of its type name. -/
inductive Gives (x : SArg) : Py Seq → List Ev → Prop where
  | bytes (t : Seq) (h : x.bytesVal = some t) : Gives x (.ok t) []
  | buffer (t : Seq) (h : x.bytesVal = none) (hb : x.buffer = some (.ok t)) :
      Gives x (.ok t) [.getBuffer x.id, .release x.id]
  | refused (e : PyExc) (h : x.bytesVal = none) (hb : x.buffer = some (.error e)) :
      Gives x (.error e) [.getBuffer x.id]
  | noBuffer (t : String) (h : x.bytesVal = none) (hb : x.buffer = none) (ht : IsCut 100 x.typeName t) :
      Gives x (.error (.typeError ("a bytes-like object is required, not '" ++ t ++ "'"))) [.getBuffer x.id]

/-- `tailmatch`: whether the bytes of `substr` stand at the start (`direction < 0`) or the end of the
bounds; an exception of the buffer request is the result. -/
def TailmatchFor (f : Seq → SArg → Int → Int → Int → Tr Bool) : Prop :=
  ∀ (s : Seq) (x : SArg) (st en : Option Int) (dir : Int) (r : Py Seq) (evs : List Ev), Gives x r evs →
    (∀ t, r = .ok t → ∃ b, f s x (argStart st) (argEnd en) dir = (.ok b, evs) ∧
      (b = true ↔ if dir < 0 then StartsAt s st en t else EndsAt s st en t)) ∧
    (∀ e, r = .error e → f s x (argStart st) (argEnd en) dir = (.error e, evs))

def TailmatchArgSpec : Prop := TailmatchFor tailmatch

theorem isCut_unique {n : Nat} {s t u : String} (h1 : IsCut n s t) (h2 : IsCut n s u) : t = u := by
  have hl : t.toList.length = u.toList.length :=
    Nat.le_antisymm (h2.2.2 _ h1.1 h1.2.1) (h1.2.2 _ h2.1 h2.2.1)
  have : t.toList = u.toList := by
    rw [List.prefix_iff_eq_take.mp h1.1, List.prefix_iff_eq_take.mp h2.1, hl]
  exact String.toList_inj.mp this

theorem match_iff (s t : Seq) (st en : Option Int) (dir : Int) :
    (bytesTailmatch s t (argStart st) (argEnd en) (decide (dir ≥ 0)) = true) ↔
      if dir < 0 then StartsAt s st en t else EndsAt s st en t := by
  have h := tailmatchSpec_proven s t (argStart st) (argEnd en)
  dsimp only at h
  by_cases hd : dir < 0
  · have hd' : ¬ dir ≥ 0 := by omega
    simp only [hd, hd', decide_false, ↓reduceIte]
    exact h.1
  · have hd' : dir ≥ 0 := by omega
    simp only [hd, hd', decide_true, ↓reduceIte]
    exact h.2

theorem tailmatchArgSpec_proven : TailmatchArgSpec := by
  intro s x st en dir r evs hg
  cases hg with
  | bytes t h =>
    refine ⟨fun u hu => ?_, fun e he => by cases he⟩
    cases hu
    exact ⟨_, by simp only [tailmatch, h, Tr.pure_eq], match_iff s t st en dir⟩
  | buffer t h hb =>
    refine ⟨fun u hu => ?_, fun e he => by cases he⟩
    cases hu
    exact ⟨_, by simp only [tailmatch, h, getBuffer, hb, release, Tr.bind_ok, Tr.pure_eq, List.append_nil,
      List.singleton_append], match_iff s t st en dir⟩
  | refused e h hb =>
    refine ⟨fun u hu => (by cases hu), fun e' he => ?_⟩
    cases he
    simp only [tailmatch, h, getBuffer, hb, Tr.bind_error]
  | noBuffer t h hb ht =>
    refine ⟨fun u hu => (by cases hu), fun e' he => ?_⟩
    cases he
    rw [isCut_unique ht (cut_isCut 100 x.typeName)]
    simp only [tailmatch, h, getBuffer, hb, Tr.bind_error]

/-- `x` gives its bytes and they do not match (`At`), after the requests `evs`. -/
def Misses (At : Seq → Prop) (x : SArg) (evs : List Ev) : Prop := ∃ t, Gives x (.ok t) evs ∧ ¬ At t

/-- Every item misses; the requests of all of them, in order. -/
inductive AllMiss (At : Seq → Prop) : List SArg → List Ev → Prop where
  | nil : AllMiss At [] []
  | cons {x : SArg} {xs : List SArg} {e1 e2 : List Ev} (h : Misses At x e1) (hs : AllMiss At xs e2) :
      AllMiss At (x :: xs) (e1 ++ e2)

/-- `startswith`/`endswith` with the method's name `fname`, for every object and every tuple:
* one object: whether its bytes match; when the request for them raises a `TypeError` (a subclass
  too) the result is `TypeError('<fname> first arg must be bytes or a tuple of bytes, not T')`, with
  the whole type name, and any other exception is passed on;
* a tuple: the first item that does not miss decides, and no later item is asked anything. If it
  matches the result is True; if the request for its bytes raises, that exception is the result, a
  `TypeError` too and unchanged. When every item misses, and for `()`, the result is False. -/
def AffixFor (fname : String) (At : Seq → Option Int → Option Int → Seq → Prop)
    (f : Seq → Affixes → Int → Int → Tr Bool) : Prop :=
  ∀ (s : Seq) (st en : Option Int),
    (∀ (x : SArg) (r : Py Seq) (evs : List Ev), Gives x r evs →
      (∀ t, r = .ok t → ∃ b, f s (.one x) (argStart st) (argEnd en) = (.ok b, evs) ∧
        (b = true ↔ At s st en t)) ∧
      (∀ e, r = .error e → f s (.one x) (argStart st) (argEnd en) =
        (.error (if isTypeError e then
          .typeError (fname ++ " first arg must be bytes or a tuple of bytes, not " ++ x.typeName)
          else e), evs))) ∧
    (∀ (pre : List SArg) (evs0 : List Ev), AllMiss (At s st en) pre evs0 →
      f s (.tuple pre) (argStart st) (argEnd en) = (.ok false, evs0) ∧
      ∀ (x : SArg) (post : List SArg) (r : Py Seq) (evs : List Ev), Gives x r evs →
        (∀ t, r = .ok t → At s st en t →
          f s (.tuple (pre ++ x :: post)) (argStart st) (argEnd en) = (.ok true, evs0 ++ evs)) ∧
        (∀ e, r = .error e →
          f s (.tuple (pre ++ x :: post)) (argStart st) (argEnd en) = (.error e, evs0 ++ evs)))

/-- The places `direction` stands for. -/
def AtDir (dir : Int) (s : Seq) (st en : Option Int) (t : Seq) : Prop :=
  if dir < 0 then StartsAt s st en t else EndsAt s st en t

/-- `_Py_bytes_tailmatch`, for every name and direction. -/
def TailmatchObjFor (f : Seq → String → Affixes → Int → Int → Int → Tr Bool) : Prop :=
  ∀ (fname : String) (dir : Int), AffixFor fname (AtDir dir) fun s x st en => f s fname x st en dir

def TailmatchObjSpec : Prop := TailmatchObjFor pyBytesTailmatch
def StartswithSpec : Prop := AffixFor "startswith" StartsAt pyBytesStartswith
def EndswithSpec : Prop := AffixFor "endswith" EndsAt pyBytesEndswith

theorem tailmatch_miss (s : Seq) (st en : Option Int) (dir : Int) (x : SArg) (evs : List Ev)
    (h : Misses (AtDir dir s st en) x evs) :
    tailmatch s x (argStart st) (argEnd en) dir = (.ok false, evs) := by
  obtain ⟨t, hg, hn⟩ := h
  obtain ⟨b, hb, hi⟩ := (tailmatchArgSpec_proven s x st en dir _ _ hg).1 t rfl
  cases b with
  | false => exact hb
  | true => exact absurd (hi.mp rfl) hn

theorem tailLoop_pre (s : Seq) (st en : Option Int) (dir : Int) (pre : List SArg) (evs0 : List Ev)
    (h : AllMiss (AtDir dir s st en) pre evs0) (rest : List SArg) :
    tailLoop s (argStart st) (argEnd en) dir (pre ++ rest) =
      ((tailLoop s (argStart st) (argEnd en) dir rest).1,
        evs0 ++ (tailLoop s (argStart st) (argEnd en) dir rest).2) := by
  induction h with
  | nil => rfl
  | cons h _ ih =>
    simp only [List.cons_append, tailLoop, tailmatch_miss s st en dir _ _ h, Tr.bind_ok, Bool.false_eq_true,
      ↓reduceIte, ih, List.append_assoc]

theorem tailmatchObjSpec_proven : TailmatchObjSpec := by
  intro fname dir s st en
  refine ⟨fun x r evs hg => ⟨fun t ht => ?_, fun e he => ?_⟩, fun pre evs0 hp => ⟨?_, fun x post r evs hg =>
    ⟨fun t ht ha => ?_, fun e he => ?_⟩⟩⟩
  · obtain ⟨b, hb, hi⟩ := (tailmatchArgSpec_proven s x st en dir r evs hg).1 t ht
    exact ⟨b, by simp only [pyBytesTailmatch, hb, Tr.attempt_eq, Tr.bind_ok, Tr.pure_eq, List.append_nil], hi⟩
  · have hb := (tailmatchArgSpec_proven s x st en dir r evs hg).2 e he
    simp only [pyBytesTailmatch, hb, Tr.attempt_eq, Tr.bind_ok, Tr.raise_eq]
    cases isTypeError e <;> simp
  · have h := tailLoop_pre s st en dir pre evs0 hp []
    rw [List.append_nil] at h
    simp only [pyBytesTailmatch, h, tailLoop, Tr.pure_eq, List.append_nil]
  · obtain ⟨b, hb, hi⟩ := (tailmatchArgSpec_proven s x st en dir r evs hg).1 t ht
    have hbt : b = true := hi.mpr ha
    subst hbt
    simp only [pyBytesTailmatch, tailLoop_pre s st en dir pre evs0 hp, tailLoop, hb, Tr.bind_ok, ↓reduceIte,
      Tr.pure_eq, List.append_nil]
  · have hb := (tailmatchArgSpec_proven s x st en dir r evs hg).2 e he
    simp only [pyBytesTailmatch, tailLoop_pre s st en dir pre evs0 hp, tailLoop, hb, Tr.bind_error]

theorem startswithSpec_proven : StartswithSpec := tailmatchObjSpec_proven "startswith" (-1)

theorem endswithSpec_proven : EndswithSpec := tailmatchObjSpec_proven "endswith" 1

end PyLean.BytesObj.Bytes.Search
