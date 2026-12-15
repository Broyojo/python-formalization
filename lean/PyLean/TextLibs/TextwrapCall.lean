import PyLean.TextLibs.TextwrapShorten
import PyLean.TextLibs.TextwrapDedent

/-!
Calling the module functions `wrap`, `fill`, `shorten`, `dedent` and `indent` (`Lib/textwrap.py:373-469`):
the argument binding of `initialize_locals` (Python/ceval.c:1738-1935, `bindArgs` in
`TextwrapFull.lean`) and then the body. Binding comes first: `shorten('a', 5, text='x', max_lines=2)` is
"shorten() got multiple values for argument 'text'", not the `max_lines` collision of the body.
-/

namespace PyLean.TextLibs.Textwrap

open PyLean

/-- Keyword names that pass the keyword loop of `initialize_locals`: a parameter that no positional
argument bound, or (with `**kwargs`) another name, and no parameter twice. -/
def KwOkS (s : Sig) (npos : Nat) (pre : List String) : Prop :=
  (∀ n ∈ pre, n ∈ s.params → n ∉ s.params.take npos) ∧ (∀ n ∈ pre, n ∉ s.params → s.varkw = true) ∧
  (pre.filter (fun n => s.params.contains n)).Nodup

theorem KwOkS.tail {s : Sig} {npos : Nat} {n : String} {pre : List String} (h : KwOkS s npos (n :: pre)) :
    KwOkS s npos pre := by
  refine ⟨fun m hm => h.1 m (by simp [hm]), fun m hm => h.2.1 m (by simp [hm]), ?_⟩
  have := h.2.2
  by_cases hp : s.params.contains n = true
  · rw [List.filter_cons_of_pos hp] at this; exact (List.nodup_cons.mp this).2
  · rw [List.filter_cons_of_neg hp] at this; exact this

theorem contains_false {l : List String} {n : String} (h : n ∉ l) : l.contains n = false := by
  cases hc : l.contains n with
  | false => rfl
  | true => exact absurd (List.contains_iff_mem.mp hc) h

theorem sigKwLoop_pre (s : Sig) (npos : Nat) : ∀ (pre rest seen : List String),
    KwOkS s npos pre → (∀ n ∈ pre, n ∈ s.params → n ∉ seen) →
    sigKwLoop s npos seen (pre ++ rest) =
      sigKwLoop s npos ((pre.filter (fun n => s.params.contains n)).reverse ++ seen) rest := by
  intro pre
  induction pre with
  | nil => intro rest seen _ _; simp
  | cons n pre ih =>
    intro rest seen hok hseen
    have hok' := hok.tail
    by_cases hp : n ∈ s.params
    · have hc : s.params.contains n = true := List.contains_iff_mem.mpr hp
      have h1 : n ∉ s.params.take npos := hok.1 n (by simp) hp
      have h2 : n ∉ seen := hseen n (by simp) hp
      have hnd := hok.2.2
      rw [List.filter_cons_of_pos hc] at hnd
      have hnin : n ∉ pre.filter (fun n => s.params.contains n) := (List.nodup_cons.mp hnd).1
      have step : sigKwLoop s npos seen (n :: (pre ++ rest)) = sigKwLoop s npos (n :: seen) (pre ++ rest) := by
        simp [sigKwLoop, hp, h1, h2]
      rw [List.cons_append, step, ih rest (n :: seen) hok' ?_]
      · rw [List.filter_cons_of_pos hc]
        simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
      · intro m hm hmp hmin
        simp only [List.mem_cons] at hmin
        rcases hmin with rfl | hmin
        · exact hnin (List.mem_filter.mpr ⟨hm, List.contains_iff_mem.mpr hmp⟩)
        · exact hseen m (by simp [hm]) hmp hmin
    · have hc : s.params.contains n = false := contains_false hp
      have hv := hok.2.1 n (by simp) hp
      have step : sigKwLoop s npos seen (n :: (pre ++ rest)) = sigKwLoop s npos seen (pre ++ rest) := by
        simp [sigKwLoop, hp, hv]
      rw [List.cons_append, step, ih rest seen hok' (fun m hm => hseen m (by simp [hm]))]
      rw [List.filter_cons_of_neg (by rw [hc]; decide : ¬ s.params.contains n = true)]

theorem bindArgs_kwErr (s : Sig) (npos : Nat) (names : List String) (e : PyExc)
    (h : sigKwLoop s npos [] names = .error e) : bindArgs s npos names = .error e := by
  unfold bindArgs; rw [h]; rfl

theorem sigKwLoop_ok (s : Sig) (npos : Nat) (names : List String) (h : KwOkS s npos names) :
    sigKwLoop s npos [] names = .ok () := by
  have := sigKwLoop_pre s npos names [] [] h (by simp)
  rw [List.append_nil] at this; rw [this]; rfl

/-- `initialize_locals` (Python/ceval.c:1738-1935) for a signature of positional-or-keyword
parameters, for every count of positional arguments and every list of keyword names: the first
keyword (in call order) that names a parameter already bound, by a positional argument or an earlier
keyword, is "got multiple values"; the first that names no parameter, without `**kwargs`, is
"unexpected keyword argument". When every keyword passes: more positional arguments than parameters
is `too_many_positional`; then the required parameters bound neither way (`sigMissingNames`, which is
`sigMissingNames_eq`) are `missing_arguments`, in parameter order; else binding succeeds. -/
def BindArgs : Prop :=
  ∀ (s : Sig) (npos : Nat) (names : List String),
    (∀ pre n post, names = pre ++ n :: post → KwOkS s npos pre →
      (n ∈ s.params → (n ∈ s.params.take npos ∨ n ∈ pre) →
        bindArgs s npos names = .error (.typeError s!"{s.fname}() got multiple values for argument '{n}'")) ∧
      (n ∉ s.params → s.varkw = false →
        bindArgs s npos names = .error (.typeError s!"~{s.fname}() got an unexpected keyword argument '{n}'"))) ∧
    (KwOkS s npos names → s.params.length < npos →
      bindArgs s npos names = .error (.typeError (sigTooMany s npos))) ∧
    (KwOkS s npos names → npos ≤ s.params.length →
      (sigMissingNames s npos names ≠ [] →
        bindArgs s npos names = .error (.typeError (sigMissing s (sigMissingNames s npos names)))) ∧
      (sigMissingNames s npos names = [] → bindArgs s npos names = .ok ()))

theorem sigMissingNames_eq (s : Sig) (npos : Nat) (names : List String) :
    sigMissingNames s npos names = ((s.params.take (s.params.length - s.ndef)).drop npos).filter (· ∉ names) := by
  unfold sigMissingNames
  apply List.filter_congr
  intro p _
  by_cases h : p ∈ names
  · simp [h, List.contains_iff_mem.mpr h]
  · simp [h, contains_false h]

theorem bindArgs_proven : BindArgs := by
  intro s npos names
  refine ⟨?_, ?_, ?_⟩
  · intro pre n post hn hok
    have hpre := sigKwLoop_pre s npos pre (n :: post) [] hok (by simp)
    simp only [List.append_nil] at hpre
    refine ⟨?_, ?_⟩
    · intro hp hin
      apply bindArgs_kwErr; rw [hn, hpre]
      have hc : s.params.contains n = true := List.contains_iff_mem.mpr hp
      have hd : n ∈ s.params.take npos ∨ n ∈ (pre.filter fun n => s.params.contains n).reverse := by
        rcases hin with h | h
        · exact .inl h
        · exact .inr (by simp [h, hp])
      have : sigKwLoop s npos (pre.filter fun n => s.params.contains n).reverse (n :: post) =
          .error (.typeError s!"{s.fname}() got multiple values for argument '{n}'") := by
        simp only [sigKwLoop, hc, if_true, List.contains_iff_mem]
        rw [if_pos (by simpa using hd)]
      exact this
    · intro hp hv
      apply bindArgs_kwErr; rw [hn, hpre]
      simp only [sigKwLoop, contains_false hp, hv]; rfl
  · intro hok hlt
    unfold bindArgs; rw [sigKwLoop_ok s npos names hok]
    simp only [hlt, if_true]; rfl
  · intro hok hle
    have hnlt : ¬ s.params.length < npos := by omega
    refine ⟨?_, ?_⟩
    · intro hm
      unfold bindArgs; rw [sigKwLoop_ok s npos names hok]
      cases h : sigMissingNames s npos names with
      | nil => exact absurd h hm
      | cons x xs =>
        simp only [hnlt, if_false, h, List.isEmpty_cons, Bool.not_false, if_true]; rfl
    · intro hm
      unfold bindArgs; rw [sigKwLoop_ok s npos names hok]
      simp only [hnlt, if_false, hm, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true]; rfl

/-! ### Helpers for the per-function statements -/

theorem call_err {α : Type} {x : Py Unit} {f : Unit → Py α} {m m' : String}
    (h : x = .error (.typeError m)) (hm : m = m') : (x >>= f) = .error (.typeError m') := by
  subst hm; rw [h]; rfl

theorem call_ok {α : Type} {x : Py Unit} {f : Unit → Py α} (h : x = .ok ()) : (x >>= f) = f () := by
  rw [h]; rfl

theorem textArg_ok (pos : List PArg) (tkw : List Nat) (h : ∀ a, pos[0]? = some a → ∃ t, a = .str t) :
    textArg pos tkw = .ok (match pos[0]? with | some (PArg.str t) => t | _ => tkw) := by
  unfold textArg
  cases h0 : pos[0]? with
  | none => rfl
  | some a => obtain ⟨t, rfl⟩ := h a h0; rfl

theorem toKwargs_tw (s : Sig) (hs : s.params = ["text", "width"]) (kws : List Kw) :
    toKwargs s kws = kws.filter (fun k => k.name != "text" && k.name != "width") := by
  unfold toKwargs; rw [hs]
  congr 1; funext k
  by_cases h1 : k.name = "text"
  · simp [h1]
  · by_cases h2 : k.name = "width"
    · simp [h2]
    · simp [h1, h2]

theorem names_split (kws pre post : List Kw) (k : Kw) (h : kws = pre ++ k :: post) :
    kws.map Kw.name = pre.map Kw.name ++ k.name :: post.map Kw.name := by
  subst h; simp

theorem names_split2 {α : Type} (kws pre post : List (String × α)) (n : String) (a : α)
    (h : kws = pre ++ (n, a) :: post) : kws.map (·.1) = pre.map (·.1) ++ n :: post.map (·.1) := by
  subst h; simp

/-! ### `shorten` -/

/-- `shorten(*pos, **kws)`, `Lib/textwrap.py:398-411`, for every call (a `text=` keyword is
`Kw.other "text"` with the value `tkw`; a `width=` keyword is `Kw.width`): the binding of
`shorten(text, width, **kwargs)` first, the first keyword in order that rebinds `text` or `width` being
"got multiple values"; then more than two positional arguments; then a missing `text` and/or `width`;
only then the body (`ShortenWhole`), with `text` and `width` as bound and `**kwargs` the other
keywords in order. -/
def ShortenCall : Prop :=
  ∀ (pos : List PArg) (kws : List Kw) (tkw : List Nat), (∀ k ∈ kws, k ≠ .other "width") →
    let names := kws.map Kw.name
    (∀ pre k post, kws = pre ++ k :: post → KwOkS shortenSig pos.length (pre.map Kw.name) →
      (k.name = "text" → (pos ≠ [] ∨ "text" ∈ pre.map Kw.name) →
        shortenCall pos kws tkw = .error (.typeError "shorten() got multiple values for argument 'text'")) ∧
      (k.name = "width" → (1 < pos.length ∨ "width" ∈ pre.map Kw.name) →
        shortenCall pos kws tkw = .error (.typeError "shorten() got multiple values for argument 'width'"))) ∧
    (KwOkS shortenSig pos.length names → 2 < pos.length →
      shortenCall pos kws tkw =
        .error (.typeError s!"shorten() takes 2 positional arguments but {pos.length} were given")) ∧
    (KwOkS shortenSig pos.length names → pos = [] → "text" ∉ names → "width" ∉ names →
      shortenCall pos kws tkw =
        .error (.typeError "shorten() missing 2 required positional arguments: 'text' and 'width'")) ∧
    (KwOkS shortenSig pos.length names → pos = [] → "text" ∉ names → "width" ∈ names →
      shortenCall pos kws tkw = .error (.typeError "shorten() missing 1 required positional argument: 'text'")) ∧
    (KwOkS shortenSig pos.length names → pos.length ≤ 1 → (pos ≠ [] ∨ "text" ∈ names) → "width" ∉ names →
      shortenCall pos kws tkw = .error (.typeError "shorten() missing 1 required positional argument: 'width'")) ∧
    (KwOkS shortenSig pos.length names → pos.length ≤ 2 → (pos ≠ [] ∨ "text" ∈ names) →
      (1 < pos.length ∨ "width" ∈ names) →
      (∀ a, pos[0]? = some a → ∃ t, a = .str t) → (∀ a, pos[1]? = some a → ∃ v, a = .int v) →
      shortenCall pos kws tkw = shortenM (match pos[0]? with | some (PArg.str t) => t | _ => tkw)
        (match pos[1]? with | some (PArg.int v) => v | _ => lastOr selWidth kws 70)
        (kws.filter (fun k => k.name != "text" && k.name != "width")))

theorem take_tw (n : Nat) (hn : 1 ≤ n) : "text" ∈ (["text", "width"].take n) := by
  match n, hn with
  | 1, _ => simp
  | n + 2, _ => simp

theorem take_tw2 (n : Nat) (hn : 2 ≤ n) : "width" ∈ (["text", "width"].take n) := by
  match n, hn with
  | n + 2, _ => simp

theorem shortenCall_proven : ShortenCall := by
  intro pos kws tkw hw names
  have B := bindArgs_proven shortenSig pos.length names
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro pre k post hk hok
    have hB := B.1 (pre.map Kw.name) k.name (post.map Kw.name) (names_split kws pre post k hk) hok
    refine ⟨?_, ?_⟩
    · intro ht hin
      have := hB.1 (by rw [ht]; simp [shortenSig]) (by
        rw [ht]; rcases hin with h | h
        · left; exact take_tw _ (by cases pos <;> simp_all)
        · right; exact h)
      unfold shortenCall; exact call_err this (by rw [ht]; decide +kernel)
    · intro ht hin
      have := hB.1 (by rw [ht]; simp [shortenSig]) (by
        rw [ht]; rcases hin with h | h
        · left; exact take_tw2 _ (by omega)
        · right; exact h)
      unfold shortenCall; exact call_err this (by rw [ht]; decide +kernel)
  · intro hok hlt
    unfold shortenCall
    exact call_err (B.2.1 hok (by simp [shortenSig]; omega))
      (by simp [sigTooMany, shortenSig, show pos.length ≠ 1 by omega]; decide +kernel)
  · intro hok hp ht hwn
    subst hp
    have hmiss : sigMissingNames shortenSig ([] : List PArg).length names = ["text", "width"] := by
      rw [sigMissingNames_eq]; simp [shortenSig, ht, hwn]
    have hm := (B.2.2 hok (by simp [shortenSig])).1 (by rw [hmiss]; simp)
    rw [hmiss] at hm
    unfold shortenCall
    exact call_err hm (by decide +kernel)
  · intro hok hp ht hwn
    subst hp
    have hmiss : sigMissingNames shortenSig ([] : List PArg).length names = ["text"] := by
      rw [sigMissingNames_eq]; simp [shortenSig, ht, hwn]
    have hm := (B.2.2 hok (by simp [shortenSig])).1 (by rw [hmiss]; simp)
    rw [hmiss] at hm
    unfold shortenCall
    exact call_err hm (by decide +kernel)
  · intro hok hl ht hwn
    have hmiss : sigMissingNames shortenSig pos.length names = ["width"] := by
      rw [sigMissingNames_eq]
      match pos, hl, ht with
      | [], _, ht =>
        have : "text" ∈ names := by simpa using ht
        simp [shortenSig, hwn, this]
      | [_], _, _ => simp [shortenSig, hwn]
    have hm := (B.2.2 hok (by simp [shortenSig]; omega)).1 (by rw [hmiss]; simp)
    rw [hmiss] at hm
    unfold shortenCall
    exact call_err hm (by decide +kernel)
  · intro hok hl ht hwi h0 h1
    have hmiss : sigMissingNames shortenSig pos.length names = [] := by
      rw [sigMissingNames_eq]
      match pos, hl, ht, hwi with
      | [], _, ht, hwi => simp at ht hwi; simp [shortenSig, ht, hwi]
      | [_], _, _, hwi => simp at hwi; simp [shortenSig, hwi]
      | [_, _], _, _, _ => simp [shortenSig]
    have hm := (B.2.2 hok (by simp [shortenSig]; omega)).2 hmiss
    unfold shortenCall
    rw [call_ok hm]
    rw [textArg_ok pos tkw h0, asInt_ok _ _ h1, kwWidth_eq, toKwargs_tw shortenSig rfl]
    rfl

/-! ### `wrap` and `fill` -/

/-- `wrap(*pos, **kws)` and `fill`, `Lib/textwrap.py:373-396`, for every call (a `text=` keyword is
`Kw.other "text"` with the value `tkw`; a `width=` keyword is `Kw.width`): the binding of
`wrap(text, width=70, **kwargs)` first: the first keyword in order that rebinds `text` or `width` is
"got multiple values"; then more than two positional arguments; then a missing `text`; else the result
is `TextWrapper(width=W, **rest).wrap(T)` (`.fill`), `T` and `W` as bound (`W` 70 by default), `rest`
the other keywords in order. Called with `text` positionally, this is the same function as `modWrap`
/ `modFill` (`ModWrapFill`), whose binding is written for that call shape alone. -/
def WrapFillCall : Prop :=
  ∀ (pos : List PArg) (kws : List Kw) (tkw : List Nat), (∀ k ∈ kws, k ≠ .other "width") →
    let names := kws.map Kw.name
    (∀ pre k post, kws = pre ++ k :: post → KwOkS wrapSig pos.length (pre.map Kw.name) →
      (k.name = "text" → (pos ≠ [] ∨ "text" ∈ pre.map Kw.name) →
        wrapCall pos kws tkw = .error (.typeError "wrap() got multiple values for argument 'text'") ∧
        fillCall pos kws tkw = .error (.typeError "fill() got multiple values for argument 'text'")) ∧
      (k.name = "width" → (1 < pos.length ∨ "width" ∈ pre.map Kw.name) →
        wrapCall pos kws tkw = .error (.typeError "wrap() got multiple values for argument 'width'") ∧
        fillCall pos kws tkw = .error (.typeError "fill() got multiple values for argument 'width'"))) ∧
    (KwOkS wrapSig pos.length names → 2 < pos.length →
      wrapCall pos kws tkw =
        .error (.typeError s!"wrap() takes from 1 to 2 positional arguments but {pos.length} were given") ∧
      fillCall pos kws tkw =
        .error (.typeError s!"fill() takes from 1 to 2 positional arguments but {pos.length} were given")) ∧
    (KwOkS wrapSig pos.length names → pos = [] → "text" ∉ names →
      wrapCall pos kws tkw = .error (.typeError "wrap() missing 1 required positional argument: 'text'") ∧
      fillCall pos kws tkw = .error (.typeError "fill() missing 1 required positional argument: 'text'")) ∧
    (KwOkS wrapSig pos.length names → pos.length ≤ 2 → (pos ≠ [] ∨ "text" ∈ names) →
      (∀ a, pos[0]? = some a → ∃ t, a = .str t) → (∀ a, pos[1]? = some a → ∃ v, a = .int v) →
      let T := match pos[0]? with | some (PArg.str t) => t | _ => tkw
      let W := match pos[1]? with | some (PArg.int v) => v | _ => lastOr selWidth kws 70
      let rest := kws.filter (fun k => k.name != "text" && k.name != "width")
      wrapCall pos kws tkw = (bindInit [] (.width W :: rest) >>= fun c => wrapM c T) ∧
      fillCall pos kws tkw = (bindInit [] (.width W :: rest) >>= fun c => fillM c T)) ∧
    (∀ text wpos, pos = .str text :: wpos →
      wrapCall pos kws tkw = modWrap text wpos kws ∧ fillCall pos kws tkw = modFill text wpos kws)

/-- With `text` positional, the keyword loop of `bindArgs` is `modKwCheck`. -/
theorem msg_eq (f a b : String) (h : a = b) : PyExc.typeError (toString f ++ a) = .typeError (toString f ++ b) := by
  rw [h]

theorem sigKwLoop_skip (s : Sig) (hp : s.params = ["text", "width"]) (hv : s.varkw = true) (n : String)
    (h1 : n ≠ "text") (h2 : n ≠ "width") (npos : Nat) (seen r : List String) :
    sigKwLoop s npos seen (n :: r) = sigKwLoop s npos seen r := by
  have : n ∉ s.params := by rw [hp]; simp [h1, h2]
  simp [sigKwLoop, this, hv]

theorem kwLoop_mod (s : Sig) (hp : s.params = ["text", "width"]) (hv : s.varkw = true) (wpos : List PArg) :
    ∀ (kws : List Kw) (seenW : Bool), (∀ k ∈ kws, k ≠ .other "width") →
      sigKwLoop s (wpos.length + 1) (if seenW then ["width"] else []) (kws.map Kw.name) =
        modKwCheck s.fname (!wpos.isEmpty) seenW kws := by
  intro kws
  induction kws with
  | nil => intro _ _; rfl
  | cons k r ih =>
    intro seenW hk
    have hr : ∀ k ∈ r, k ≠ .other "width" := fun k' h => hk k' (by simp [h])
    cases k with
    | width v =>
      have hc : s.params.contains "width" = true := by rw [hp]; decide
      have hd : ((s.params.take (wpos.length + 1)).contains "width" ||
          (if seenW then ["width"] else []).contains "width") = (!wpos.isEmpty || seenW) := by
        rw [hp]; cases wpos <;> cases seenW <;> simp
      simp only [List.map_cons, Kw.name, sigKwLoop, modKwCheck, hc, hd, if_true]
      cases h : (!wpos.isEmpty || seenW)
      · have hs : seenW = false := by cases seenW <;> simp_all
        subst hs
        simp only [Bool.false_eq_true, if_false]
        simpa using ih true hr
      · simp only [if_true, String.append_assoc]
        exact congrArg Except.error (msg_eq _ _ _ (by decide +kernel))
    | other n =>
      have hn : n ≠ "width" := fun h => hk (.other n) (by simp) (by rw [h])
      by_cases ht : n = "text"
      · subst ht
        have hc : s.params.contains "text" = true := by rw [hp]; decide
        have hd : ((s.params.take (wpos.length + 1)).contains "text" ||
            (if seenW then ["width"] else []).contains "text") = true := by
          rw [hp]; cases wpos <;> cases seenW <;> simp
        simp only [List.map_cons, Kw.name, sigKwLoop, modKwCheck, hc, hd, if_true, String.append_assoc]
        exact congrArg Except.error (msg_eq _ _ _ (by decide +kernel))
      · have hnc : s.params.contains n = false := by rw [hp]; simp [ht, hn]
        simp only [List.map_cons, Kw.name, sigKwLoop, modKwCheck, hnc, hv, ht, if_false, Bool.false_eq_true, if_true]
        exact ih seenW hr
    | _ =>
      all_goals
        simp only [List.map_cons]
        rw [sigKwLoop_skip s hp hv _ (by simp [Kw.name]) (by simp [Kw.name])]
        exact ih seenW hr

theorem modKwCheck_noText (fname : String) (hasPos : Bool) : ∀ (kws : List Kw) (seenW : Bool),
    modKwCheck fname hasPos seenW kws = .ok () → ∀ k ∈ kws, k ≠ .other "text" := by
  intro kws
  induction kws with
  | nil => intro _ _ k hk; simp at hk
  | cons k r ih =>
    intro seenW h k' hk'
    cases k with
    | width v =>
      simp only [modKwCheck] at h
      split at h
      · cases h
      · simp only [List.mem_cons] at hk'
        rcases hk' with rfl | hk'
        · simp
        · exact ih true h k' hk'
    | other n =>
      simp only [modKwCheck] at h
      split at h
      · cases h
      · rename_i hn
        simp only [List.mem_cons] at hk'
        rcases hk' with rfl | hk'
        · intro he; cases he; exact hn rfl
        · exact ih seenW h k' hk'
    | _ =>
      simp only [modKwCheck] at h
      simp only [List.mem_cons] at hk'
      rcases hk' with rfl | hk'
      · simp
      · exact ih seenW h k' hk'

theorem wrapCall_twin (s : Sig) (hs : s = wrapSig ∨ s = fillSig) (hp : s.params = ["text", "width"])
    (hv : s.varkw = true) (hd : s.ndef = 1)
    {β : Type} (body : Cfg → List Nat → Py β) (text : List Nat) (wpos : List PArg) (kws : List Kw) (tkw : List Nat)
    (hw : ∀ k ∈ kws, k ≠ .other "width") :
    modCall s body (.str text :: wpos) kws tkw = (modArgs s.fname wpos kws >>= fun w => body w text) := by
  unfold modCall bindArgs modArgs
  have hl := kwLoop_mod s hp hv wpos kws false hw
  simp only [Bool.false_eq_true, if_false] at hl
  simp only [List.length_cons]
  rw [hl]
  cases hm : modKwCheck s.fname (!wpos.isEmpty) false kws with
  | error e => rfl
  | ok u =>
    have hnt := modKwCheck_noText s.fname (!wpos.isEmpty) kws false hm
    have hf : toKwargs s kws = kws.filter (fun k => !isWkw k) := by
      rw [toKwargs_tw s hp]
      apply List.filter_congr
      intro k hk
      cases k with
      | other n =>
        have h1 : n ≠ "text" := fun h => hnt _ hk (by rw [h])
        have h2 : n ≠ "width" := fun h => hw _ hk (by rw [h])
        simp [Kw.name, isWkw, h1, h2]
      | _ => simp [Kw.name, isWkw]
    by_cases hlen : 1 < wpos.length
    · have h1 : s.params.length < wpos.length + 1 := by rw [hp]; simp; omega
      have hmsg : sigTooMany s (wpos.length + 1) =
          s!"{s.fname}() takes from 1 to 2 positional arguments but {wpos.length + 1} were given" := by
        have hne : wpos ≠ [] := by intro h; subst h; simp at hlen
        rcases hs with rfl | rfl <;>
          (simp [sigTooMany, wrapSig, fillSig, hne] <;> decide +kernel)
      simp only [h1, if_true, hlen, gt_iff_lt, hmsg]; rfl
    · have h1 : ¬ s.params.length < wpos.length + 1 := by rw [hp]; simp; omega
      have hmiss : sigMissingNames s (wpos.length + 1) (kws.map Kw.name) = [] := by
        simp [sigMissingNames, hp, hd]
      have hlen' : ¬ wpos.length > 1 := hlen
      have e1 : (PArg.str text :: wpos)[1]? = wpos[0]? := by simp
      have e0 : textArg (.str text :: wpos) tkw = .ok text := rfl
      simp only [h1, if_false, hmiss, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, hlen', hf, e1, e0]
      cases u
      simp only [bind, Except.bind, pure, Except.pure]
      cases asInt wpos[0]? (kwWidth kws) <;> rfl

theorem wrapFillCall_proven : WrapFillCall := by
  intro pos kws tkw hw names
  have B := bindArgs_proven wrapSig pos.length names
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro pre k post hk hok
    have hB := B.1 (pre.map Kw.name) k.name (post.map Kw.name) (names_split kws pre post k hk) hok
    have hBf := (bindArgs_proven fillSig pos.length names).1 (pre.map Kw.name) k.name (post.map Kw.name)
      (names_split kws pre post k hk) hok
    refine ⟨?_, ?_⟩
    · intro ht hin
      have hin' : k.name ∈ ["text", "width"].take pos.length ∨ k.name ∈ pre.map Kw.name := by
        rw [ht]; rcases hin with h | h
        · left; exact take_tw _ (by cases pos <;> simp_all)
        · right; exact h
      have h1 := hB.1 (by rw [ht]; simp [wrapSig]) hin'
      have h2 := hBf.1 (by rw [ht]; simp [fillSig]) hin'
      refine ⟨?_, ?_⟩
      · unfold wrapCall modCall; exact call_err h1 (by rw [ht]; decide +kernel)
      · unfold fillCall modCall; exact call_err h2 (by rw [ht]; decide +kernel)
    · intro ht hin
      have hin' : k.name ∈ ["text", "width"].take pos.length ∨ k.name ∈ pre.map Kw.name := by
        rw [ht]; rcases hin with h | h
        · left; exact take_tw2 _ (by omega)
        · right; exact h
      have h1 := hB.1 (by rw [ht]; simp [wrapSig]) hin'
      have h2 := hBf.1 (by rw [ht]; simp [fillSig]) hin'
      refine ⟨?_, ?_⟩
      · unfold wrapCall modCall; exact call_err h1 (by rw [ht]; decide +kernel)
      · unfold fillCall modCall; exact call_err h2 (by rw [ht]; decide +kernel)
  · intro hok hlt
    have hn1 : pos.length ≠ 1 := by omega
    have h1 := B.2.1 hok (by simp [wrapSig]; omega)
    have h2 := (bindArgs_proven fillSig pos.length names).2.1 hok (by simp [fillSig]; omega)
    refine ⟨?_, ?_⟩
    · unfold wrapCall modCall
      exact call_err h1 (by simp [sigTooMany, wrapSig, hn1] <;> decide +kernel)
    · unfold fillCall modCall
      exact call_err h2 (by simp [sigTooMany, fillSig, hn1] <;> decide +kernel)
  · intro hok hp ht
    subst hp
    have hmiss : sigMissingNames wrapSig ([] : List PArg).length names = ["text"] := by
      rw [sigMissingNames_eq]; simp [wrapSig, ht]
    have h1 := (B.2.2 hok (by simp [wrapSig])).1 (by rw [hmiss]; simp)
    have hf : sigMissingNames fillSig ([] : List PArg).length names = ["text"] := hmiss
    have h2 := ((bindArgs_proven fillSig ([] : List PArg).length names).2.2 hok (by simp [fillSig])).1 (by rw [hf]; simp)
    rw [hmiss] at h1
    rw [hf] at h2
    refine ⟨?_, ?_⟩
    · unfold wrapCall modCall; exact call_err h1 (by decide +kernel)
    · unfold fillCall modCall; exact call_err h2 (by decide +kernel)
  · intro hok hl ht h0 h1 T W rest
    have hmiss : sigMissingNames wrapSig pos.length names = [] := by
      rw [sigMissingNames_eq]
      match pos, hl, ht with
      | [], _, ht => simp at ht; simp [wrapSig, ht]
      | [_], _, _ => simp [wrapSig]
      | [_, _], _, _ => simp [wrapSig]
    have hm := (B.2.2 hok (by simp [wrapSig]; omega)).2 hmiss
    have hmf := ((bindArgs_proven fillSig pos.length names).2.2 hok (by simp [fillSig]; omega)).2 hmiss
    refine ⟨?_, ?_⟩
    · unfold wrapCall modCall
      rw [call_ok hm]
      rw [textArg_ok pos tkw h0, asInt_ok _ _ h1, kwWidth_eq, toKwargs_tw wrapSig rfl]
      rfl
    · unfold fillCall modCall
      rw [call_ok hmf]
      rw [textArg_ok pos tkw h0, asInt_ok _ _ h1, kwWidth_eq, toKwargs_tw fillSig rfl]
      rfl
  · intro text wpos hp
    subst hp
    refine ⟨?_, ?_⟩
    · exact wrapCall_twin wrapSig (.inl rfl) rfl rfl rfl wrapM text wpos kws tkw hw
    · exact wrapCall_twin fillSig (.inr rfl) rfl rfl rfl fillM text wpos kws tkw hw

/-! ### `dedent` -/

theorem lookup_mem {α : Type} : ∀ (kws : List (String × α)) (n : String) (a : α),
    kws.lookup n = some a → n ∈ kws.map (·.1)
  | [], _, _, h => by simp [List.lookup] at h
  | (m, b) :: r, n, a, h => by
    by_cases hm : n = m
    · subst hm; simp
    · have : (n == m) = false := by simp [hm]
      simp only [List.lookup, this] at h
      simp [lookup_mem r n a h]

/-- `dedent(*pos, **kws)`, `Lib/textwrap.py:416-444`, for every call: the binding of `dedent(text)`
first (a `text=` keyword that rebinds it is "got multiple values", any other keyword "unexpected
keyword argument", in call order; then more than one positional argument; then a missing `text`); only
then the body (`DedentExact`) on the bound argument. -/
def DedentCall : Prop :=
  ∀ (pos : List DArg) (kws : List (String × DArg)),
    let names := kws.map (·.1)
    (∀ pre n a post, kws = pre ++ (n, a) :: post → KwOkS dedentSig pos.length (pre.map (·.1)) →
      (n = "text" → (pos ≠ [] ∨ "text" ∈ pre.map (·.1)) →
        dedentCall pos kws = .error (.typeError "dedent() got multiple values for argument 'text'")) ∧
      (n ≠ "text" →
        dedentCall pos kws = .error (.typeError s!"~dedent() got an unexpected keyword argument '{n}'"))) ∧
    (KwOkS dedentSig pos.length names → 1 < pos.length →
      dedentCall pos kws = .error (.typeError s!"dedent() takes 1 positional argument but {pos.length} were given")) ∧
    (KwOkS dedentSig pos.length names → pos = [] → "text" ∉ names →
      dedentCall pos kws = .error (.typeError "dedent() missing 1 required positional argument: 'text'")) ∧
    (KwOkS dedentSig pos.length names → ∀ a, (pos = [a] ∨ (pos = [] ∧ kws.lookup "text" = some a)) →
      dedentCall pos kws = dedentM a)

theorem dedentCall_proven : DedentCall := by
  intro pos kws names
  have B := bindArgs_proven dedentSig pos.length names
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro pre n a post hk hok
    have hB := B.1 (pre.map (·.1)) n (post.map (·.1)) (names_split2 kws pre post n a hk) hok
    refine ⟨?_, ?_⟩
    · intro ht hin
      subst ht
      have := hB.1 (by simp [dedentSig]) (by
        rcases hin with h | h
        · left; cases pos with
          | nil => exact absurd rfl h
          | cons _ _ => simp [dedentSig]
        · right; exact h)
      unfold dedentCall; exact call_err this (by decide +kernel)
    · intro ht
      have := hB.2 (by simp [dedentSig, ht]) rfl
      unfold dedentCall; exact call_err this (by simp [dedentSig]; decide +kernel)
  · intro hok hlt
    unfold dedentCall
    exact call_err (B.2.1 hok (by simp [dedentSig]; omega))
      (by simp [sigTooMany, dedentSig, show pos.length ≠ 1 by omega]; decide +kernel)
  · intro hok hp ht
    subst hp
    have hmiss : sigMissingNames dedentSig ([] : List DArg).length names = ["text"] := by
      rw [sigMissingNames_eq]; simp [dedentSig, ht]
    have hm := (B.2.2 hok (by simp [dedentSig])).1 (by rw [hmiss]; simp)
    rw [hmiss] at hm
    unfold dedentCall
    exact call_err hm (by decide +kernel)
  · intro hok a ha
    have hmiss : sigMissingNames dedentSig pos.length names = [] := by
      rw [sigMissingNames_eq]
      rcases ha with rfl | ⟨rfl, hl⟩
      · simp [dedentSig]
      · have := lookup_mem kws "text" a hl
        simp [dedentSig]; exact this
    have hm := (B.2.2 hok (by rcases ha with rfl | ⟨rfl, _⟩ <;> simp [dedentSig])).2 hmiss
    unfold dedentCall
    rw [call_ok hm]
    rcases ha with rfl | ⟨rfl, hl⟩
    · rfl
    · show (match pick [] kws 0 "text" with | some t => dedentM t | none => .error unboundErr) = _
      simp [pick, hl]

/-! ### `indent` -/

/-- `indent(*pos, **kws)`, `Lib/textwrap.py:447-469`, for every call: the binding of
`indent(text, prefix, predicate=None)` first (a keyword that rebinds a parameter is "got multiple
values", one that names none "unexpected keyword argument", in call order; then more than three
positional arguments; then a missing `text` and/or `prefix`); only then the body (`IndentExact`), with
each parameter bound by position or by keyword (`pick`) and `predicate` `None` when not given. -/
def IndentCall : Prop :=
  ∀ (pos : List IArg) (kws : List (String × IArg)),
    let names := kws.map (·.1)
    (∀ pre n a post, kws = pre ++ (n, a) :: post → KwOkS indentSig pos.length (pre.map (·.1)) →
      (n ∈ ["text", "prefix", "predicate"] → (n ∈ ["text", "prefix", "predicate"].take pos.length ∨ n ∈ pre.map (·.1)) →
        indentCall pos kws = .error (.typeError s!"indent() got multiple values for argument '{n}'")) ∧
      (n ∉ ["text", "prefix", "predicate"] →
        indentCall pos kws = .error (.typeError s!"~indent() got an unexpected keyword argument '{n}'"))) ∧
    (KwOkS indentSig pos.length names → 3 < pos.length →
      indentCall pos kws =
        .error (.typeError s!"indent() takes from 2 to 3 positional arguments but {pos.length} were given")) ∧
    (KwOkS indentSig pos.length names → pos = [] → "text" ∉ names → "prefix" ∉ names →
      indentCall pos kws =
        .error (.typeError "indent() missing 2 required positional arguments: 'text' and 'prefix'")) ∧
    (KwOkS indentSig pos.length names → pos = [] → "text" ∉ names → "prefix" ∈ names →
      indentCall pos kws = .error (.typeError "indent() missing 1 required positional argument: 'text'")) ∧
    (KwOkS indentSig pos.length names → pos.length ≤ 1 → (pos ≠ [] ∨ "text" ∈ names) → "prefix" ∉ names →
      indentCall pos kws = .error (.typeError "indent() missing 1 required positional argument: 'prefix'")) ∧
    (KwOkS indentSig pos.length names → pos.length ≤ 3 → ∀ text pre pred,
      pick pos kws 0 "text" = some (.str text) → pick pos kws 1 "prefix" = some (.str pre) →
      (pick pos kws 2 "predicate" = some (.pred pred) ∨ (pick pos kws 2 "predicate" = none ∧ pred = none)) →
      indentCall pos kws = indentM text pre pred)

theorem pick_mem {α : Type} (pos : List α) (kws : List (String × α)) (i : Nat) (n : String) (a : α)
    (h : pick pos kws i n = some a) : i < pos.length ∨ n ∈ kws.map (·.1) := by
  unfold pick at h
  cases h0 : pos[i]? with
  | some b => left; exact (List.getElem?_eq_some_iff.mp h0).1
  | none => rw [h0] at h; right; exact lookup_mem kws n a h

theorem indentCall_proven : IndentCall := by
  intro pos kws names
  have B := bindArgs_proven indentSig pos.length names
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro pre n a post hk hok
    have hB := B.1 (pre.map (·.1)) n (post.map (·.1)) (names_split2 kws pre post n a hk) hok
    refine ⟨?_, ?_⟩
    · intro hp hin
      have := hB.1 hp hin
      unfold indentCall; exact call_err this (by simp [indentSig]; decide +kernel)
    · intro hp
      have := hB.2 hp rfl
      unfold indentCall; exact call_err this (by simp [indentSig]; decide +kernel)
  · intro hok hlt
    unfold indentCall
    exact call_err (B.2.1 hok (by simp [indentSig]; omega))
      (by simp [sigTooMany, indentSig, show pos.length ≠ 1 by omega]; decide +kernel)
  · intro hok hp ht hpr
    subst hp
    have hmiss : sigMissingNames indentSig ([] : List IArg).length names = ["text", "prefix"] := by
      rw [sigMissingNames_eq]; simp [indentSig, ht, hpr]
    have hm := (B.2.2 hok (by simp [indentSig])).1 (by rw [hmiss]; simp)
    rw [hmiss] at hm
    unfold indentCall
    exact call_err hm (by decide +kernel)
  · intro hok hp ht hpr
    subst hp
    have hmiss : sigMissingNames indentSig ([] : List IArg).length names = ["text"] := by
      rw [sigMissingNames_eq]; simp [indentSig, ht, hpr]
    have hm := (B.2.2 hok (by simp [indentSig])).1 (by rw [hmiss]; simp)
    rw [hmiss] at hm
    unfold indentCall
    exact call_err hm (by decide +kernel)
  · intro hok hl ht hpr
    have hmiss : sigMissingNames indentSig pos.length names = ["prefix"] := by
      rw [sigMissingNames_eq]
      match pos, hl, ht with
      | [], _, ht => simp at ht; simp [indentSig, ht, hpr]
      | [_], _, _ => simp [indentSig, hpr]
    have hm := (B.2.2 hok (by simp [indentSig]; omega)).1 (by rw [hmiss]; simp)
    rw [hmiss] at hm
    unfold indentCall
    exact call_err hm (by decide +kernel)
  · intro hok hl text pre pred h0 h1 h2
    have ht := pick_mem pos kws 0 "text" _ h0
    have hp := pick_mem pos kws 1 "prefix" _ h1
    have hmiss : sigMissingNames indentSig pos.length names = [] := by
      rw [sigMissingNames_eq]
      match pos, ht, hp with
      | [], ht, hp =>
        have a : "text" ∈ names := ht.resolve_left (by simp)
        have b : "prefix" ∈ names := hp.resolve_left (by simp)
        simp [indentSig]; exact ⟨a, b⟩
      | [_], _, hp =>
        have b : "prefix" ∈ names := hp.resolve_left (by simp)
        simp [indentSig]; exact b
      | _ :: _ :: _, _, _ => simp [indentSig]
    have hm := (B.2.2 hok (by simp [indentSig]; omega)).2 hmiss
    unfold indentCall
    rw [call_ok hm]
    rw [h0, h1]
    rcases h2 with h2 | ⟨h2, rfl⟩
    · rw [h2]; rfl
    · rw [h2]; rfl

/-! ### Binding orders that CPython 3.15.2 does not use

Each call was run on 3.15.2; the model gives CPython's error, and a binder with the order named would
give a different one, so each statement above rejects that order. -/

def errOf {α : Type} : Py α → PyExc
  | .error e => e
  | .ok _ => .modelFuel

/-- `int` given where `dedent` wants a `str`: its `split` raises `AttributeError`. -/
def intD : DArg := .other "int" (.named "AttributeError" "'int' object has no attribute 'split'")
  [.attributeError, .other "Exception", .other "BaseException", .other "object"]

/-- Body before binding (the `max_lines` collision first): `shorten('a b', 5, text='x', max_lines=2)`. -/
example : errOf (shortenCall [.str [97, 32, 98], .int 5] [.other "text", .maxLines (some 2)] [120]) =
    .typeError "shorten() got multiple values for argument 'text'" := by decide +kernel

/-- The count of positional arguments before the keyword loop: `dedent(' a', 1, text=1)` and
`wrap('a', 3, 4, text='x')`. -/
example : errOf (dedentCall [.str [32, 97], intD] [("text", intD)]) =
    .typeError "dedent() got multiple values for argument 'text'" := by decide +kernel
example : errOf (wrapCall [.str [97], .int 3, .int 4] [.other "text"] [120]) =
    .typeError "wrap() got multiple values for argument 'text'" := by decide +kernel

/-- Missing arguments before the keyword loop: `dedent(foo=1)`. -/
example : errOf (dedentCall [] [("foo", intD)]) = .typeError "~dedent() got an unexpected keyword argument 'foo'" := by
  decide +kernel

/-- All duplicates before any unknown keyword: `indent('a', '> ', bogus=1, prefix='x')`. -/
example : errOf (indentCall [.str [97], .str [62, 32]] [("bogus", .other), ("prefix", .str [120])]) =
    .typeError "~indent() got an unexpected keyword argument 'bogus'" := by decide +kernel

/-- Missing arguments before the count, or `**kwargs` keywords as missing: `shorten('a b', foo=1)` and
`shorten('a b', 5, 6, foo=1)`. -/
example : errOf (shortenCall [.str [97, 32, 98]] [.other "foo"] []) =
    .typeError "shorten() missing 1 required positional argument: 'width'" := by decide +kernel
example : errOf (shortenCall [.str [97, 32, 98], .int 5, .int 6] [.other "foo"] []) =
    .typeError "shorten() takes 2 positional arguments but 3 were given" := by decide +kernel

/-- Binding succeeds by keyword: `shorten(text='a b c', width=5)` is `'a b c'`, and
`shorten('a b', 5, self=1)` reaches `TextWrapper.__init__`'s binding. -/
example : shortenCall [] [.other "text", .width 5] [97, 32, 98, 32, 99] = .ok [97, 32, 98, 32, 99] := by
  decide +kernel
example : errOf (shortenCall [.str [97, 32, 98], .int 5] [.other "self"] []) =
    .typeError "TextWrapper.__init__() got multiple values for argument 'self'" := by decide +kernel

end PyLean.TextLibs.Textwrap
