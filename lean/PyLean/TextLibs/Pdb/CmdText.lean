import PyLean.TextLibs.Pdb.Cmd

/-! What the parsing of the arguments gives (Pdb/Cmd.lean), said without the way it is found; and the laws of the messages -/

namespace PyLean.TextLibs.Pdb

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T E err W BP Num num numE bnd dget dset ddel canonic getByNumber strip)

/-! ### Texts -/
theorem cutL_none {c : Nat} : ∀ {t : T}, cutL c t = none ↔ c ∉ t
  | [] => by simp [cutL]
  | x :: r => by
    unfold cutL
    by_cases h : x = c
    · simp [h]
    · simp [h, cutL_none, Ne.symm h]
theorem cutL_iff {c : Nat} : ∀ {t a b : T}, cutL c t = some (a, b) ↔ t = a ++ c :: b ∧ c ∉ a
  | [], a, b => by simp [cutL]
  | x :: r, a, b => by
    unfold cutL
    by_cases h : x = c
    · rw [if_pos h]
      constructor
      · intro e; cases e; exact ⟨by rw [h]; rfl, by simp⟩
      · rintro ⟨e, n⟩
        cases a with
        | nil => cases e; rfl
        | cons y a => cases e; exact absurd (List.mem_cons_self ..) (h ▸ n)
    · rw [if_neg h]
      constructor
      · intro e
        obtain ⟨⟨a', b'⟩, h1, h2⟩ := Option.map_eq_some_iff.1 e
        cases h2
        obtain ⟨h3, h4⟩ := cutL_iff.1 h1
        exact ⟨by rw [h3]; rfl, by simp [h4, Ne.symm h]⟩
      · rintro ⟨e, n⟩
        cases a with
        | nil => cases e; exact absurd rfl h
        | cons y a =>
          cases e
          show Option.map _ (cutL c (a ++ c :: b)) = _; rw [cutL_iff.2 ⟨rfl, fun m => n (List.mem_cons_of_mem _ m)⟩]; rfl
theorem cutR_none {c : Nat} {t : T} : cutR c t = none ↔ c ∉ t := by simp [cutR, cutL_none]
theorem cutR_iff {c : Nat} {t a b : T} : cutR c t = some (a, b) ↔ t = a ++ c :: b ∧ c ∉ b := by
  unfold cutR
  constructor
  · intro e
    obtain ⟨⟨a', b'⟩, h1, h2⟩ := Option.map_eq_some_iff.1 e
    cases h2
    obtain ⟨h3, h4⟩ := cutL_iff.1 h1
    have := congrArg List.reverse h3
    exact ⟨by simpa using this, by simpa using h4⟩
  · rintro ⟨e, n⟩
    rw [(cutL_iff (t := t.reverse) (a := b.reverse) (b := a.reverse)).2 ⟨by simp [e], by simpa using n⟩]; simp

/-- `t.split(c)`: the parts put together with c between them are t, and c is in none of them. -/
theorem splitC_ne (c : Nat) : ∀ t, splitC c t ≠ []
  | [] => by simp [splitC]
  | x :: r => by
    unfold splitC; split
    · simp
    · split <;> simp
def glueC (c : Nat) : List T → T | [] => [] | [a] => a | a :: r => a ++ c :: glueC c r
theorem splitC_glue (c : Nat) : ∀ t, glueC c (splitC c t) = t ∧ ∀ p ∈ splitC c t, c ∉ p
  | [] => by simp [splitC, glueC]
  | x :: r => by
    have ih := splitC_glue c r
    have hn := splitC_ne c r
    unfold splitC
    by_cases h : x = c
    · rw [if_pos h]
      cases hs : splitC c r with
      | nil => exact absurd hs hn
      | cons p l => rw [hs] at ih; exact ⟨by simp only [glueC, ih.1, h]; rfl, fun q hq => by rcases List.mem_cons.1 hq with e | hq; rw [e]; simp; exact ih.2 q hq⟩
    · rw [if_neg h]
      cases hs : splitC c r with
      | nil => exact absurd hs hn
      | cons p l =>
        rw [hs] at ih
        refine ⟨?_, fun q hq => ?_⟩
        · cases l with
          | nil => simp only [glueC] at ih ⊢; rw [ih.1]
          | cons a l => simp only [glueC, List.cons_append] at ih ⊢; rw [ih.1]
        · rcases List.mem_cons.1 hq with e | hq
          · rw [e]; intro m; rcases List.mem_cons.1 m with e | m; exact h e.symm; exact ih.2 p (List.mem_cons_self ..) m
          · exact ih.2 q (List.mem_cons_of_mem _ hq)
theorem splitC_of {c : Nat} : ∀ {l : List T}, l ≠ [] → (∀ p ∈ l, c ∉ p) → splitC c (glueC c l) = l
  | [], h, _ => absurd rfl h
  | [a], h1, h2 => by
    have h := h2 a (List.mem_cons_self ..)
    clear h1 h2
    induction a with
    | nil => rfl
    | cons x a ih => have := ih (fun m => h (List.mem_cons_of_mem _ m)); simp only [glueC] at this ⊢; unfold splitC; rw [if_neg fun e : x = c => h (by rw [e]; exact List.mem_cons_self ..), this]
  | a :: b :: r, h1, h2 => by
    have ih := splitC_of (l := b :: r) (by simp) fun p hp => h2 p (List.mem_cons_of_mem _ hp)
    have h := h2 a (List.mem_cons_self ..)
    clear h1 h2
    induction a with
    | nil => simp only [glueC, List.nil_append]; unfold splitC; rw [if_pos rfl, ih]
    | cons x a iha => have := iha (fun m => h (List.mem_cons_of_mem _ m)); simp only [glueC, List.cons_append] at this ⊢; unfold splitC; rw [if_neg fun e : x = c => h (by rw [e]; exact List.mem_cons_self ..), this]
theorem splitC_iff {c : Nat} {t : T} {l : List T} : splitC c t = l ↔ l ≠ [] ∧ glueC c l = t ∧ ∀ p ∈ l, c ∉ p :=
  ⟨fun h => h ▸ ⟨splitC_ne c t, splitC_glue c t⟩, fun ⟨h1, h2, h3⟩ => h2 ▸ splitC_of h1 h3⟩

/-- `t.split()`: the words are the longest pieces without white space. -/
inductive Words : T → List T → Prop
  | nil {t : T} : (∀ c ∈ t, UnicodeObj.isSpace c = true) → Words t []
  | cons {s w r : T} {ws : List T} : (∀ c ∈ s, UnicodeObj.isSpace c = true) → w ≠ [] → (∀ c ∈ w, UnicodeObj.isSpace c = false) →
      (∀ c, r.head? = some c → UnicodeObj.isSpace c = true) → Words r ws → Words (s ++ w ++ r) (w :: ws)
theorem dropWhile_all {p : Nat → Bool} : ∀ {s r : T}, (∀ c ∈ s, p c = true) → (s ++ r).dropWhile p = r.dropWhile p
  | [], _, _ => rfl
  | c :: s, r, h => by rw [List.cons_append, List.dropWhile_cons_of_pos (h c (List.mem_cons_self ..))]; exact dropWhile_all fun x hx => h x (List.mem_cons_of_mem _ hx)
theorem takeWhile_stop {p : Nat → Bool} : ∀ {w r : T}, (∀ c ∈ w, p c = true) → (∀ c, r.head? = some c → p c = false) → (w ++ r).takeWhile p = w ∧ (w ++ r).dropWhile p = r
  | [], [], _, _ => ⟨rfl, rfl⟩
  | [], c :: r, _, h => by simp [h c rfl]
  | c :: w, r, h, h' => by
    have := takeWhile_stop (fun x hx => h x (List.mem_cons_of_mem _ hx)) h'
    have hc := h c (List.mem_cons_self ..)
    simp [hc, this]
theorem wordsN_of {t : T} {ws : List T} (h : Words t ws) : ∀ n, t.length ≤ n → wordsN n t = ws := by
  induction h with
  | @nil t h =>
    intro n _
    cases n with
    | zero => rfl
    | succ n => unfold wordsN; rw [← List.append_nil t, dropWhile_all h]; rfl
  | @cons s w r ws h1 h2 h3 h4 h5 ih =>
    intro n hn
    cases w with
    | nil => exact absurd rfl h2
    | cons c w =>
      cases n with
      | zero => simp at hn
      | succ n =>
        unfold wordsN
        have e : ((s ++ (c :: w) ++ r).dropWhile UnicodeObj.isSpace) = c :: (w ++ r) := by
          rw [List.append_assoc, dropWhile_all h1, List.cons_append, List.dropWhile_cons_of_neg (by simp [h3 c (List.mem_cons_self ..)])]
        have k := takeWhile_stop (p := fun c => !UnicodeObj.isSpace c) (w := c :: w) (r := r) (fun x hx => by simp [h3 x hx]) (fun x hx => by simp [h4 x hx])
        rw [e]; simp only [List.cons_append] at k; simp only [k.1, k.2]
        rw [ih n (by simp at hn; omega)]
theorem mem_takeWhile {p : Nat → Bool} : ∀ {t : T} {c}, c ∈ t.takeWhile p → p c = true
  | x :: t, c, h => by
    by_cases hx : p x = true
    · rw [List.takeWhile_cons_of_pos hx] at h
      rcases List.mem_cons.1 h with e | h
      · rw [e]; exact hx
      · exact mem_takeWhile h
    · rw [List.takeWhile_cons_of_neg hx] at h; cases h
theorem head_dropWhile {p : Nat → Bool} : ∀ {t : T} {c}, (t.dropWhile p).head? = some c → p c = false
  | x :: t, c, h => by
    by_cases hx : p x = true
    · rw [List.dropWhile_cons_of_pos hx] at h; exact head_dropWhile h
    · rw [List.dropWhile_cons_of_neg hx] at h; cases h; simpa using hx
theorem words_words (t : T) : Words t (words t) := by
  suffices ∀ n (t : T), t.length ≤ n → Words t (wordsN n t) from this _ t (Nat.le_refl _)
  intro n
  induction n with
  | zero => intro t h; cases t with | nil => exact .nil (by simp) | cons => simp at h
  | succ n ih =>
    intro t h
    have hs : t.takeWhile UnicodeObj.isSpace ++ t.dropWhile UnicodeObj.isSpace = t := List.takeWhile_append_dropWhile
    unfold wordsN
    cases hd : t.dropWhile UnicodeObj.isSpace with
    | nil => rw [hd, List.append_nil] at hs; exact .nil fun c hc => mem_takeWhile (hs ▸ hc)
    | cons c r =>
      have hc : UnicodeObj.isSpace c = false := head_dropWhile (t := t) (by rw [hd]; rfl)
      rw [hd] at hs
      have hw : (c :: r).takeWhile (fun c => !UnicodeObj.isSpace c) ++ (c :: r).dropWhile (fun c => !UnicodeObj.isSpace c) = c :: r := List.takeWhile_append_dropWhile
      have key := Words.cons (s := t.takeWhile UnicodeObj.isSpace) (w := (c :: r).takeWhile fun c => !UnicodeObj.isSpace c) (r := (c :: r).dropWhile fun c => !UnicodeObj.isSpace c)
        (fun x hx => mem_takeWhile hx) (by simp [hc]) (fun x hx => by simpa using mem_takeWhile hx) (fun x hx => by simpa using head_dropWhile hx)
        (ih _ (by
          have h1 := congrArg List.length hs
          have h2 : ((c :: r).dropWhile fun c => !UnicodeObj.isSpace c).length ≤ r.length := by
            rw [List.dropWhile_cons_of_pos (by simp [hc])]; exact (List.dropWhile_sublist _).length_le
          simp at h1; omega))
      rw [List.append_assoc, hw, hs] at key; exact key
theorem words_iff {t : T} {ws : List T} : Words t ws ↔ words t = ws := ⟨fun h => wordsN_of h _ (Nat.le_refl _), fun h => h ▸ words_words t⟩

/-! ### Messages -/
abbrev Res := Except E Unit × P
/-- The state with one more line written -/
def say (m : T) (s : P) : P := { s with out := s.out ++ m ++ [10] }
/-- A line that begins with three stars -/
def complain (m : T) (s : P) : P := say (cs "*** " ++ m) s
/-- A line is written, when its text can be made. -/
def Says (m : Except E T) (s : P) : Res := match m with | .ok t => (.ok (), say t s) | .error e => (.error e, s)
/-- The lines in order, up to the first whose text cannot be made -/
def saysAll : List (Except E T) → P → Res
  | [], s => (.ok (), s)
  | .ok t :: r, s => saysAll r (say t s)
  | .error e :: _, s => (.error e, s)
theorem bind_eq {α β : Type} (m : C α) (k : α → C β) (s : P) : (m >>= k) s = match m s with | (.ok a, p) => k a p | (.error e, p) => (.error e, p) := rfl
theorem pure_eq {α : Type} (a : α) (s : P) : (pure a : C α) s = (.ok a, s) := rfl
theorem message_eq (m : T) (s : P) : message m [10] s = (.ok (), say m s) := rfl
theorem error_eq (m : T) (s : P) : error m s = (.ok (), complain m s) := by
  show (Except.ok (), { s with out := s.out ++ cs "***" ++ cs " " ++ m ++ [10] }) = (Except.ok (), { s with out := s.out ++ (cs "*** " ++ m) ++ [10] })
  have : cs "*** " = cs "***" ++ cs " " := by decide +kernel
  rw [this]; simp only [List.append_assoc]
theorem get_eq (s : P) : get s = (.ok s, s) := rfl
theorem modify_eq (f : P → P) (s : P) : modify f s = (.ok (), f s) := rfl
theorem raise_eq {α : Type} (e : E) (s : P) : (raise e : C α) s = (.error e, s) := rfl
theorem lift_ok {α : Type} (a : α) (s : P) : lift (.ok a) s = (.ok a, s) := rfl
theorem lift_err {α : Type} (e : E) (s : P) : (lift (.error e) : C α) s = (.error e, s) := rfl
theorem says_eq (x : Except E T) (f : T → T) (s : P) : (do message (f (← lift x)) : C Unit) s = Says (x.map f) s := by cases x <;> rfl

/-- `message`, with `end` left out or given, and `error`: what is written; nothing else changes. -/
def MessageLaw (p : T → Option T → C Unit) : Prop := ∀ m s, p m none s = (.ok (), { s with out := s.out ++ m ++ [10] }) ∧ ∀ e, p m (some e) s = (.ok (), { s with out := s.out ++ m ++ e })
def messageO (m : T) (e : Option T) : C Unit := match e with | none => message m | some e => message m e
theorem message_proven : MessageLaw messageO := fun _ _ => ⟨rfl, fun _ => rfl⟩
theorem message_only {p : T → Option T → C Unit} (L : MessageLaw p) : p = messageO := by
  funext m e s; cases e with | none => exact (L m s).1 | some e => exact (L m s).2 e
def ErrorLaw (p : T → C Unit) : Prop := ∀ m s, p m s = (.ok (), { s with out := s.out ++ cs "*** " ++ m ++ cs "\n" })
theorem error_proven : ErrorLaw error := fun m s => by rw [error_eq]; simp only [complain, say, List.append_assoc]; rfl
theorem error_only {p : T → C Unit} (L : ErrorLaw p) : p = error := by funext m s; rw [L, error_proven]

/-- `_format_exc`: the last of the lines, without the white space at its ends. There is always a line. -/
def FormatLaw (p : List T → T) : Prop := ∀ i l, p (i ++ [l]) = strip l
theorem format_proven : FormatLaw formatExc := fun i l => by simp [formatExc]
/-- `_compile_error_message`: an _rstr for an Exception, and the str '' when nothing is raised -/
def CompileLaw (p : Env → T → C Str) : Prop := ∀ env x s,
  (env.compile x (cs "<stdin>") (cs "eval") = none → p env x s = (.ok (.str []), s)) ∧
  ∀ r, env.compile x (cs "<stdin>") (cs "eval") = some r → (r.exc = true → p env x s = (.ok (.rstr (formatExc r.lines)), s)) ∧ (r.exc = false → p env x s = (.error r.e, s))
theorem compile_proven : CompileLaw compileO := fun env x s =>
  ⟨fun h => by simp only [compileO, h]; rfl, fun r h => ⟨fun h' => by simp only [compileO, h, h']; rfl, fun h' => by simp only [compileO, h, h']; rfl⟩⟩
theorem compile_only {p : Env → T → C Str} (L : CompileLaw p) : p = compileO := by
  funext env x s
  cases h : env.compile x (cs "<stdin>") (cs "eval") with
  | none => rw [(L env x s).1 h, (compile_proven env x s).1 h]
  | some r => cases h' : r.exc with
    | true => rw [((L env x s).2 r h).1 h', ((compile_proven env x s).2 r h).1 h']
    | false => rw [((L env x s).2 r h).2 h', ((compile_proven env x s).2 r h).2 h']

/-- The text that do_break, do_condition and do_display write with `%r`, and that they ask for being empty, is that of the answer, without quotes. -/
def CompileUsed (p : Env → T → C Str) : Prop := ∀ env x s, compileMsg env x s = match p env x s with
  | (.ok m, s) => (.ok (if m.text = [] then [] else m.repr), s)
  | (.error e, s) => (.error e, s)
theorem compile_used : CompileUsed compileO := fun env x s => by
  cases h : env.compile x (cs "<stdin>") (cs "eval") with
  | none => simp only [compileMsg, compileE, compileO, h]; rfl
  | some r => cases h' : r.exc with
    | false => simp only [compileMsg, compileE, compileO, h, h']; rfl
    | true =>
      simp only [compileMsg, compileE, compileO, h, h']
      show (Except.ok (formatExc r.lines), s) = (Except.ok (if formatExc r.lines = [] then [] else formatExc r.lines), s)
      split
      · rename_i h2; rw [h2]
      · rfl

/-- `_help_message_from_doc`. The lines are those of the text without the white space behind it, each stripped. The usage is the first line and those up to the first empty one; without an empty one, or when the first is empty, the first line alone. -/
def docLines (doc : T) : List T := (Tb.lines (rstrip doc)).map strip
def HelpLaw (p : T → Option Bool → P → T) : Prop := ∀ doc o s,
  let pad := List.replicate s.prompt.length 32
  let tail (r : List T) := if o = some true then [] else r.map (pad ++ ·)
  (docLines doc = [] → p doc o s = cs "No help message found.") ∧
  (∀ f u r, docLines doc = f :: u ++ [] :: r → f ≠ [] → [] ∉ u → p doc o s = Tb.join ((pad ++ cs "Usage: " ++ f) :: u.map (pad ++ cs "       " ++ ·) ++ tail ([] :: r))) ∧
  (∀ f r, docLines doc = f :: r → f = [] ∨ [] ∉ r → p doc o s = Tb.join ((pad ++ cs "Usage: " ++ f) :: tail r))
def helpO (doc : T) (o : Option Bool) (s : P) : T := match o with | none => helpDoc doc false s | some b => helpDoc doc b s
theorem helpLines_rest (pad : T) (b : Bool) (k : Nat) : ∀ (r : List T) i, i ≠ 0 → k ≤ i → helpLines pad b k i r = if b = true then [] else r.map (pad ++ ·)
  | [], i, _, _ => by simp [helpLines]
  | l :: r, i, h, h' => by
    unfold helpLines; rw [if_neg h, if_neg (by omega), helpLines_rest pad b k r (i + 1) (by omega) (by omega)]
    cases b <;> simp
theorem helpLines_usage (pad : T) (b : Bool) (r : List T) : ∀ (u : List T) i, i ≠ 0 → helpLines pad b (i + u.length) i (u ++ r) = u.map (pad ++ cs "       " ++ ·) ++ if b = true then [] else r.map (pad ++ ·)
  | [], i, h => by rw [List.nil_append, helpLines_rest _ _ _ _ _ h (by simp)]; rfl
  | l :: u, i, h => by
    have := helpLines_usage pad b r u (i + 1) (by omega)
    rw [List.cons_append]; unfold helpLines
    rw [if_neg h, if_pos (by simp), show i + (l :: u).length = i + 1 + u.length by simp; omega, this]; simp
theorem helpO_eq (doc : T) (o : Option Bool) (s : P) : helpO doc o s = helpDoc doc (o == some true) s := by cases o with | none => rfl | some b => cases b <;> rfl
theorem idxOf_at : ∀ {u r : List T}, [] ∉ u → (u ++ [] :: r).idxOf [] = u.length
  | [], _, _ => by simp
  | x :: u, r, h => by
    have h1 : x ≠ [] := fun e => h (e ▸ List.mem_cons_self ..)
    rw [List.cons_append, List.idxOf_cons, idxOf_at fun m => h (List.mem_cons_of_mem _ m)]
    simp [h1]
theorem help_proven : HelpLaw helpO := fun doc o s => by
  have ho : (o = some true) = ((o == some true) = true) := by simp
  simp only [helpO_eq, ho]
  generalize (o == some true) = b
  have e : helpDoc doc b s = (if docLines doc = [] then cs "No help message found." else
    Tb.join (helpLines (List.replicate s.prompt.length 32) b (if [] ∈ docLines doc then (docLines doc).idxOf [] else 1) 0 (docLines doc))) := rfl
  rw [e]
  refine ⟨fun h => by rw [if_pos h], fun f u r h hf hu => ?_, fun f r h hf => ?_⟩
  · rw [h, if_neg (by simp), if_pos (by simp)]
    have : (f :: u ++ [] :: r).idxOf [] = 1 + u.length := by
      rw [idxOf_at (by simp [hu, Ne.symm hf])]; simp; omega
    rw [this, List.cons_append]; unfold helpLines
    rw [if_pos rfl, helpLines_usage _ _ _ _ _ (by omega)]; simp
  · rw [h, if_neg (by simp)]
    unfold helpLines
    rw [if_pos rfl, helpLines_rest _ _ _ _ _ (by omega)]
    rcases hf with hf | hf
    · rw [hf]; simp
    · by_cases hf' : f = []
      · rw [hf']; simp
      · rw [if_neg (by simp [hf, Ne.symm hf'])]; exact Nat.le_refl _
theorem help_only {p : T → Option Bool → P → T} (L : HelpLaw p) : p = helpO := by
  funext doc o s
  have l := L doc o s; have m := help_proven doc o s
  cases h : docLines doc with
  | nil => rw [l.1 h, m.1 h]
  | cons f r =>
    by_cases hf : f = [] ∨ [] ∉ r
    · rw [l.2.2 f r h hf, m.2.2 f r h hf]
    · have h1 : f ≠ [] := fun e => hf (.inl e)
      have h2 : [] ∈ r := Classical.byContradiction fun n => hf (.inr n)
      obtain ⟨u, r', e, hu⟩ := List.append_of_mem h2 |> fun ⟨a, b, e⟩ => (List.eq_append_cons_of_mem h2)
      rw [e] at h
      rw [l.2.1 f u r' h h1 hu, m.2.1 f u r' h h1 hu]

/-- `_print_invalid_arg`, called by the method `caller` -/
def InvalidLaw (p : Env → T → T → C Unit) : Prop := ∀ env caller arg s,
  let first := complain (if arg = [] then cs "Argument is required for this command" else cs "Invalid argument: " ++ arg) s
  (env.doc caller = none → p env caller arg s = (.ok (), first)) ∧
  ∀ d, env.doc caller = some d → p env caller arg s = (.ok (), say (helpDoc d true s) first)
theorem invalid_proven : InvalidLaw invalidArg := fun env caller arg s => by
  by_cases h : arg = []
  · refine ⟨fun h' => ?_, fun d h' => ?_⟩ <;> simp only [invalidArg, if_pos h, bind_eq, error_eq, h', get_eq, pure_eq, message_eq] <;> rfl
  · refine ⟨fun h' => ?_, fun d h' => ?_⟩ <;> simp only [invalidArg, if_neg h, bind_eq, error_eq, h', get_eq, pure_eq, message_eq] <;> rfl
theorem invalid_only {p : Env → T → T → C Unit} (L : InvalidLaw p) : p = invalidArg := by
  funext env caller arg s
  cases h : env.doc caller with
  | none => rw [(L env caller arg s).1 h, (invalid_proven env caller arg s).1 h]
  | some d => rw [(L env caller arg s).2 d h, (invalid_proven env caller arg s).2 d h]

/-- `_pdbcmd_silence_frame_status`: the last of the queue goes when it is the print of the frame; `_pdbcmd_restore_lastcmd` -/
def SilenceLaw (p : T → C Unit) : Prop := ∀ a s, (∀ q, s.queue = q ++ [cs "_pdbcmd_print_frame_status"] → p a s = (.ok (), { s with queue := q })) ∧
  (s.queue.getLast? ≠ some (cs "_pdbcmd_print_frame_status") → p a s = (.ok (), s))
theorem silence_proven : SilenceLaw silence := fun a s => ⟨fun q h => by simp [silence, modify, h], fun h => by simp only [silence, modify, if_neg h]⟩
theorem silence_only {p : T → C Unit} (L : SilenceLaw p) : p = silence := by
  funext a s
  by_cases h : s.queue.getLast? = some (cs "_pdbcmd_print_frame_status")
  · obtain ⟨q, h⟩ := List.getLast?_eq_some_iff.1 h; rw [(L a s).1 q h, (silence_proven a s).1 q h]
  · rw [(L a s).2 h, (silence_proven a s).2 h]
def RestoreLaw (p : T → C Unit) : Prop := ∀ a s, p a s = (.ok (), { s with lastcmd := a })
theorem restore_proven : RestoreLaw restoreLast := fun _ _ => rfl
end PyLean.TextLibs.Pdb
