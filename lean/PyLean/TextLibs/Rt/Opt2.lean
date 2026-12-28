import PyLean.TextLibs.Rt.Loop

/-! `HelpFormatter.format_option_strings` and `store_option_strings` of Lib/optparse.py on actual values, for every option of a parser, `-h` among them -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxRecDepth 100000
namespace PyLean.TextLibs.Rt

open PyLean PyLean.TextLibs.Sh PyLean.TextLibs.Op
open PyLean.CoreLibs.Cli (raise tryX cs bind_run pure_run raise_run)

/-- The formatter `k` and the option `o` have attributes for which the text of the option strings is `t`: the short and the long ones, the short ones first if `short_first` is true, with `, ` between two. If the option has a type, each has behind it the text between the two places of its format (`d1`, `d2`) and the metavar, or without one the dest in upper case. `n` is more than the number of either. -/
def Shows (n : Nat) (h : Heap) (k o : Nat) (t : T) : Prop := ∃ (short long : List T) (type meta_ : Option T) (d1 d2 m : T) (first : V), short.length < n ∧ long.length < n ∧ 37 ∉ d1 ∧ 37 ∉ d2 ∧ (∀ j, first ≠ .obj j) ∧
  h o "_short_opts" = some (.lst (short.map .str)) ∧ h o "_long_opts" = some (.lst (long.map .str)) ∧ h o "type" = some ((type.map V.str).getD .none) ∧ h o "metavar" = some ((meta_.map V.str).getD .none) ∧
  h k "_short_opt_fmt" = some (.str (cs "%s" ++ d1 ++ cs "%s")) ∧ h k "_long_opt_fmt" = some (.str (cs "%s" ++ d2 ++ cs "%s")) ∧ h k "short_first" = some first ∧
  (type ≠ none → (meta_.getD [] ≠ [] ∧ m = meta_.getD []) ∨ (meta_.getD [] = [] ∧ ∃ dest, Ascii dest ∧ h o "dest" = some (.str dest) ∧ m = dest.map upc)) ∧
  let sh := if type = none then short else short.map (· ++ d1 ++ m)
  let lo := if type = none then long else long.map (· ++ d2 ++ m)
  t = commaed (if truthV first = true then sh ++ lo else lo ++ sh)
/-- `format_option_strings(option)` is this text, and nothing changes. `short_first` is any None, bool, int or text, and counts by its truth; an option without a type needs no dest. -/
def TitlesLaw (f : Nat → G2) : Prop := ∀ (s : St) (k o n : Nat) (t : T), Shows n s.heap k o t → see (f n (.obj k, .obj o) s) = (.ok (.str t), s.heap)
def TitlesReal : Prop := TitlesLaw (optionStrings Ws)
theorem truthM_plain {v : V} (h : ∀ j, v ≠ .obj j) (s : St) : truthM v s = (.ok (truthV v), s) := by cases v <;> first | rfl | exact absurd rfl (h _)
theorem meta_keeps (s : St) (k o n : Nat) (l : List T) (m d : T) (f a : String) (hn : l.length < n) (h1 : s.heap o a = some (.lst (l.map .str))) (h2 : s.heap k f = some (.str (cs "%s" ++ d ++ cs "%s"))) (hd : 37 ∉ d) :
    ∃ s', withMeta Ws n (.obj k) (.obj o) (.str m) f a s = (.ok (.lst ((l.map (· ++ d ++ m)).map .str)), s') ∧ s'.heap = s.heap ∧ Keeps s s' := by
  have ha : Ws.attr a (.obj o) s = (.ok (.lst (l.map .str)), s) := by run [h1]
  obtain ⟨s', e, e2, e3⟩ := over_map (W := Ws) rfl (body := fun r x => do return r ++ [← Ws.call "_ % _" [← Ws.attr f (.obj k), Ws.tup [x, .str m]]]) (G := fun x => V.str (x ++ d ++ m)) (v := .lst (l.map .str)) l rfl n s hn
    (fun b t s1 _ hs => by run [hs, h2, pctM, fmt_two d t m hd])
  refine ⟨s', ?_, e2, e3⟩
  unfold withMeta; rw [bind_run, ha]; dsimp only; rw [bind_run, e, List.map_map]; rfl
theorem titles_run {s : St} {k o n : Nat} {t : T} (h : Shows n s.heap k o t) : ∃ s', optionStrings Ws n (.obj k, .obj o) s = (.ok (.str t), s') ∧ s'.heap = s.heap ∧ Keeps s s' := by
  obtain ⟨short, long, type, meta_, d1, d2, m, first, hn1, hn2, h1, h2, hf, a1, a2, a3, a4, b1, b2, b3, hm, rfl⟩ := h
  have tv : asks Ws "_.takes_value()" [.obj o] s = (.ok type.isSome, s) := by
    run []; unfold takesValue lacks; run [a3]; cases type <;> rfl
  have jo : ∀ (l : List T) (s : St), (joinM (cs ", ") (l.map .str) s) = (.ok (.str (commaed l)), s) := by
    intro l s; unfold joinM; rw [strs_map]; exact congrArg (fun t => ((.ok (.str t), s) : Rv V)) (commaed_eq l)
  have tf := truthM_plain hf
  unfold optionStrings; simp only [bind_run, ite_run, tv]
  cases type with
  | none =>
    refine ⟨s, ?_, rfl, .rfl⟩
    run [Option.isSome_none, a1, a2, b3, join, tf]
    cases truthV first
    · simp only [Bool.false_eq_true, ite_false, ite_true]; run [← List.map_append, jo]
    · simp only [ite_true]; run [← List.map_append, jo]
  | some ty =>
    obtain ⟨s1, e1, h1', q1⟩ := meta_keeps s k o n short m d1 "_short_opt_fmt" "_short_opts" hn1 a1 b1 h1
    obtain ⟨s2, e2, h2', q2⟩ := meta_keeps s1 k o n long m d2 "_long_opt_fmt" "_long_opts" hn2 (by rw [h1']; exact a2) (by rw [h1']; exact b2) h2
    have hs : s2.heap = s.heap := by rw [h2', h1']
    refine ⟨s2, ?_, hs, q1.trans q2⟩
    have fin : ∀ mv, s.heap o "metavar" = some mv → (∀ r : Mv (V × V), True) → True := fun _ _ _ => trivial
    rcases hm (by simp) with ⟨hm1, rfl⟩ | ⟨hm1, dest, hd, a5, rfl⟩
    · rcases meta_ with _ | _ | ⟨c, m⟩
      · exact absurd rfl hm1
      · exact absurd rfl hm1
      · simp only [Option.getD_some] at e1 e2
        run [Option.isSome_some, a4, Option.map_some, List.isEmpty_cons, e1, e2, hs, b3, join, tf]
        cases truthV first
        · simp only [Bool.false_eq_true, ite_false]; run [← List.map_append, jo]
        · simp only [ite_true]; run [← List.map_append, jo]
    · have hv : truthM ((meta_.map V.str).getD .none) s = (.ok false, s) := by rcases meta_ with _ | _ | ⟨c, m⟩ <;> first | rfl | simp at hm1
      run [Option.isSome_some, a4, hv, a5, upper_ascii hd, e1, e2, hs, b3, join, tf]
      cases truthV first
      · simp only [Bool.false_eq_true, ite_false]; run [← List.map_append, jo]
      · simp only [ite_true]; run [← List.map_append, jo]
theorem titlesReal_proven : TitlesReal := by
  intro s k o n t h; obtain ⟨s', e, h, _⟩ := titles_run h; rw [e]; simp only [see, h]

/-! ### `store_option_strings` -/

/-- A step that gives None -/
def quiet (m : Mv Unit) : Mv V := do m; return .none
def putObj (o : Nat) (v : V) : List (V × V) → List (V × V)
  | [] => [(.obj o, v)]
  | (.obj j, w) :: l => if j = o then (.obj j, v) :: l else (.obj j, w) :: putObj o v l
  | p :: l => p :: putObj o v l
/-- `d[o] = v` for an option `o` -/
def setObj (d o : Nat) (v : V) : Mv V := fun s => match s.heap d "[]" with | some (.dct l) => (.ok .none, { s with heap := s.heap.set d "[]" (.dct (putObj o v l)) }) | _ => (.error (.exc "unmodelled" []), s)
/-- `format_option_strings`, `indent` and `dedent` of the formatter are their mirrored bodies. -/
def storeT (n : Nat) (m : String) (a : List V) : Option (Mv V) := match m, a with
  | "_.format_option_strings(_)", [f, o] => some (optionStrings Ws n (f, o))
  | "_.indent()", [f] => some (quiet (indent W0 f))
  | "_.dedent()", [f] => some (quiet (dedent W0 f))
  | "_[_] = _", [.obj d, .obj o, v] => some (setObj d o v)
  | _, _ => none
rtable storeT
abbrev Wg (n : Nat) : World St V := vW (also (storeT n) base) cmps
/-- `m` is the greatest of the numbers `E`, or 0 if none is above it. -/
def Greatest (E : List Int) (m : Int) : Prop := 0 ≤ m ∧ (∀ e ∈ E, e ≤ m) ∧ (m = 0 ∨ m ∈ E)
/-- `store_option_strings(parser)` for a formatter `k` whose dict of the option strings is `d`, and a parser `p` with these options and groups of options. `F o` is the text that `format_option_strings` gives for the option `o` (Shows). An option of the parser is written one indent further in than now, one of a group two; `e` is where the longest text ends. Afterwards the dict has for each of the options its text, and for every other option what it had; the help begins two columns behind `e`, but not behind `max_help_position`, and is as wide as the rest of the line, but at least 11. No other attribute of an object has changed, the indent and the level among them. -/
def StoreLaw (f : Nat → V × V → Mv Unit) : Prop := ∀ (s : St) (k p d n c i : Nat) (l w top : Int) (D : List (V × V)) (own : List Nat) (groups : List (Nat × List Nat)) (F : Nat → T),
  let all := own ++ groups.flatMap (·.2)
  s.heap p "option_list" = some (.lst (own.map .obj)) → s.heap p "option_groups" = some (.lst (groups.map fun g => .obj g.1)) → (∀ g ∈ groups, s.heap g.1 "option_list" = some (.lst (g.2.map .obj)) ∧ g.2.length < n) → own.length < n → groups.length < n →
  (∀ o ∈ all, Shows n s.heap k o (F o)) → s.heap k "option_strings" = some (.obj d) → s.heap d "[]" = some (.dct D) → s.heap k "current_indent" = some (.int c) → s.heap k "indent_increment" = some (.int i) → s.heap k "level" = some (.int l) →
  s.heap k "width" = some (.int w) → s.heap k "max_help_position" = some (.int top) →
  ∃ H D' e q, see (f n (.obj k, .obj p) s) = (.ok (), H) ∧ H d "[]" = some (.dct D') ∧ (∀ o ∈ all, dictGet o D' = some (.str (F o))) ∧ (∀ o, o ∉ all → dictGet o D' = dictGet o D) ∧
    Greatest (own.map (fun o => (c + i + (F o).length : Int)) ++ groups.flatMap fun g => g.2.map fun o => (c + i + i + (F o).length : Int)) e ∧
    H k "help_position" = some (.int q) ∧ (q = e + 2 ∧ q ≤ top ∨ q = top ∧ top ≤ e + 2) ∧ H k "help_width" = some (.int (if 11 ≤ w - q then w - q else 11)) ∧
    ∀ j a, ¬(j = d ∧ a = "[]") → ¬(j = k ∧ (a = "help_position" ∨ a = "help_width")) → H j a = s.heap j a
def StoreReal : Prop := StoreLaw fun n => storeStrings (Wg n) n

theorem get_put (o j : Nat) (v : V) : ∀ l, dictGet j (putObj o v l) = if j = o then some v else dictGet j l
  | [] => by 
    simp only [putObj, dictGet]
    by_cases h : j = o
    · simp [h]
    · simp [h, Ne.symm h]
  | (a, w) :: l => by
    cases a <;> simp only [putObj, dictGet, get_put o j v l]
    rename_i m
    by_cases h : m = o
    · subst h; simp only [if_true, dictGet]; by_cases h2 : m = j
      · simp [h2]
      · simp [h2, Ne.symm h2]
    · simp only [if_neg h, dictGet, get_put o j v l]
      by_cases h2 : m = j
      · subst h2; simp [h]
      · simp [h2]
theorem Greatest.add {E : List Int} {m x : Int} (h : Greatest E m) (hx : 0 ≤ x) : Greatest (E ++ [x]) (max m x) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by omega, fun e he => ?_, ?_⟩
  · rcases List.mem_append.1 he with he | he
    · have := h2 e he; omega
    · simp at he; omega
  · by_cases c : m ≤ x
    · right; rw [show max m x = x by omega]; simp
    · rw [show max m x = m by omega]; rcases h3 with h | h
      · exact .inl h
      · exact .inr (by simp [h])
/-- The objects are as in `H`, but for the contents of `d`. -/
def But (d : Nat) (H h : Heap) : Prop := ∀ j a, ¬(j = d ∧ a = "[]") → h j a = H j a
theorem shows_congr {n : Nat} {h h' : Heap} {k o : Nat} {t : T} (H : ∀ j a, a ∈ ["_short_opts", "_long_opts", "type", "metavar", "_short_opt_fmt", "_long_opt_fmt", "short_first", "dest"] → h' j a = h j a) (w : Shows n h k o t) : Shows n h' k o t := by
  obtain ⟨short, long, type, meta_, d1, d2, m, first, hn1, hn2, h1, h2, hf, a1, a2, a3, a4, b1, b2, b3, hm, e⟩ := w
  refine ⟨short, long, type, meta_, d1, d2, m, first, hn1, hn2, h1, h2, hf, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun ht => (hm ht).imp id fun ⟨h, dest, hd, h5, h6⟩ => ⟨h, dest, hd, ?_, h6⟩, e⟩ <;> (rw [H _ _ (by simp)]; assumption)
/-- One loop over options -/
theorem store_list {H : Heap} {k d n : Nat} {C : Nat} {F : Nat → T} {D0 : List (V × V)} (h1 : H k "option_strings" = some (.obj d)) (h2 : H k "current_indent" = some (.int C)) (os : List Nat) (hs : ∀ o ∈ os, Shows n H k o (F o)) (hn : os.length < n)
    {s : St} {S : List Nat} {E : List Int} {M : Int} (b : But d H s.heap) (hd : ∃ D, s.heap d "[]" = some (.dct D) ∧ ∀ o, dictGet o D = if o ∈ S then some (.str (F o)) else dictGet o D0) (hm : Greatest E M) :
    ∃ s' M', over (Wg n) n (.lst (os.map .obj)) (.int M) (storeOne (Wg n) (.obj k)) s = (.ok (.int M'), s') ∧ But d H s'.heap ∧ (∃ D, s'.heap d "[]" = some (.dct D) ∧ ∀ o, dictGet o D = if o ∈ S ++ os then some (.str (F o)) else dictGet o D0) ∧
      Greatest (E ++ os.map fun o => ((C : Int) + (F o).length)) M' ∧ Keeps s s' := by
  obtain ⟨b', s', e, ⟨a, r, q1, q2, q3, q4, M', q5, q6⟩, q7⟩ := over_inv (W := Wg n) rfl (body := storeOne (Wg n) (.obj k))
    (fun rest m h => ∃ a r, os = a ++ r ∧ rest = r.map V.obj ∧ But d H h ∧ (∃ D, h d "[]" = some (.dct D) ∧ ∀ o, dictGet o D = if o ∈ S ++ a then some (.str (F o)) else dictGet o D0) ∧ ∃ M', m = .int M' ∧ Greatest (E ++ a.map fun o => ((C : Int) + (F o).length)) M') (by
      rintro x rest m s ⟨a, r, q1, q2, q3, ⟨D, q4, q4'⟩, M, rfl, q6⟩
      cases r with
      | nil => simp at q2
      | cons o r =>
        simp at q2; obtain ⟨rfl, rfl⟩ := q2
        have sh : Shows n s.heap k o (F o) := shows_congr (fun j a m => q3 j a (by rintro ⟨_, rfl⟩; simp at m)) (hs o (by rw [q1]; simp))
        obtain ⟨s1, e1, hh, kk⟩ := titles_run sh
        have len : ∀ (t : T) (s : St), numV "len(_)" [.str t] s = (.ok (t.length : Int), s) := fun _ _ => rfl
        refine ⟨.int (max M ((F o).length + C)), { s1 with heap := s1.heap.set d "[]" (.dct (putObj o (.str (F o)) D)) }, ?_, ⟨a ++ [o], r, by simp [q1], rfl, ?_, ⟨putObj o (.str (F o)) D, by simp [Heap.set], ?_⟩, _, rfl, ?_⟩, kk.trans (.heap _)⟩
        · have a1 : s.heap k "option_strings" = some (.obj d) := by rw [q3 _ _ (by simp)]; exact h1
          have a2 : s.heap k "current_indent" = some (.int C) := by rw [q3 _ _ (by simp)]; exact h2
          have so : setObj d o (.str (F o)) s1 = (.ok .none, { s1 with heap := s1.heap.set d "[]" (.dct (putObj o (.str (F o)) D)) }) := by unfold setObj; rw [hh, q4]
          unfold storeOne; run [e1, hh, a1, so, len, a2]
        · intro j a hj; rw [← q3 j a hj, ← hh]; simp only [Heap.set, if_neg hj]
        · intro j; rw [get_put, q4']
          by_cases h : j = o
          · subst h; simp
          · simp [h]
        · rw [List.map_append, ← List.append_assoc]; have := q6.add (x := (C : Int) + (F o).length) (by omega)
          rw [show max M (↑(F o).length + (C : Int)) = max M (↑C + ↑(F o).length) by omega]; exact this) (v := .lst (os.map .obj)) (os.map .obj) rfl n (.int M) s (by simpa using hn)
    ⟨[], os, rfl, rfl, b, by simpa using hd, M, rfl, by simpa using hm⟩
  have : r = [] := by cases r with | nil => rfl | cons _ _ => simp at q2
  subst this; rw [List.append_nil] at q1; subst q1
  exact ⟨s', M', by rw [e, q5], q3, q4, q6, q7⟩
theorem store_groups {H : Heap} {k d n : Nat} {C : Nat} {F : Nat → T} {D0 : List (V × V)} (h1 : H k "option_strings" = some (.obj d)) (h2 : H k "current_indent" = some (.int C)) (gs : List (Nat × List Nat)) (hs : ∀ g ∈ gs, ∀ o ∈ g.2, Shows n H k o (F o)) (hn : gs.length < n)
    (hg : ∀ g ∈ gs, H g.1 "option_list" = some (.lst (g.2.map .obj)) ∧ g.2.length < n)
    {s : St} {S : List Nat} {E : List Int} {M : Int} (b : But d H s.heap) (hd : ∃ D, s.heap d "[]" = some (.dct D) ∧ ∀ o, dictGet o D = if o ∈ S then some (.str (F o)) else dictGet o D0) (hm : Greatest E M) :
    ∃ s' M', over (Wg n) n (.lst (gs.map fun g => .obj g.1)) (.int M) (fun m g => do over (Wg n) n (← (Wg n).attr "option_list" g) m (storeOne (Wg n) (.obj k))) s = (.ok (.int M'), s') ∧ But d H s'.heap ∧
      (∃ D, s'.heap d "[]" = some (.dct D) ∧ ∀ o, dictGet o D = if o ∈ S ++ gs.flatMap (·.2) then some (.str (F o)) else dictGet o D0) ∧
      Greatest (E ++ gs.flatMap fun g => g.2.map fun o => ((C : Int) + (F o).length)) M' ∧ Keeps s s' := by
  obtain ⟨b', s', e, ⟨a, r, q1, q2, q3, q4, M', q5, q6⟩, q7⟩ := over_inv (W := Wg n) rfl (body := fun m g => do over (Wg n) n (← (Wg n).attr "option_list" g) m (storeOne (Wg n) (.obj k)))
    (fun rest m h => ∃ a r, gs = a ++ r ∧ rest = r.map (fun g => V.obj g.1) ∧ But d H h ∧ (∃ D, h d "[]" = some (.dct D) ∧ ∀ o, dictGet o D = if o ∈ S ++ a.flatMap (·.2) then some (.str (F o)) else dictGet o D0) ∧
      ∃ M', m = .int M' ∧ Greatest (E ++ a.flatMap fun g => g.2.map fun o => ((C : Int) + (F o).length)) M') (by
      rintro x rest m s ⟨a, r, q1, q2, q3, q4, M, rfl, q6⟩
      cases r with
      | nil => simp at q2
      | cons g r =>
        simp at q2; obtain ⟨rfl, rfl⟩ := q2
        have hm : g ∈ gs := by rw [q1]; simp
        obtain ⟨s1, M1, e1, r1, r2, r3, r4⟩ := store_list h1 h2 g.2 (hs g hm) (hg g hm).2 q3 q4 q6
        have a1 : s.heap g.1 "option_list" = some (.lst (g.2.map .obj)) := by rw [q3 _ _ (by simp)]; exact (hg g hm).1
        refine ⟨_, s1, ?_, ⟨a ++ [g], r, by simp [q1], rfl, r1, by simpa only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc] using r2, M1, rfl, by simpa using r3⟩, r4⟩
        run [a1]; exact e1) (v := .lst (gs.map fun g => .obj g.1)) (gs.map fun g => .obj g.1) rfl n (.int M) s (by simpa using hn)
    ⟨[], gs, rfl, rfl, b, by simpa using hd, M, rfl, by simpa using hm⟩
  have : r = [] := by cases r with | nil => rfl | cons _ _ => simp at q2
  subst this; rw [List.append_nil] at q1; subst q1
  exact ⟨s', M', by rw [e, q5], q3, q4, q6, q7⟩
theorem indent_run {s : St} {k : Nat} {c i l : Int} (h1 : s.heap k "current_indent" = some (.int c)) (h2 : s.heap k "indent_increment" = some (.int i)) (h3 : s.heap k "level" = some (.int l)) :
    quiet (indent W0 (.obj k)) s = (.ok .none, { s with heap := (s.heap.set k "current_indent" (.int (c + i))).set k "level" (.int (l + 1)) }) := by
  unfold quiet indent; run [h1, h2, h3]
theorem dedent_run {s : St} {k : Nat} {c i l : Int} (h1 : s.heap k "current_indent" = some (.int c)) (h2 : s.heap k "indent_increment" = some (.int i)) (h3 : s.heap k "level" = some (.int l)) (h : 0 ≤ c - i) :
    quiet (dedent W0 (.obj k)) s = (.ok .none, { s with heap := (s.heap.set k "current_indent" (.int (c - i))).set k "level" (.int (l - 1)) }) := by
  unfold quiet dedent; run [h1, h2, h3, ge_iff_le, h, decide_true]
theorem storeReal_proven : StoreReal := by
  intro s k p d n c i l w top D own groups F all p1 p2 hg hn1 hn2 hF a1 a2 a3 a4 a5 a6 a7
  let H1 : Heap := (s.heap.set k "current_indent" (.int ((c : Int) + i))).set k "level" (.int (l + 1))
  let H2 : Heap := (s.heap.set k "current_indent" (.int ((c : Int) + i + i))).set k "level" (.int (l + 1 + 1))
  have old : ∀ j a, a ≠ "current_indent" → a ≠ "level" → H1 j a = s.heap j a ∧ H2 j a = s.heap j a := by intro j a h1 h2; simp [H1, H2, Heap.set, h1, h2]
  have sh1 : ∀ o ∈ all, Shows n H1 k o (F o) ∧ Shows n H2 k o (F o) := fun o ho => by
    constructor <;> refine shows_congr (fun j a m => ?_) (hF o ho) <;> (have := old j a (by rintro rfl; simp at m) (by rintro rfl; simp at m))
    exact this.1
    exact this.2
  obtain ⟨s2, M1, e2, b2, ⟨D2, d2, d2'⟩, m2, k2⟩ := store_list (H := H1) (C := c + i) (F := F) (D0 := D) (by rw [(old _ _ (by decide) (by decide)).1]; exact a1) (by simp [H1, Heap.set]) own (fun o ho => (sh1 o (by simp [all, ho])).1) hn1
    (s := { s with heap := H1 }) (S := []) (E := []) (M := 0) (fun _ _ _ => rfl) ⟨D, by show H1 d "[]" = _; rw [(old _ _ (by decide) (by decide)).1]; exact a2, by simp⟩ ⟨Int.le_refl _, by simp, .inl rfl⟩
  have c1 : s2.heap k "current_indent" = some (.int ((c : Int) + i)) := by rw [b2 _ _ (by simp)]; simp [H1, Heap.set]
  have c2 : s2.heap k "indent_increment" = some (.int i) := by rw [b2 _ _ (by simp), (old _ _ (by decide) (by decide)).1]; exact a4
  have c3 : s2.heap k "level" = some (.int (l + 1)) := by rw [b2 _ _ (by simp)]; simp [H1, Heap.set]
  have b3 : But d H2 ((s2.heap.set k "current_indent" (.int ((c : Int) + i + i))).set k "level" (.int (l + 1 + 1))) := by
    intro j a hj; simp only [Heap.set, H2]; rw [b2 j a hj]; simp only [H1, Heap.set]; repeat' split
    all_goals first | rfl | simp_all
  obtain ⟨s4, M2, e4, b4, ⟨D4, d4, d4'⟩, m4, k4⟩ := store_groups (H := H2) (C := c + i + i) (F := F) (D0 := D) (by rw [(old _ _ (by decide) (by decide)).2]; exact a1) (by simp [H2, Heap.set]) groups (fun g hg o ho => (sh1 o (by simp only [all, List.mem_append, List.mem_flatMap]; exact .inr ⟨g, hg, ho⟩)).2) hn2
    (fun g m => by rw [(old _ _ (by decide) (by decide)).2]; exact hg g m)
    (s := { s2 with heap := (s2.heap.set k "current_indent" (.int ((c : Int) + i + i))).set k "level" (.int (l + 1 + 1)) }) (S := [] ++ own) b3 ⟨D2, by simp only [Heap.set]; simpa using d2, d2'⟩ m2
  have f1 : s4.heap k "current_indent" = some (.int ((c : Int) + i + i)) := by rw [b4 _ _ (by simp)]; simp [H2, Heap.set]
  have f2 : s4.heap k "indent_increment" = some (.int i) := by rw [b4 _ _ (by simp), (old _ _ (by decide) (by decide)).2]; exact a4
  have f3 : s4.heap k "level" = some (.int (l + 1 + 1)) := by rw [b4 _ _ (by simp)]; simp [H2, Heap.set]
  have f4 : s4.heap k "max_help_position" = some (.int top) := by rw [b4 _ _ (by simp), (old _ _ (by decide) (by decide)).2]; exact a7
  have f5 : s4.heap k "width" = some (.int w) := by rw [b4 _ _ (by simp), (old _ _ (by decide) (by decide)).2]; exact a6
  have g1 : s2.heap p "option_groups" = some (.lst (groups.map fun g => .obj g.1)) := by rw [b2 _ _ (by simp), (old _ _ (by decide) (by decide)).1]; exact p2
  let H5 : Heap := (((((s4.heap.set k "current_indent" (.int ((c : Int) + i + i - i))).set k "level" (.int (l + 1 + 1 - 1))).set k "current_indent" (.int ((c : Int) + i + i - i - i))).set k "level" (.int (l + 1 + 1 - 1 - 1))).set k "help_position" (.int (min (M2 + 2) top))).set k "help_width" (.int (max (w - min (M2 + 2) top) 11))
  refine ⟨H5, D4, M2, min (M2 + 2) top, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have i1 := indent_run (s := s) a3 a4 a5
    have i2 := indent_run (s := s2) c1 c2 c3
    have i3 := dedent_run (s := s4) f1 f2 f3 (by omega)
    have i4 := dedent_run (k := k) (s := { s4 with heap := (s4.heap.set k "current_indent" (.int ((c : Int) + i + i - i))).set k "level" (.int (l + 1 + 1 - 1)) }) (c := (c : Int) + i + i - i) (i := i) (l := l + 1 + 1 - 1) (by simp [Heap.set]) (by simpa [Heap.set] using f2) (by simp [Heap.set]) (by omega)
    unfold storeStrings
    run [i1, p1]
    rw [show (Heap.set _ k "level" _) = H1 from rfl, e2]
    run [i2, g1]
    simp only [w_attr] at e4; rw [e4]
    run [i3, i4, f4, f5]
    rfl
  · show H5 d "[]" = _; simpa [H5, Heap.set] using d4
  · intro o ho; rw [d4' o, if_pos (by simpa [all] using ho)]
  · intro o ho; rw [d4' o, if_neg (by simpa [all] using ho)]
  · simpa [Int.add_assoc] using m4
  · simp [H5, Heap.set]
  · by_cases h : M2 + 2 ≤ top
    · exact .inl ⟨by omega, by omega⟩
    · exact .inr ⟨by omega, by omega⟩
  · simp only [H5, Heap.set, and_self, if_true]; congr 2; split <;> omega
  · intro j a h1 h2
    have hb := b4 j a h1
    by_cases hj : j = k
    · subst hj
      by_cases x1 : a = "current_indent"
      · subst x1; simp [H5, Heap.set, a3]
      · by_cases x2 : a = "level"
        · subst x2; simp [H5, Heap.set, a5]
        · have x3 : a ≠ "help_position" := fun h => h2 ⟨rfl, .inl h⟩
          have x4 : a ≠ "help_width" := fun h => h2 ⟨rfl, .inr h⟩
          simp only [H5, Heap.set, x1, x2, x3, x4, and_false, if_false]; rw [hb, (old _ _ x1 x2).2]
    · simp only [H5, Heap.set, hj, false_and, if_false]; rw [hb]; simp [H2, Heap.set, hj]
end PyLean.TextLibs.Rt
