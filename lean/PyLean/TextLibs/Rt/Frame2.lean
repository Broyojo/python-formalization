import PyLean.TextLibs.Rt.Frame

/-! `FrameSummary._set_lines`, `FrameSummary.line` and `_ExceptionPrintContext.emit` on actual values -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxRecDepth 100000
namespace PyLean.TextLibs.Rt.Fr

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Tb
open PyLean.TextLibs.Rt hiding unmodelled see
open PyLean.UnicodeObj (isSpace isLinebreak)

variable (src : T → Int → T) (code : V → Int → T)

/-- `x` is `t` without the white space at its end. -/
def Stripped (t x : T) : Prop := (∃ w, t = x ++ w ∧ ∀ c ∈ w, isSpace c = true) ∧ ∀ c, x.getLast? = some c → isSpace c = false
/-- `x` is `t` without the white space at both ends. -/
def Bare (t x : T) : Prop := (∃ v w, t = v ++ x ++ w ∧ (∀ c ∈ v, isSpace c = true) ∧ ∀ c ∈ w, isSpace c = true) ∧ (∀ c, x.head? = some c → isSpace c = false) ∧ ∀ c, x.getLast? = some c → isSpace c = false
theorem head_drop (p : Nat → Bool) (l : T) (c : Nat) (h : (l.dropWhile p).head? = some c) : p c = false := by
  have := List.head?_dropWhile_not p l; rw [h] at this; simpa using this
theorem rstrip_is (t : T) : Stripped t (rstrip t) := by
  obtain ⟨w, e, hw⟩ := split_while isSpace t.reverse
  refine ⟨⟨w.reverse, ?_, fun c hc => hw c (by simpa using hc)⟩, fun c hc => ?_⟩
  · have := congrArg List.reverse e; rw [List.reverse_reverse, List.reverse_append] at this; exact this
  · unfold rstrip at hc; rw [List.getLast?_reverse] at hc; exact head_drop _ _ _ hc
theorem strip_is (t : T) : Bare t (strip t) := by
  obtain ⟨v, e, hv⟩ := split_while isSpace t
  obtain ⟨⟨w, e2, hw⟩, h⟩ := rstrip_is (t.dropWhile isSpace)
  refine ⟨⟨v, w, ?_, hv, hw⟩, fun c hc => ?_, h⟩
  · rw [List.append_assoc]; unfold strip; rw [← e2]; exact e
  · unfold strip at hc
    cases hr : rstrip (t.dropWhile isSpace) with
    | nil => rw [hr] at hc; cases hc
    | cons a l => rw [hr] at hc e2; refine head_drop isSpace t c ?_; rw [e2]; exact hc

/-! ### The loops -/

theorem forT_nil {α : Type} {W : World St V} (hW : W.next = nextT) {body : α → V → Mt α} {k n : Nat} {b : α} {s : St} (h : s.its k = []) : forX W body (.it k) (n + 1) b s = (.ok b, s) := by
  rw [forX, bind_run, hW]; go [h]
theorem forT_cons {α : Type} {W : World St V} (hW : W.next = nextT) {body : α → V → Mt α} {k n : Nat} {b : α} {s : St} {x : V} {l : List V} (h : s.its k = x :: l) :
    forX W body (.it k) (n + 1) b s = match body b x (pop s k l) with | (.ok b, s) => forX W body (.it k) n b s | (.error e, s) => (.error e, s) := by
  have e1 : nextT (.it k) s = (.ok (some x), pop s k l) := by show (match s.its k with | [] => _ | v :: r => _ : Out PyExc St (Option V)) = _; rw [h]; rfl
  rw [forX, bind_run, hW, e1]; dsimp only
  rw [bind_run]; rcases body b x (pop s k l) with ⟨_ | _, _⟩ <;> rfl
/-- A loop that collects something for each item, while the objects are `H` -/
theorem forT_map {β γ : Type} {W : World St V} (hW : W.next = nextT) {mk : γ → V} {body : List β → V → Mt (List β)} {G : γ → β} (H : Heap) (hb : ∀ b t s, s.heap = H → body b (mk t) s = (.ok (b ++ [G t]), s)) (k : Nat) :
    ∀ (l : List γ) (n : Nat) (b : List β) (s : St), l.length < n → s.heap = H → s.its k = l.map mk → ∃ s', forX W body (.it k) n b s = (.ok (b ++ l.map G), s') ∧ s'.heap = H
  | [], n + 1, b, s, _, hs, h => ⟨s, by rw [forT_nil hW h]; simp, hs⟩
  | t :: l, n + 1, b, s, hn, hs, h => by
    have h : s.its k = mk t :: l.map mk := h
    rw [forT_cons hW h, hb _ _ _ (by simpa using hs)]; dsimp only
    obtain ⟨s', e, e2⟩ := forT_map hW H hb k l n (b ++ [G t]) (pop s k (l.map mk)) (by simp at hn; omega) (by simpa using hs) (by simp)
    exact ⟨s', by rw [e]; simp, e2⟩
  | l, 0, _, _, hn, _, _ => absurd hn (by omega)

/-! ### `_set_lines` -/

/-- The line `i` that is shown: that of `linecache` without the white space at its end; if this is empty, and there is a code object, and the name of the file begins with `<`, that of the code object. -/
def shown (f : T) (c : V) (i : Int) : T := if rstrip (src f i) = [] ∧ isNoneV c = false ∧ f.head? = some 60 then rstrip (code c i) else rstrip (src f i)
def linesOf (f : T) (c : V) (a b : Int) : T := if b < a then [10] else (upTo a (b + 1)).flatMap fun i => shown src code f c i ++ [10]
/-- `_set_lines()`: if `_lines` is None and both line numbers are ints, `_lines` becomes the lines from `lineno` to `end_lineno`, each with one line end, in place of its own white space (one line end alone if `end_lineno` is smaller); nothing else changes. If `_lines` is there, or a line number is None, nothing changes at all. -/
def LinesLaw (g : (T → Int → T) → (V → Int → T) → Nat → V → Mt Unit) : Prop := ∀ src code (s : St) (n k : Nat) (f : T) (c old la lb : V), s.heap k "filename" = some (.str f) → s.heap k "_code" = some c → s.heap k "_lines" = some old → s.heap k "lineno" = some la → s.heap k "end_lineno" = some lb →
  ((old ≠ .none ∨ la = .none ∨ lb = .none) → see (g src code n (.obj k) s) = (.ok (), s.heap)) ∧
  ∀ a b : Int, old = .none → la = .int a → lb = .int b → (b + 1 - a).toNat < n → see (g src code n (.obj k) s) = (.ok (), s.heap.set k "_lines" (.str (linesOf src code f c a b)))
def LinesReal : Prop := LinesLaw fun src code => setLines (w1 src code)
theorem isNone_iff (v : V) : isNoneV v = true ↔ v = .none := by cases v <;> simp [isNoneV]
theorem join_ends (F : Int → T) : ∀ l : List Int, l ≠ [] → [10].intercalate (l.map F) ++ [10] = l.flatMap fun i => F i ++ [10]
  | [], h => absurd rfl h
  | [i], _ => by simp [List.intercalate]
  | i :: j :: l, _ => by
    have := join_ends F (j :: l) (by simp)
    simp only [List.map_cons, List.flatMap_cons, List.intercalate, List.intersperse, List.flatten_cons, List.append_assoc] at *
    rw [this]
theorem begins (f : T) : (cs "<" : T).isPrefixOf f = decide (f.head? = some 60) := by
  have : (cs "<" : T) = [60] := rfl
  rw [this]; cases f with
  | nil => rfl
  | cons x f => simp only [List.isPrefixOf, Bool.and_true, List.head?_cons, Option.some.injEq]; rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]; exact eq_comm
theorem fromCode_run (s : St) (k : Nat) (f t : T) (c : V) (h1 : s.heap k "filename" = some (.str f)) (h2 : s.heap k "_code" = some c) : fromCode (world (callT src code)) (.obj k) (.str t) s = (.ok (decide (t = [] ∧ isNoneV c = false ∧ f.head? = some 60)), s) := by
  unfold fromCode; go [h1, h2, attrNone, begins]
  cases t with
  | nil => cases hc : isNoneV c <;> simp
  | cons a t => simp
/-- One pass of the loop -/
def passL (k : Nat) : List V → V → Mt (List V) := fun lines lineno => do
  let f ← (w1 src code).attr "filename" (.obj k)
  let line ← (w1 src code).call "_.rstrip()" [← (w1 src code).call "linecache.getline(_, _)" [f, lineno]]
  let c ← fromCode (w1 src code) (.obj k) line
  let line ← if c = true then do
      let co ← (w1 src code).attr "_code" (.obj k)
      (w1 src code).call "_.rstrip()" [← (w1 src code).call "linecache._getline_from_code(_, _)" [co, lineno]]
    else pure line
  return lines ++ [line]
theorem pass_run (s : St) (k : Nat) (f : T) (c : V) (h1 : s.heap k "filename" = some (.str f)) (h2 : s.heap k "_code" = some c) (r : List V) (i : Int) (s1 : St) (hs : s1.heap = s.heap) :
    passL src code k r (.int i) s1 = (.ok (r ++ [.str (shown src code f c i)]), s1) := by
  have hc := fromCode_run src code s1 k f (rstrip (src f i)) c (by rw [hs, h1]) (by rw [hs, h2])
  unfold passL; go [hs, h1, hc]
  unfold shown
  by_cases h : rstrip (src f i) = [] ∧ isNoneV c = false ∧ f.head? = some 60
  · rw [if_pos h, decide_eq_true h]; go [hs, h2]
  · rw [if_neg h, decide_eq_false h]; go []
theorem linesReal_proven : LinesReal := by
  intro src code s n k f c old la lb h1 h2 h3 h4 h5
  refine ⟨fun h => ?_, fun a b e1 e2 e3 hn => ?_⟩
  · have : linesMissing (w1 src code) (.obj k) s = (.ok false, s) := by
      unfold linesMissing; go [attrNone, h3, h4, h5]
      rcases h with h | rfl | rfl
      · have : isNoneV old = false := by rw [Bool.eq_false_iff, Ne, isNone_iff]; exact h
        simp [this]
      · cases isNoneV old <;> simp [isNoneV]
      · cases isNoneV old <;> cases isNoneV la <;> simp [isNoneV]
    dsimp only; unfold setLines; rw [bind_run, this]; rfl
  · subst e1 e2 e3
    have hm : linesMissing (w1 src code) (.obj k) s = (.ok true, s) := by unfold linesMissing; go [attrNone, h3, h4, h5]
    dsimp only; unfold setLines; rw [bind_run, hm]; go [h4, h5, add]
    have hb := fun r i s1 hs => pass_run src code s k f c h1 h2 r i s1 hs
    obtain ⟨s', e, e2⟩ := forT_map (W := w1 src code) rfl (mk := V.int) (G := fun i => V.str (shown src code f c i)) s.heap hb s.top (upTo a (b + 1)) n [] (begun s ((upTo a (b + 1)).map .int)) (by simpa [upTo] using hn) rfl (by simp)
    unfold passL at e; simp only [w1_eq, f_attr, f_call] at e
    rw [e]; dsimp only
    have hj : strs (([] : List V) ++ (upTo a (b + 1)).map fun i => V.str (shown src code f c i)) = some ((upTo a (b + 1)).map (shown src code f c)) := by
      rw [List.nil_append, show ((upTo a (b + 1)).map fun i => V.str (shown src code f c i)) = ((upTo a (b + 1)).map (shown src code f c)).map V.str by simp, strs_map]
    go [joinT, hj, e2]
    unfold see; dsimp only
    congr 3
    unfold linesOf
    split
    · have : upTo a (b + 1) = [] := by unfold upTo; rw [show (b + 1 - a).toNat = 0 by omega]; rfl
      rw [this]; rfl
    · rw [join_ends _ _ (by unfold upTo; simp; omega)]

/-! ### `line` -/

/-- `line`: with `_lines` a text `x ++ r`, in which `x` has no line end and `r` is empty or begins with one, it is `x` without the white space at both ends, and nothing changes. With `_lines` None and a line number None it is None. Else `_set_lines()` first sets `_lines`; then it is line `lineno` without the white space at both ends (that of the file, or that of the code object as in `_set_lines`), or `''` if `end_lineno` is smaller, provided that a line of linecache has a line end at its end only. -/
def LineLaw (g : (T → Int → T) → (V → Int → T) → Nat → V → Mt V) : Prop := ∀ src code (s : St) (n k : Nat) (f : T) (c old la lb : V), s.heap k "filename" = some (.str f) → s.heap k "_code" = some c → s.heap k "_lines" = some old → s.heap k "lineno" = some la → s.heap k "end_lineno" = some lb →
  (∀ x r, old = .str (x ++ r) → 10 ∉ x → (r = [] ∨ r.head? = some 10) → ∃ y, Bare x y ∧ see (g src code n (.obj k) s) = (.ok (.str y), s.heap)) ∧
  (old = .none → (la = .none ∨ lb = .none) → see (g src code n (.obj k) s) = (.ok .none, s.heap)) ∧
  ∀ a b : Int, old = .none → la = .int a → lb = .int b → (b + 1 - a).toNat < n → (∀ i, 10 ∉ rstrip (src f i) ∧ 10 ∉ rstrip (code c i)) →
    ∃ y, (if b < a then y = [] else Bare (shown src code f c a) y) ∧ see (g src code n (.obj k) s) = (.ok (.str y), s.heap.set k "_lines" (.str (linesOf src code f c a b)))
def LineReal : Prop := LineLaw fun src code n => frameLine (w2 src code n)
theorem before_end (x r : T) (h : 10 ∉ x) (hr : r = [] ∨ r.head? = some 10) : (x ++ r).takeWhile (· != 10) = x := by
  induction x with
  | nil => rcases hr with rfl | hr; rfl; cases r <;> simp_all
  | cons c x ih => simp at h; rw [List.cons_append, List.takeWhile_cons, if_pos (by simpa using Ne.symm h.1), ih h.2]
theorem line_after (src : T → Int → T) (code : V → Int → T) (n k : Nat) (s s1 : St) (h : setLines (w1 src code) n (.obj k) s = (.ok (), s1)) :
    (∀ t, s1.heap k "_lines" = some (.str t) → frameLine (w2 src code n) (.obj k) s = (.ok (.str (strip (t.takeWhile (· != 10)))), s1)) ∧ (s1.heap k "_lines" = some .none → frameLine (w2 src code n) (.obj k) s = (.ok .none, s1)) := by
  have h0 : (w2 src code n).call "_._set_lines()" [.obj k] s = (.ok .none, s1) := by
    show (setLines (w1 src code) n (.obj k) >>= fun _ => pure V.none) s = _
    rw [bind_run, h]; rfl
  refine ⟨fun t ht => ?_, fun ht => ?_⟩
  · unfold frameLine; rw [bind_run, h0]; dsimp only; unfold w2; go [call2, attrNone, ht, Tb.item, partT, itemT]
  · unfold frameLine; rw [bind_run, h0]; dsimp only; unfold w2; go [call2, attrNone, ht]
theorem see_run {α : Type} {r : Out PyExc St α} {a : Except PyExc α} {h : Heap} (e : see r = (a, h)) : ∃ s, r = (a, s) ∧ s.heap = h := by
  rcases r with ⟨x, s⟩; unfold see at e; cases e; exact ⟨s, rfl, rfl⟩
theorem lineReal_proven : LineReal := by
  intro src code s n k f c old la lb h1 h2 h3 h4 h5
  obtain ⟨L1, L2⟩ := linesReal_proven src code s n k f c old la lb h1 h2 h3 h4 h5
  refine ⟨fun x r e hx hr => ?_, fun e he => ?_, fun a b e1 e2 e3 hn hl => ?_⟩
  · obtain ⟨s1, e1, e2⟩ := see_run (L1 (.inl (by rw [e]; simp)))
    refine ⟨strip x, strip_is x, ?_⟩; dsimp only
    rw [(line_after src code n k s s1 e1).1 (x ++ r) (by rw [e2, h3, e]), before_end x r hx hr]; unfold see; rw [e2]
  · obtain ⟨s1, e1, e2⟩ := see_run (L1 (.inr he)); dsimp only
    rw [(line_after src code n k s s1 e1).2 (by rw [e2, h3, e])]; unfold see; rw [e2]
  · obtain ⟨s1, e4, e5⟩ := see_run (L2 a b e1 e2 e3 hn)
    refine ⟨strip ((linesOf src code f c a b).takeWhile (· != 10)), ?_, ?_⟩
    · unfold linesOf; split
      · rfl
      · obtain ⟨m, hm⟩ : ∃ m, upTo a (b + 1) = a :: m := by
          unfold upTo; obtain ⟨j, hj⟩ : ∃ j, (b + 1 - a).toNat = j + 1 := ⟨(b - a).toNat, by omega⟩
          rw [hj, List.range_succ_eq_map]; exact ⟨_, by rw [List.map_cons]; simp; rfl⟩
        rw [hm, List.flatMap_cons, List.append_assoc, before_end _ _ (by unfold shown; split; exact (hl a).2; exact (hl a).1) (.inr rfl)]
        exact strip_is _
    · dsimp only; rw [(line_after src code n k s s1 e4).1 (linesOf src code f c a b) (by rw [e5]; simp [Heap.set])]; unfold see; rw [e5]

/-! ### `emit` -/

/-- Each text that the generator yields is put behind those in the attribute `out` of the object `o`. -/
def putO (o : Nat) (v : V) : Mt Unit := fun s => match s.heap o "out" with
  | some (.lst l) => (.ok (), { s with heap := s.heap.set o "out" (.lst (l ++ [v])) })
  | _ => (.error (.named "unmodelled" ""), s)
/-- What stands before each line: two spaces for each group in which the exception lies, and then, in a group, the margin and a space. -/
def edge (d : Nat) (m : T) : T := List.replicate (2 * d) 32 ++ if d = 0 then [] else m ++ [32]
/-- A text: its lines, and what stands behind the last line end -/
structure Lines where
  ls : List T
  tail : T
def Lines.text (x : Lines) : T := x.ls.flatMap (· ++ [10]) ++ x.tail
/-- No other character at which `splitlines` breaks a text (`\r`, `\v`, `\f`, U+2028 and so on) lies in it. -/
def Lines.plain (x : Lines) : Prop := (∀ l ∈ x.ls, ∀ c ∈ l, isLinebreak c = false) ∧ ∀ c ∈ x.tail, isLinebreak c = false
def Lines.marked (p : T) (x : Lines) : T := x.ls.flatMap (fun l => p ++ l ++ [10]) ++ if x.tail = [] then [] else p ++ x.tail
/-- `emit(x, margin)` for a text `x`, or for a list of texts: it yields one text for each, in which `edge` stands before each line, also an empty one, and before what lies behind the last line end if that is not empty; nothing else is changed in it, and nothing else changes. The margin is `|` if it is None or not given. -/
def EmitLaw (g : Nat → Nat → V → V → Option V → Mt Unit) : Prop := ∀ (s : St) (n k o d : Nat) (old : List V) (m : Option V) (mt : T), s.heap k "exception_group_depth" = some (.int d) → s.heap o "out" = some (.lst old) → ((m = none ∨ m = some .none) ∧ mt = [124] ∨ m = some (.str mt)) →
  (∀ x : Lines, x.plain → see (g o n (.obj k) (.str x.text) m s) = (.ok (), s.heap.set o "out" (.lst (old ++ [.str (x.marked (edge d mt))])))) ∧
  ∀ l : List Lines, (∀ x ∈ l, x.plain) → l.length < n → ∃ h, see (g o n (.obj k) (.lst (l.map fun x => .str x.text)) m s) = (.ok (), h) ∧ h o "out" = some (.lst (old ++ l.map fun x => .str (x.marked (edge d mt)))) ∧ ∀ a b, (a, b) ≠ (o, "out") → h a b = s.heap a b
def EmitReal : Prop := ∀ src code, EmitLaw fun o n => ctxEmit (w1 src code) n (putO o)

theorem keep_step (c : Nat) (h : isLinebreak c = false) (t : T) : keep (c :: t) = match keep t with | [] => [[c]] | l :: r => (c :: l) :: r := by
  have hc : c ≠ 13 := by rintro rfl; exact absurd h (by decide)
  rw [keep.eq_def]; split
  · contradiction
  · rename_i e; cases e; exact absurd rfl hc
  · rename_i e; cases e; rw [if_neg (by simp [h])]; cases keep t <;> rfl
theorem keep_line : ∀ (l t : T), (∀ c ∈ l, isLinebreak c = false) → keep (l ++ 10 :: t) = (l ++ [10]) :: keep t
  | [], t, _ => by rw [List.nil_append, keep.eq_def]; simp [show isLinebreak 10 = true by decide]
  | c :: l, t, h => by rw [List.cons_append, keep_step c (h c (by simp)), keep_line l t fun c hc => h c (by simp [hc])]; rfl
theorem keep_tail : ∀ l : T, (∀ c ∈ l, isLinebreak c = false) → keep l = if l = [] then [] else [l]
  | [], _ => rfl
  | c :: l, h => by
    rw [keep_step c (h c (by simp)), keep_tail l fun c hc => h c (by simp [hc])]
    cases l <;> simp
theorem marked_is (p : T) (x : Lines) (h : x.plain) : indentAll p x.text = x.marked p := by
  obtain ⟨ls, t⟩ := x; obtain ⟨h1, h2⟩ := h
  unfold indentAll Lines.text Lines.marked; dsimp only at *
  induction ls with
  | nil => rw [List.flatMap_nil, List.nil_append, keep_tail t h2]; split <;> simp
  | cons l ls ih =>
    simp only [List.flatMap_cons, List.append_assoc, List.cons_append, List.nil_append]
    rw [keep_line l _ (h1 l (by simp)), List.flatMap_cons, ih fun l hl => h1 l (by simp [hl])]; simp
theorem putO_run (o : Nat) (v : V) (s : St) (l : List V) (h : s.heap o "out" = some (.lst l)) : putO o v s = (.ok (), { s with heap := s.heap.set o "out" (.lst (l ++ [v])) }) := by unfold putO; rw [h]
/-- The loop: each text with its marks is put to the others. -/
theorem loop_run {W : World St V} (hW : W.next = nextT) (o : Nat) (p : T) {body : Unit → V → Mt Unit} (hb : ∀ x : Lines, x.plain → ∀ s l, s.heap o "out" = some (.lst l) → body () (.str x.text) s = (.ok (), { s with heap := s.heap.set o "out" (.lst (l ++ [.str (x.marked p)])) })) (j : Nat) :
    ∀ (l : List Lines) (n : Nat) (s : St) (old : List V), (∀ x ∈ l, x.plain) → l.length < n → s.heap o "out" = some (.lst old) → s.its j = l.map (fun x => .str x.text) →
      ∃ s', forX W body (.it j) n () s = (.ok (), s') ∧ s'.heap o "out" = some (.lst (old ++ l.map fun x => .str (x.marked p))) ∧ ∀ a b, (a, b) ≠ (o, "out") → s'.heap a b = s.heap a b
  | [], n + 1, s, old, _, _, h1, h => ⟨s, forT_nil hW h, by simpa using h1, fun _ _ _ => rfl⟩
  | x :: l, n + 1, s, old, hx, hn, h1, h => by
    have h : s.its j = .str x.text :: l.map (fun x => .str x.text) := h
    rw [forT_cons hW h, hb x (hx x (by simp)) _ old (by simpa using h1)]; dsimp only
    obtain ⟨s', e, e2, e3⟩ := loop_run hW o p hb j l n { pop s j (l.map fun x => .str x.text) with heap := s.heap.set o "out" (.lst (old ++ [.str (x.marked p)])) } (old ++ [.str (x.marked p)]) (fun y hy => hx y (by simp [hy])) (by simp at hn; omega) (by simp [Heap.set]) (by simp)
    refine ⟨s', by simpa using e, by rw [e2]; simp, fun a b hab => ?_⟩
    rw [e3 a b hab]; have : ¬(a = o ∧ b = "out") := fun ⟨h, h'⟩ => hab (by rw [h, h'])
    simp [Heap.set, this]
  | l, 0, _, _, _, hn, _, _ => absurd hn (by omega)
theorem indent_step (src : T → Int → T) (code : V → Int → T) (o : Nat) (p : T) (x : Lines) (hx : x.plain) (s : St) (l : List V) (h : s.heap o "out" = some (.lst l)) :
    (do let t ← callT src code "textwrap.indent(_, _, lambda line: True)" [.str x.text, .str p]; putO o t : Mt Unit) s = (.ok (), { s with heap := s.heap.set o "out" (.lst (l ++ [.str (x.marked p)])) }) := by
  go [marked_is p x hx, putO_run o _ s l h]
theorem emitReal_proven : EmitReal := by
  intro src code s n k o d old m mt h1 h2 hm
  have h3 : (2 * (d : Int)).toNat = 2 * d := by omega
  have h4 : (cs "|" : T) = [124] := rfl
  have key : ∀ (x : V), see (ctxEmit (w1 src code) n (putO o) (.obj k) x m s) = see ((do
      let one ← testT "isinstance(_, str)" [x]
      if one = true then
        let t ← callT src code "textwrap.indent(_, _, lambda line: True)" [x, .str (edge d mt)]
        putO o t
      else
        let it ← callT src code "iter(_)" [x]
        forX (world (callT src code)) (fun _ x => do
          let t ← callT src code "textwrap.indent(_, _, lambda line: True)" [x, .str (edge d mt)]
          putO o t) it n () : Mt Unit) s) := by
    intro x
    unfold ctxEmit edge
    by_cases hd : d = 0
    · subst hd
      rcases hm with ⟨rfl | rfl, rfl⟩ | rfl <;> (simp only [Option.getD_none, Option.getD_some]; go [h1, h3, add, h4]; try rfl)
    · have hd' : ((d : Int) != 0) = true := by simpa using hd
      rcases hm with ⟨rfl | rfl, rfl⟩ | rfl <;> (simp only [Option.getD_none, Option.getD_some]; go [h1, h3, add, h4, hd', hd]; try rfl)
  refine ⟨fun x hx => ?_, fun l hl hn => ?_⟩
  · dsimp only; rw [key]; go [marked_is _ x hx, putO_run o _ s old h2]; rfl
  · dsimp only; rw [key]; go []
    obtain ⟨s', e, e2, e3⟩ := loop_run (W := world (callT src code)) rfl o (edge d mt) (body := fun _ x => do let t ← callT src code "textwrap.indent(_, _, lambda line: True)" [x, .str (edge d mt)]; putO o t) (indent_step src code o (edge d mt)) s.top l n (begun s (l.map fun x => .str x.text)) old hl hn h2 (by simp)
    rw [e]; exact ⟨_, rfl, e2, e3⟩
end PyLean.TextLibs.Rt.Fr
