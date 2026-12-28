import PyLean.TextLibs.Rt.Qname
import PyLean.TextLibs.Rt.Send2

/-! `C14NWriterTarget._flush` on actual values: the text that is written, and the start tag that waited for it -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxRecDepth 100000
namespace PyLean.TextLibs.Rt

open PyLean PyLean.TextLibs.Sh PyLean.TextLibs.Op
open PyLean.CoreLibs.Cli (raise tryX cs bind_run pure_run raise_run)

/-- `word c`: `\w` takes the character; `bad`: which calls raise -/
structure FlW where
  word : Nat → Bool
  colon : word 58 = false
  feed : word 10 = false
  bad : String → List V → Option V
def isWs (c : Nat) : Bool := [32, 9, 13, 10].contains c
def trimT (t : T) : T := ((t.dropWhile isWs).reverse.dropWhile isWs).reverse
/-- The text as the C14N form has it: `&amp;`, `&lt;`, `&gt;` and `&#xD;` in place of these characters -/
def escC (t : T) : T := t.flatMap fun c => if c = 38 then cs "&amp;" else if c = 60 then cs "&lt;" else if c = 62 then cs "&gt;" else if c = 13 then cs "&#xD;" else [c]
/-- A direct matcher for `^\w+:\w+$` -/
def prefQ (w : Nat → Bool) (t : T) : Bool := match t.dropWhile w with
  | c :: r => c == 58 && !(t.takeWhile w).isEmpty && !(r.takeWhile w).isEmpty && ((r.dropWhile w).isEmpty || r.dropWhile w == [10])
  | [] => false
/-- `_start` is called; if it does not raise, the root has been seen. -/
def startM (w : FlW) (k : Nat) (a q : V) : Mv V := fun s => match w.bad "start" [a, q] with
  | some e => (.error e, noted s (.tup [.str (cs "start"), a, q]))
  | none => (.ok .none, { noted s (.tup [.str (cs "start"), a, q]) with heap := (noted s (.tup [.str (cs "start"), a, q])).heap.set k "_root_seen" (.bool true) })
@[rrun] theorem startM_run (w : FlW) (k : Nat) (a q : V) (s : St) : startM w k a q s = match w.bad "start" [a, q] with
  | some e => (.error e, noted s (.tup [.str (cs "start"), a, q]))
  | none => (.ok .none, { noted s (.tup [.str (cs "start"), a, q]) with heap := (noted s (.tup [.str (cs "start"), a, q])).heap.set k "_root_seen" (.bool true) }) := rfl
theorem inter_nil : ∀ xs : List T, ([] : T).intercalate xs = xs.flatten
  | [] => rfl
  | [x] => by simp [List.intercalate]
  | x :: y :: l => by have := inter_nil (y :: l); simp [List.intercalate, List.intersperse] at this ⊢; exact this
def flT (w : FlW) (n : String) (a : List V) : Option (Mv V) := match n, a with
  | "_(_)", [.name "''.join", .obj k] => some (withL k fun l => joinM [] l)
  | "del _[:]", [.obj k] => some (putV k (.lst []))
  | "_[-1]", [.lst l] => some (match l.getLast? with | some v => pure v | none => raise (bad "IndexError" (cs "list index out of range")))
  | "_.strip(_)", [.str t, .str [32, 9, 13, 10]] => some (pure (.str (trimT t)))
  | "_looks_like_prefix_name(_)", [.str t] => some (pure (.bool (prefQ w.word t)))
  | "_._start(*_, _)", [.obj k, a, q] => some (startM w k a q)
  | "_._write(_)", [_, t] => some (out w.bad "write" [t] .none)
  | "_escape_cdata_c14n(_)", [.str t] => some (pure (.str (escC t)))
  | _, _ => none
rtable flT
abbrev Wfl (w : FlW) : World St V := vW (also (flT w) base) cmps
/-- `t` is `x` without the white space of XML at its ends -/
def Trimmed (x t : T) : Prop := ∃ a b, x = a ++ t ++ b ∧ (∀ c ∈ a ++ b, c ∈ [32, 9, 13, 10]) ∧ (∀ c, t.head? = some c → c ∉ [32, 9, 13, 10]) ∧ ∀ c, t.getLast? = some c → c ∉ [32, 9, 13, 10]
/-- `t` is two words with a colon between them; a line feed may be behind -/
def TwoWords (w : Nat → Bool) (t : T) : Prop := ∃ a b e, t = a ++ 58 :: (b ++ e) ∧ a ≠ [] ∧ b ≠ [] ∧ (∀ c ∈ a ++ b, w c = true) ∧ (e = [] ∨ e = [10])
/-- `_flush()`: let `t` be the collected texts together, without white space at the ends if `strip_text` is on and the innermost element does not preserve space. The list is empty afterwards. If a start tag waits, `_start` gets it with `t`, if `t` is two words with a colon, or with None, and no start tag waits then; in the first case that is all. Else `t` is written with its escapes, if it is not empty and the root has been seen, and a start tag that was written has been. An exception of `_start` or `_write` ends it. -/
def FlushLaw (f : FlW → V × Option V → Mv Unit) : Prop := ∀ (w : FlW) (s : St) (k i : Nat) (xs : List T) (strip seen : Bool) (keep : List Bool) (last : Bool) (pend : Option (List V)) (l : List V) (t : T),
  k ≠ 7 → i ≠ 7 → s.heap k "_data" = some (.obj i) → s.heap i "[]" = some (.lst (xs.map .str)) → s.heap k "_strip_text" = some (.bool strip) → s.heap k "_preserve_space" = some (.lst ((keep ++ [last]).map .bool)) →
  s.heap k "_pending_start" = some (match pend with | some a => .tup a | none => .none) → s.heap k "_root_seen" = some (.bool seen) → s.heap 7 "log" = some (.lst l) →
  (if strip = true ∧ last = false then Trimmed xs.flatten t else t = xs.flatten) →
  let r := f w (.obj k, none) s
  let write := if t = [] then [] else [("write", [V.str (escC t)])]
  let end_ (calls : List (String × List V)) : Prop := r.1 = (match (callsOf w.bad none calls).2 with | some e => .error e | none => .ok ()) ∧ r.2.heap 7 "log" = some (.lst (l ++ (callsOf w.bad none calls).1))
  r.2.heap i "[]" = some (.lst []) ∧ r.2.heap k "_pending_start" = some .none ∧ (∀ j a, ¬(j = 7 ∧ a = "log") → ¬(j = i ∧ a = "[]") → ¬(j = k ∧ (a = "_pending_start" ∨ a = "_root_seen")) → r.2.heap j a = s.heap j a) ∧
  match pend with
  | none => end_ (if seen = true then write else [])
  | some a => (TwoWords w.word t → end_ [("start", [.tup a, .str t])]) ∧ (¬TwoWords w.word t → end_ (("start", [.tup a, .none]) :: write))
def FlushReal : Prop := FlushLaw fun w => Et.c14nFlush (Wfl w)

theorem all_drop {p : Nat → Bool} : ∀ {l : T}, (∀ c ∈ l, p c = true) → l.dropWhile p = []
  | [], _ => rfl
  | a :: l, h => by rw [List.dropWhile_cons, if_pos (h a (by simp))]; exact all_drop fun c hc => h c (by simp [hc])
theorem all_take {p : Nat → Bool} : ∀ {l : T}, (∀ c ∈ l, p c = true) → l.takeWhile p = l
  | [], _ => rfl
  | a :: l, h => by rw [List.takeWhile_cons, if_pos (h a (by simp)), all_take fun c hc => h c (by simp [hc])]
theorem isWs_iff (c : Nat) : isWs c = true ↔ c ∈ ([32, 9, 13, 10] : T) := by unfold isWs; simp
theorem trim_is (x : T) : Trimmed x (trimT x) := by
  have h1 := List.takeWhile_append_dropWhile (p := isWs) (l := x)
  have h2 := List.takeWhile_append_dropWhile (p := isWs) (l := (x.dropWhile isWs).reverse)
  have h2 := congrArg List.reverse h2
  rw [List.reverse_append, List.reverse_reverse] at h2
  refine ⟨x.takeWhile isWs, ((x.dropWhile isWs).reverse.takeWhile isWs).reverse, ?_, ?_, ?_, ?_⟩
  · unfold trimT; rw [List.append_assoc, h2, h1]
  · intro c hc
    rw [← isWs_iff]
    rcases List.mem_append.1 hc with h | h
    · exact List.all_eq_true.1 (List.all_takeWhile (p := isWs) (l := x)) c h
    · exact List.all_eq_true.1 (List.all_takeWhile (p := isWs) (l := (x.dropWhile isWs).reverse)) c (List.mem_reverse.1 h)
  · intro c hc; rw [← isWs_iff]; intro hw
    have e : (x.dropWhile isWs).head? = some c := by
      rw [← h2]; unfold trimT at hc
      cases q : ((x.dropWhile isWs).reverse.dropWhile isWs).reverse with
      | nil => rw [q] at hc; cases hc
      | cons a l => rw [q] at hc; simpa using hc
    have := List.head?_dropWhile_not isWs x
    rw [e] at this; simp [hw] at this
  · intro c hc; rw [← isWs_iff]; intro hw
    unfold trimT at hc; rw [List.getLast?_reverse] at hc
    have := List.head?_dropWhile_not isWs (x.dropWhile isWs).reverse
    rw [hc] at this; simp [hw] at this
theorem trim_of {x t : T} (h : Trimmed x t) : trimT x = t := by
  obtain ⟨a, b, rfl, h1, h2, h3⟩ := h
  have ha : ∀ c ∈ a, isWs c = true := fun c hc => (isWs_iff c).2 (h1 c (by simp [hc]))
  have hb : ∀ c ∈ b, isWs c = true := fun c hc => (isWs_iff c).2 (h1 c (by simp [hc]))
  unfold trimT
  rw [List.append_assoc, List.dropWhile_append_of_pos ha]
  rcases List.eq_nil_or_concat t with rfl | ⟨t', z, rfl⟩
  · have : b.dropWhile isWs = [] := all_drop hb
    simp [this]
  · rw [List.concat_eq_append] at h2 h3 ⊢
    have hz : isWs z = false := by have := h3 z (by simp); rw [← isWs_iff] at this; simpa using this
    have e : ((t' ++ [z]) ++ b).dropWhile isWs = (t' ++ [z]) ++ b := by
      cases t' with
      | nil => simp [hz]
      | cons y t' => have := h2 y (by simp); rw [← isWs_iff] at this; simp [this]
    rw [e, List.reverse_append, List.dropWhile_append_of_pos (fun c hc => hb c (List.mem_reverse.1 hc))]
    simp [hz]
theorem trim_one {x t t' : T} (h : Trimmed x t) (h' : Trimmed x t') : t = t' := (trim_of h).symm.trans (trim_of h')
theorem span_at (w : Nat → Bool) (a : T) (c : Nat) (r : T) (h : ∀ x ∈ a, w x = true) (hc : w c = false) : (a ++ c :: r).dropWhile w = c :: r ∧ (a ++ c :: r).takeWhile w = a := by
  rw [List.dropWhile_append_of_pos h, List.takeWhile_append_of_pos h]; simp [hc]
theorem words_iff (w : FlW) (t : T) : prefQ w.word t = true ↔ TwoWords w.word t := by
  constructor
  · intro h
    unfold prefQ at h
    have h1 := List.takeWhile_append_dropWhile (p := w.word) (l := t)
    split at h
    · rename_i c r e
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true', List.isEmpty_iff, List.isEmpty_eq_false_iff] at h
      obtain ⟨⟨⟨rfl, h2⟩, h3⟩, h4⟩ := h
      refine ⟨t.takeWhile w.word, r.takeWhile w.word, r.dropWhile w.word, ?_, h2, h3, ?_, h4⟩
      · rw [List.takeWhile_append_dropWhile, ← e, h1]
      · intro c hc
        rcases List.mem_append.1 hc with h | h
        · exact List.all_eq_true.1 (List.all_takeWhile (p := w.word) (l := t)) c h
        · exact List.all_eq_true.1 (List.all_takeWhile (p := w.word) (l := r)) c h
    · cases h
  · rintro ⟨a, b, e, rfl, ha, hb, h, he⟩
    obtain ⟨x1, x2⟩ := span_at w.word a 58 (b ++ e) (fun x hx => h x (by simp [hx])) w.colon
    have hb' : ∀ x ∈ b, w.word x = true := fun x hx => h x (by simp [hx])
    unfold prefQ; rw [x1, x2]; dsimp only
    rcases he with rfl | rfl
    · rw [List.append_nil, all_take hb', all_drop hb']
      cases a <;> cases b <;> simp at ha hb ⊢
    · obtain ⟨y1, y2⟩ := span_at w.word b 10 [] hb' w.feed
      rw [y1, y2]; cases a <;> cases b <;> simp at ha hb ⊢
theorem flushReal_proven : FlushReal := by
  intro w s k i xs strip seen keep last pend l t hk hi a1 a2 a3 a4 a5 a6 a7 ht
  dsimp only
  have tt : t = if strip = true ∧ last = false then trimT xs.flatten else xs.flatten := by
    split at ht
    · rename_i c; rw [if_pos c]; exact trim_one ht (trim_is _)
    · rename_i c; rw [if_neg c]; exact ht
  have j1 : joinM [] (xs.map .str) = pure (.str xs.flatten) := by unfold joinM; rw [strs_map]; dsimp only; rw [show ([] : T).intercalate xs = xs.flatten from inter_nil xs]
  have st : ∀ s' : St, s'.heap k "_strip_text" = some (.bool strip) → s'.heap k "_preserve_space" = some (.lst ((keep ++ [last]).map .bool)) → Et.stripped (Wfl w) (.obj k) (.str xs.flatten) s' = (.ok (.str t), s') := by
    intro s' h1 h2
    unfold Et.stripped
    rw [tt]
    cases strip <;> cases last <;> vrun [h1, h2, List.map_append, List.map_cons, List.map_nil, List.getLast?_append, List.getLast?_singleton, Option.some_or, show cs " \t\r\n" = [32, 9, 13, 10] from rfl] <;> simp
  unfold Et.c14nFlush
  vrun [a1, a2, j1]
  rw [st _ (by simp [Heap.set, a3]) (by simp [Heap.set, a4])]
  unfold Et.pending
  cases pend with
  | none =>
    cases seen <;> cases t <;> vrun [Heap.set, a5, a6, List.isEmpty_nil, List.isEmpty_cons]
    · refine ⟨fun j a h1 h2 h3 => if_neg h2, rfl, by simpa [callsOf] using a7⟩
    · refine ⟨fun j a h1 h2 h3 => if_neg h2, rfl, by simpa [callsOf] using a7⟩
    · refine ⟨fun j a h1 h2 h3 => if_neg h2, rfl, by simpa [callsOf] using a7⟩
    · rename_i c t
      have hl : ({ s with heap := s.heap.set i "[]" (.lst []) } : St).heap 7 "log" = some (.lst l) := by simp [Heap.set, a7]
      cases b1 : w.bad "write" [.str (escC (c :: t))] <;> vrun [b1, callsOf, reduceIte]
      all_goals
        refine ⟨a5, fun j a h1 h2 h3 => ?_, noted_log hl _⟩
        rw [noted_other _ _ j a h1]; exact if_neg h2
  | some a =>
    have hl : ({ s with heap := (s.heap.set i "[]" (.lst [])).set k "_pending_start" .none } : St).heap 7 "log" = some (.lst l) := by simp [Heap.set, a7]
    have fr : ∀ x j b, ¬(j = 7 ∧ b = "log") → ¬(j = i ∧ b = "[]") → ¬(j = k ∧ (b = "_pending_start" ∨ b = "_root_seen")) → (noted { s with heap := (s.heap.set i "[]" (.lst [])).set k "_pending_start" .none } x).heap j b = s.heap j b := by
      intro x j b h1 h2 h3
      rw [noted_other _ _ j b h1]
      show (if j = k ∧ b = "_pending_start" then _ else if j = i ∧ b = "[]" then _ else s.heap j b) = _
      rw [if_neg fun c => h3 ⟨c.1, .inl c.2⟩, if_neg h2]
    have fr' : ∀ x j b, ¬(j = 7 ∧ b = "log") → ¬(j = i ∧ b = "[]") → ¬(j = k ∧ (b = "_pending_start" ∨ b = "_root_seen")) → ((noted { s with heap := (s.heap.set i "[]" (.lst [])).set k "_pending_start" .none } x).heap.set k "_root_seen" (.bool true)) j b = s.heap j b := by
      intro x j b h1 h2 h3
      show (if j = k ∧ b = "_root_seen" then _ else _) = _
      rw [if_neg fun c => h3 ⟨c.1, .inr c.2⟩]; exact fr x j b h1 h2 h3
    by_cases q : prefQ w.word t = true
    · have q' := (words_iff w t).1 q
      have e : t ≠ [] := by rintro rfl; simp [prefQ] at q
      cases t with
      | nil => exact absurd rfl e
      | cons x t =>
        cases b1 : w.bad "start" [.tup a, .str (x :: t)] <;> vrun [Heap.set, a5, a6, List.isEmpty_nil, List.isEmpty_cons, q, b1, callsOf]
        · exact ⟨fr' _, fun _ => noted_log hl _, fun h => absurd q' h⟩
        · exact ⟨fr _, fun _ => noted_log hl _, fun h => absurd q' h⟩
    · have q' := fun h => q ((words_iff w t).2 h)
      have q := eq_false_of_ne_true q
      cases t with
      | nil =>
        cases b1 : w.bad "start" [.tup a, .none] <;> vrun [Heap.set, a5, a6, List.isEmpty_nil, List.isEmpty_cons, q, b1, callsOf]
        · exact ⟨fr' _, fun h => absurd h q', fun _ => noted_log hl _⟩
        · exact ⟨fr _, fun h => absurd h q', fun _ => noted_log hl _⟩
      | cons x t =>
        cases b1 : w.bad "start" [.tup a, .none] <;> cases b2 : w.bad "write" [.str (escC (x :: t))] <;> vrun [Heap.set, a5, a6, List.isEmpty_nil, List.isEmpty_cons, q, b1, b2, callsOf]
        · refine ⟨fun j b h1 h2 h3 => ?_, fun h => absurd h q', fun _ => ?_⟩
          · rw [noted_other _ _ j b h1]; exact fr' _ j b h1 h2 h3
          · rw [noted_log (l := l ++ [.tup [.str (cs "start"), .tup a, .none]]) (by simp only [Heap.set, String.reduceEq, and_false, if_false]; exact noted_log hl _), List.append_assoc]; rfl
        · refine ⟨fun j b h1 h2 h3 => ?_, fun h => absurd h q', fun _ => ?_⟩
          · rw [noted_other _ _ j b h1]; exact fr' _ j b h1 h2 h3
          · rw [noted_log (l := l ++ [.tup [.str (cs "start"), .tup a, .none]]) (by simp only [Heap.set, String.reduceEq, and_false, if_false]; exact noted_log hl _), List.append_assoc]; rfl
        · exact ⟨fr _, fun h => absurd h q', fun _ => noted_log hl _⟩
        · exact ⟨fr _, fun h => absurd h q', fun _ => noted_log hl _⟩
end PyLean.TextLibs.Rt
