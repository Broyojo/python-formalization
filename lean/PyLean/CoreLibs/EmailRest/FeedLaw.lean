import PyLean.CoreLibs.EmailRest.FoldLaw

/-! `_ValueFormatter.feed` for a charset with an encoding: each encoded word has a line of its own. -/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PyLean.CoreLibs.EmailRest

open PyLean
open PyLean.TextLibs.Sh
open PyLean.TextLibs.Op (over)
open PyLean.CoreLibs.EmailMod
open PyLean.CoreLibs.Cli (raise tryX bind_run pure_run raise_run cs)

/-- The formatter while `feed` runs: `_append_chunk` is the mirrored body on the world of FoldLaw.lean, `newline` is what the mirrored one computes. -/
def feedOut : Out' Fold := { foldOut with
  attr := fun n o s => match n with | "_continuation_ws" => .str s.ws | n => foldOut.attr n o s
  call := fun n a s => match n, a with
    | "_.header_encode_lines(_, _)", _ => (.ok (.obj "words"), s)
    | "_._maxlengths()", _ => (.ok (.obj "maxlengths"), s)
    | "_.pop(_)", [.obj "words", .int 0] => (match s.pend with | [] => (.error (.exc "IndexError" []), s) | x :: r => (.ok x, { s with pend := r }))
    | "_.pop()", [.obj "words"] => (match s.pend.getLast? with | none => (.error (.exc "IndexError" []), s) | some x => (.ok x, { s with pend := s.pend.dropLast }))
    | "_._append_chunk(_, _)", [o, x, y] => let r := appendChunk foldW (s.splits.length + 1) (o, x, y) ⟨s, []⟩; (r.1.map fun _ => .none, r.2.s)
    | "_ + _", [.str a, .str b] => (.ok (.str (a ++ b)), s)
    | n, a => foldOut.call n a s
  isExc := fun c e => match e with | .exc n _ => decide (n = c) | _ => false
  view := fun v s => match v with | .obj "words" => some s.pend | _ => none }
def bytesV : Val → T | .str t => t | _ => []
/-- What `header_encode_lines` gives: None or a word for the first line, and words for the later ones -/
def firstV : Option T → Val | some t => .str t | none => .none
def wordsV (first : Option T) (rest : List T) : List Val := firstV first :: rest.map .str
def firstCur (fws : T) : Option T → List (T × T) | some t => [(fws, t)] | none => []
/-- The line of the first word -/
def firstLines (fws : T) (init : Nat) : Option T → List T | some t => [fws ++ t] | none => if init = 0 then [] else [[]]
/-- A formatter without a line and with an empty current line, to which `feed` gives a text whose charset has an encoding; `header_encode_lines` gives None or a word for the first line, and any words for the later ones. If the first word, after the white space, fits into the first line and is not blank: the first word is the first line, or an empty line stands there for None (none at all if the first line has its full length); then each later word but the last has a line of its own, after the continuation white space; the last, after the same, is the current line. So each line is within the limit if each word is. -/
def FeedOf (f : ∀ {U O : Type}, World U O → Nat → O × O × O × O → M U O Unit) : Prop := ∀ (s : Fold) (fws text : T) (charset : String) (first : Option T) (mids : List T) (last : Option T) (n : Nat),
  s.lines = [] → s.cur = [] → s.pend = wordsV first (mids ++ last.toList) → (last = none → mids = []) → mids.length < n →
  (∀ t, first = some t → ((s.init + (fws ++ t).length : Nat) : Int) ≤ s.maxlen ∧ t.all white = false) →
  ∃ s' i, f feedOut.W n (.obj "self", .str fws, .str text, .obj charset) ⟨s, []⟩ = (.ok (), ⟨s', i⟩) ∧
    (∀ l, last = some l → s'.lines = firstLines fws s.init first ++ mids.map (s.ws ++ ·) ∧ s'.cur = [(s.ws, l)]) ∧
    (last = none → s'.lines = [] ∧ s'.cur = firstCur fws first) ∧
    ((0 ≤ s.maxlen ∧ ∀ t ∈ mids, ((s.ws ++ t).length : Int) ≤ s.maxlen) → ∀ x ∈ s'.lines, (x.length : Int) ≤ s.maxlen)
def FeedLaw : Prop := FeedOf feed

theorem newline_word (s : Fold) (fws t : T) (hw : t.all white = false) (hl : s.lines = []) : ({ s with cur := [(fws, t)] } : Fold).newline = { s with cur := [], init := 0, lines := [fws ++ t] } := by
  have hn : t ≠ [] := by rintro rfl; cases hw
  have h1 : ¬(some (fws, t) = some (([32] : T), ([] : T))) := by intro h; injection h with h; injection h with _ h; exact hn h
  have h2 : (fws ++ t).length ≠ 0 := by rw [List.length_append]; have := List.length_pos_iff.2 hn; omega
  unfold Fold.newline; dsimp only
  rw [List.getLast?_singleton, ite_eq_right h1]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [ite_eq_right (by omega), ite_eq_right (by rw [hl]; simp), hl]; rfl
theorem newline_empty (s : Fold) (hc : s.cur = []) (hl : s.lines = []) : s.newline = { s with cur := [], init := 0, lines := if s.init = 0 then [] else [[]] } := by
  unfold Fold.newline; rw [hc, hl]; simp
/-- `feed` after the first word -/
def feedRest (W : World (Store Fold) Val) (n : Nat) (self l : Val) : LM Fold Unit := do
  match ← tryX (do return some (← W.call "_.pop()" [l])) (on W "IndexError" fun _ => return none) with
  | none => return ()
  | some last =>
    do_ W "_.newline()" [self]
    let c ← cur W self
    do_ W "_.push(_, _)" [c, ← W.attr "_continuation_ws" self, last]
    over W n l () fun _ line => do
      let lines ← W.attr "_lines" self
      do_ W "_.append(_)" [lines, ← add W (← W.attr "_continuation_ws" self) line]
theorem feedRest_none (n : Nat) (s : Fold) (h : s.pend = []) : feedRest feedOut.W n (.obj "self") (.obj "words") ⟨s, []⟩ = (.ok (), ⟨s, []⟩) := by
  obtain ⟨a, b, c, d, e, f, g⟩ := s; subst h; rfl
theorem foldl_lines (w : T) : ∀ (l : List T) (s : Fold), s.ws = w → (l.map Val.str).foldl (fun (b : Unit × Fold) x => ((), { b.2 with lines := b.2.lines ++ [b.2.ws ++ bytesV x] })) ((), s) = ((), { s with lines := s.lines ++ l.map (w ++ ·) })
  | [], s, _ => by simp
  | x :: r, s, h => by
    have := foldl_lines w r { s with lines := s.lines ++ [s.ws ++ x] } h
    rw [List.map_cons, List.foldl_cons]
    refine Eq.trans this ?_
    rw [h]; simp
theorem feedRest_run (n : Nat) (s : Fold) (mids : List T) (l : T) (h : s.pend = (mids ++ [l]).map .str) (hc : s.newline.cur = []) (hn : mids.length < n) :
    ∃ i, feedRest feedOut.W n (.obj "self") (.obj "words") ⟨s, []⟩ = (.ok (), ⟨{ s.newline with pend := mids.map .str, cur := [(s.ws, l)], lines := s.newline.lines ++ mids.map (s.ws ++ ·) }, i⟩) := by
  have hg : s.pend.getLast? = some (.str l) := by rw [h]; simp
  have hd : s.pend.dropLast = mids.map .str := by rw [h]; simp
  have p1 : feedOut.W.call "_.pop()" [.obj "words"] ⟨s, []⟩ = (.ok (.str l), ⟨{ s with pend := mids.map .str }, []⟩) := by
    show ((match s.pend.getLast? with | none => ((.error (.exc "IndexError" []) : Except Val Val), s) | some x => (.ok x, { s with pend := s.pend.dropLast })).1, Store.mk (match s.pend.getLast? with | none => ((.error (.exc "IndexError" []) : Except Val Val), s) | some x => (.ok x, { s with pend := s.pend.dropLast })).2 []) = _
    rw [hg, hd]
  have p2 : (tryX (do return some (← feedOut.W.call "_.pop()" [.obj "words"])) (on feedOut.W "IndexError" fun _ => return none) : LM Fold (Option Val)) ⟨s, []⟩ = (.ok (some (.str l)), ⟨{ s with pend := mids.map .str }, []⟩) := by
    unfold tryX; rw [bind_run, p1]; rfl
  let s2 : Fold := { s.newline with pend := mids.map .str, cur := [(s.ws, l)] }
  have hs2 : ({ s.newline with pend := mids.map .str, cur := s.newline.cur ++ [(s.ws, l)] } : Fold) = s2 := by rw [hc]; rfl
  unfold feedRest
  rw [bind_ok p2]; dsimp only
  rw [bind_ok (show do_ feedOut.W "_.newline()" [.obj "self"] ⟨{ s with pend := mids.map .str }, []⟩ = (.ok (), ⟨{ s.newline with pend := mids.map .str }, []⟩) from rfl),
    bind_ok (show cur feedOut.W (.obj "self") ⟨{ s.newline with pend := mids.map .str }, []⟩ = (.ok (.obj "_current_line"), _) from rfl),
    bind_ok (show feedOut.W.attr "_continuation_ws" (.obj "self") ⟨{ s.newline with pend := mids.map .str }, []⟩ = (.ok (.str s.ws), ⟨{ s.newline with pend := mids.map .str }, []⟩) from rfl),
    bind_ok (show do_ feedOut.W "_.push(_, _)" [.obj "_current_line", .str s.ws, .str l] ⟨{ s.newline with pend := mids.map .str }, []⟩ = (.ok (), ⟨s2, []⟩) from hs2 ▸ rfl)]
  have loop := over_inv feedOut (fun p : Unit × Fold => p.2.ws = s.ws) (n := n) (o := .obj "words") (l := mids.map .str) (body := fun _ line => do
      let lines ← feedOut.W.attr "_lines" (.obj "self")
      do_ feedOut.W "_.append(_)" [lines, ← add feedOut.W (← feedOut.W.attr "_continuation_ws" (.obj "self")) line])
    (f := fun b x => ((), { b.2 with lines := b.2.lines ++ [b.2.ws ++ bytesV x] })) (by
      intro b x s i hx hP
      obtain ⟨t, -, rfl⟩ := List.mem_map.1 hx
      exact ⟨rfl, hP⟩) (by simpa using hn) (s := s2) (b := []) (iter_view feedOut [] rfl (by simp)) () rfl
  rw [foldl_lines s.ws mids s2 rfl] at loop
  exact ⟨_, loop⟩
theorem feedLaw_proven : FeedLaw := by
  intro s fws text charset first mids last n hl hc hp hlast hn hf
  -- the state after the first word
  have key : ∃ s1 : Fold, feed feedOut.W n (.obj "self", .str fws, .str text, .obj charset) ⟨s, []⟩ = feedRest feedOut.W n (.obj "self") (.obj "words") ⟨s1, []⟩ ∧ s1 = { s with pend := (mids ++ last.toList).map .str, cur := firstCur fws first } := by
    refine ⟨_, ?_, rfl⟩
    have p1 : (tryX (do return some (← feedOut.W.call "_.pop(_)" [.obj "words", feedOut.W.int 0])) (on feedOut.W "IndexError" fun _ => return none) : LM Fold (Option Val)) ⟨s, []⟩ = (.ok (some (firstV first)), ⟨{ s with pend := (mids ++ last.toList).map .str }, []⟩) := by
      obtain ⟨a, b, c, d, e, f, g⟩ := s; dsimp only at hp; subst hp; rfl
    unfold feed; dsimp only
    rw [bind_ok (show feedOut.W.attr "header_encoding" (.obj charset) ⟨s, []⟩ = (.ok (.obj "header_encoding"), ⟨s, []⟩) from rfl), ite_eq_right (show ¬(feedOut.W.isNone (.obj "header_encoding") = true) from fun h => by cases h),
      bind_ok (show feedOut.W.call "_._maxlengths()" [.obj "self"] ⟨s, []⟩ = (.ok (.obj "maxlengths"), ⟨s, []⟩) from rfl), bind_ok (show feedOut.W.call "_.header_encode_lines(_, _)" [.obj charset, .str text, .obj "maxlengths"] ⟨s, []⟩ = (.ok (.obj "words"), ⟨s, []⟩) from rfl),
      bind_ok p1]
    cases first with
    | none =>
      have : ({ s with pend := (mids ++ last.toList).map .str, cur := firstCur fws none } : Fold) = { s with pend := (mids ++ last.toList).map .str } := by show Fold.mk .. = Fold.mk ..; rw [hc]; rfl
      rw [this]; dsimp only [firstV]; rw [ite_eq_right (show ¬(feedOut.W.isNone Val.none = false) from fun h => by cases h)]
      unfold feedRest
      exact congrFun (congrArg (fun k : Option Val → LM Fold Unit => (tryX (do return some (← feedOut.W.call "_.pop()" [.obj "words"])) (on feedOut.W "IndexError" fun _ => return none) : LM Fold (Option Val)) >>= k) (funext fun o => by cases o <;> rfl)) _
    | some t =>
      have hfit := append_fits { s with pend := (mids ++ last.toList).map .str } fws t (s.splits.length + 1) (by
        have := (hf t rfl).1; rw [show ({ s with pend := (mids ++ last.toList).map Val.str } : Fold).text = [] by unfold Fold.text; rw [hc]; rfl]; simpa using this)
      have p2 : do_ feedOut.W "_._append_chunk(_, _)" [.obj "self", .str fws, .str t] ⟨{ s with pend := (mids ++ last.toList).map .str }, []⟩ = (.ok (), ⟨{ s with pend := (mids ++ last.toList).map .str, cur := [(fws, t)] }, []⟩) := by
        have h2 : ({ s with pend := (mids ++ last.toList).map .str, cur := s.cur ++ [(fws, t)] } : Fold) = { s with pend := (mids ++ last.toList).map .str, cur := [(fws, t)] } := by rw [hc]; rfl
        have p2' : feedOut.W.call "_._append_chunk(_, _)" [.obj "self", .str fws, .str t] ⟨{ s with pend := (mids ++ last.toList).map .str }, []⟩ = (.ok .none, ⟨{ s with pend := (mids ++ last.toList).map .str, cur := s.cur ++ [(fws, t)] }, []⟩) := by
          have := congrArg (fun r : Except Val Unit × Store Fold => ((r.1.map fun _ => Val.none : Except Val Val), Store.mk r.2.s [])) hfit
          exact this
        rw [← h2]
        unfold do_; rw [bind_run, p2']; rfl
      dsimp only [firstV]
      rw [ite_eq_left (show feedOut.W.isNone (.str t) = false from rfl), bind_ok p2]
      unfold feedRest
      exact congrFun (congrArg (fun k : Option Val → LM Fold Unit => (tryX (do return some (← feedOut.W.call "_.pop()" [.obj "words"])) (on feedOut.W "IndexError" fun _ => return none) : LM Fold (Option Val)) >>= k) (funext fun o => by cases o <;> rfl)) _
  obtain ⟨s1, e, hs1⟩ := key
  dsimp only
  rw [e]
  cases last with
  | none =>
    have hm := hlast rfl; subst hm
    refine ⟨s1, [], feedRest_none n s1 (by rw [hs1]; rfl), fun l h => (by cases h), fun _ => ⟨by rw [hs1]; exact hl, by rw [hs1]⟩, fun _ x hx => ?_⟩
    rw [hs1] at hx; dsimp only at hx; rw [hl] at hx; cases hx
  | some l =>
    have hnl : s1.newline.lines = firstLines fws s.init first ∧ s1.newline.cur = [] := by
      cases first with
      | none => rw [newline_empty s1 (by rw [hs1]; rfl) (by rw [hs1]; exact hl), hs1]; exact ⟨rfl, rfl⟩
      | some t =>
        have := newline_word { s with pend := (mids ++ [l]).map .str } fws t (hf t rfl).2 hl
        have h3 := hs1.trans (show _ = ({ s with pend := (mids ++ [l]).map .str, cur := [(fws, t)] } : Fold) from rfl)
        rw [h3]; exact ⟨congrArg Fold.lines this, congrArg Fold.cur this⟩
    obtain ⟨i, hr⟩ := feedRest_run n s1 mids l (by rw [hs1]; rfl) hnl.2 hn
    have hws : s1.ws = s.ws := by rw [hs1]
    refine ⟨_, i, hr, fun l' h => ?_, fun h => (by cases h), ?_⟩
    · injection h with h; subst h; dsimp only; rw [hnl.1, hws]; exact ⟨rfl, rfl⟩
    · rintro ⟨h0, hm⟩ x hx
      dsimp only at hx; rw [hnl.1, hws] at hx
      rcases List.mem_append.1 hx with hx | hx
      · cases first with
        | none =>
          have hx : x ∈ (if s.init = 0 then ([] : List T) else [[]]) := hx
          split at hx
          · cases hx
          · simp at hx; subst hx; simpa using h0
        | some t => simp only [firstLines, List.mem_singleton] at hx; subst hx; have := (hf t rfl).1; omega
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx; exact hm t ht
/-- The law is false for a function that puts the last word before the ones between. -/
theorem feLast_law_wrong : ¬FeedOf @feLast := by
  intro h
  obtain ⟨s', i, e, hl, -⟩ := h ⟨[], [], 0, 9, [], [32], [.str [65], .str [66], .str [67]]⟩ [] [] "c" (some [65]) [[66]] (some [67]) 5 rfl rfl rfl (by intro h; cases h) (by decide) (by intro t ht; cases ht; decide)
  have e' : (feLast feedOut.W 5 (.obj "self", .str [], .str [], .obj "c") ⟨⟨[], [], 0, 9, [], [32], [.str [65], .str [66], .str [67]]⟩, []⟩).2.s.cur ≠ [([32], [67])] := by decide +kernel
  rw [e] at e'; exact e' (hl _ rfl).2
end PyLean.CoreLibs.EmailRest
