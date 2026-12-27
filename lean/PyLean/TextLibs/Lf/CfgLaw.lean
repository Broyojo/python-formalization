import PyLean.TextLibs.Lh.QueueLaw
import PyLean.TextLibs.Lf.File

/-! A `cfg://` path gives what indexing the configuration gives, step by step. -/

set_option linter.unusedSimpArgs false

namespace PyLean.TextLibs.Lf

open PyLean
open PyLean.TextLibs.Sh
open PyLean.TextLibs.Lh (tryX_ok ite_run)
open PyLean.CoreLibs.Cli (raise tryX cs bind_run pure_run raise_run)

theorem tryX_pass {U O α : Type} {m : M U O α} {g : O → Option (M U O α)} {s s' : U} {e : O} (h : m s = (.error e, s')) (h' : g e = none) : tryX m g s = (.error e, s') := by unfold tryX; rw [h]; dsimp only; rw [h']
theorem tryX_to {U O α : Type} {m k : M U O α} {g : O → Option (M U O α)} {s s' : U} {e : O} (h : m s = (.error e, s')) (h' : g e = some k) : tryX m g s = k s' := by unfold tryX; rw [h]; dsimp only; rw [h']

/-- A key of a dict -/
inductive Key where
  | int (i : Int) | str (t : T)
  deriving DecidableEq
/-- A configuration: dicts and lists (a tuple is indexed as a list) in each other, texts, and other values, which cannot be indexed -/
inductive J where
  | other (n : Nat) | text (t : T) | list (l : List J) | dict (l : List (Key × J))
/-- `l[i]`, also from the end for a negative `i` -/
def nth {α : Type} (l : List α) (i : Int) : Except String α := match (if 0 ≤ i then l[i.toNat]? else if 0 ≤ i + l.length then l[(i + l.length).toNat]? else none) with | some x => .ok x | none => .error "IndexError"
/-- What Python gives for `d[k]`, or the class of its exception. (True, False and 1.0 are left out as keys.) -/
def J.at : J → Key → Except String J
  | .dict l, k => match l.find? (fun p => decide (p.1 = k)) with | some p => .ok p.2 | none => .error "KeyError"
  | .list l, .int i => nth l i
  | .text t, .int i => (nth t i).map fun c => .text [c]
  | _, _ => .error "TypeError"
/-- What the patterns of the source know of characters: `\w`, `\s`, whether a text is one of digits (`^\d+$`), and what `int` gives for such a text (a ValueError if it is too long) -/
structure Chars where
  word : Nat → Bool
  space : Nat → Bool
  digits : T → Bool
  int : T → Option Int
  word_space : ∀ c, word c = true → space c = false
  marks : ∀ c ∈ ([46, 91, 93] : List Nat), word c = false ∧ space c = false
/-- One step of a path: `.word`, with spaces allowed after the dot and after the word, or `[text]` with spaces after it -/
inductive Seg where
  | dot (a w b : T) | br (t b : T)
def Seg.ok (C : Chars) : Seg → Prop
  | .dot a w b => a.all C.space = true ∧ w ≠ [] ∧ w.all C.word = true ∧ b.all C.space = true
  | .br t b => (∀ c ∈ t, c ≠ 91 ∧ c ≠ 93) ∧ b.all C.space = true
def Seg.show : Seg → T
  | .dot a w b => 46 :: (a ++ (w ++ b))
  | .br t b => 91 :: (t ++ 93 :: b)
def render : List Seg → T
  | [] => []
  | g :: l => g.show ++ render l
/-- `.word` is the item with that text as its key; `[text]` the one with the int if the text is a number, else with the text. -/
def J.step (C : Chars) (d : J) : Seg → Except String J
  | .dot _ w _ => d.at (.str w)
  | .br t _ => if C.digits t = true then (match C.int t with | some i => d.at (.int i) | none => .error "ValueError") else d.at (.str t)
def J.walk (f : J → Seg → Except String J) : J → List Seg → Except String J
  | d, [] => .ok d
  | d, g :: l => match f d g with | .ok d => J.walk f d l | .error e => .error e

/-- The objects: a config, a text, an int, None, one of the four patterns, a match with its group and its end, the groups, the configurator, an exception of a class -/
inductive Y where
  | j (d : J) | str (t : T) | int (i : Int) | none | pat (n : Nat) | m (g : T) (e : Nat) | gs (g : T) | self | exc (c : String)
def bad {α : Type} : M Unit Y α := raise (.exc "odd")
def ofE {α : Type} (f : α → Y) : Except String α → M Unit Y Y | .ok a => pure (f a) | .error c => raise (.exc c)
/-- `\s*(\w+)\s*` at the start of a text after `k` characters: the word, and where the match ends -/
def Chars.wordAt (C : Chars) (k : Nat) (t : T) : Y :=
  let a := t.dropWhile C.space
  let w := a.takeWhile C.word
  if w = [] then .none else .m w (k + (t.length - ((a.dropWhile C.word).dropWhile C.space).length))
/-- The four patterns, Lib/logging/config.py:375-378 -/
def Chars.match (C : Chars) : Nat → T → Y
  | 0, t => C.wordAt 0 t
  | 1, 46 :: t => C.wordAt 1 t
  | 2, 91 :: t =>
    let g := t.takeWhile fun c => c != 91 && c != 93
    match t.dropWhile fun c => c != 91 && c != 93 with
    | 93 :: r => .m g (1 + (t.length - (r.dropWhile C.space).length))
    | _ => .none
  | 3, t => if C.digits t = true then .m t t.length else .none
  | _, _ => .none
def cfgW (C : Chars) (c : J) : World Unit Y where
  none := .none
  bool _ := .none
  int := .int
  str := .str
  tup _ := .none
  lst _ := .none
  glob _ := .none
  clo _ _ := .none
  exc c _ := .exc c
  isNone v := match v with | .none => true | _ => false
  isNone_none := rfl
  same _ _ := false
  isExc c e := match e with | .exc d => c == d | _ => false
  attr n o := match n, o with
    | "WORD_PATTERN", .self => pure (.pat 0)
    | "DOT_PATTERN", .self => pure (.pat 1)
    | "INDEX_PATTERN", .self => pure (.pat 2)
    | "DIGIT_PATTERN", .self => pure (.pat 3)
    | "config", .self => pure (.j c)
    | _, _ => bad
  setattr _ _ _ := bad
  call n a := match n, a with
    | "_.match(_)", [.pat k, .str t] => pure (C.match k t)
    | "_.groups()", [.m g _] => pure (.gs g)
    | "_.end()", [.m _ e] => pure (.int e)
    | "_[_]", [.gs g, .int 0] => pure (.str g)
    | "_[_]", [.j d, .str t] => ofE .j (d.at (.str t))
    | "_[_]", [.j d, .int i] => ofE .j (d.at (.int i))
    | "_[_:]", [.str t, .int e] => pure (.str (t.drop e.toNat))
    | "int(_)", [.str t] => match C.int t with | some i => pure (.int i) | none => raise (.exc "ValueError")
    | "_ % _", [_, _] => pure .none
    | _, _ => bad
  num _ _ := bad
  test _ _ := bad
  callKw _ _ _ := bad
  truth v := match v with
    | .none => pure false
    | .str t => pure (decide (t ≠ []))
    | _ => pure true
  text _ := bad
  repr _ := pure []
  items _ := bad
  pair _ := bad
  triple _ := bad
  next _ := bad
  out := .exc "out"

section
variable (C : Chars) (c : J)
/-- The text does not go on with a character of this kind. -/
def Stop (p : Nat → Bool) (r : T) : Prop := ∀ x l, r = x :: l → p x = false
theorem span {p : Nat → Bool} : ∀ (a r : T), a.all p = true → Stop p r → (a ++ r).takeWhile p = a ∧ (a ++ r).dropWhile p = r
  | [], r, _, h => by
    cases r with
    | nil => exact ⟨rfl, rfl⟩
    | cons x l => have := h x l rfl; simp [this]
  | x :: a, r, h, h' => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    have := span a r h.2 h'
    simp [h.1, this]
theorem stop_render (p : Nat → Bool) (h1 : p 46 = false) (h2 : p 91 = false) : ∀ l, Stop p (render l)
  | [] => fun x l h => by cases h
  | .dot .. :: _ => fun x l h => by simp only [render, Seg.show, List.cons_append, List.cons.injEq] at h; rw [← h.1]; exact h1
  | .br .. :: _ => fun x l h => by simp only [render, Seg.show, List.cons_append, List.cons.injEq] at h; rw [← h.1]; exact h2
theorem wordAt_run (k : Nat) (a w b r : T) (ha : a.all C.space = true) (hw : w ≠ []) (hw' : w.all C.word = true) (hb : b.all C.space = true) (h1 : Stop C.word r) (h2 : Stop C.space r) :
    C.wordAt k (a ++ (w ++ (b ++ r))) = .m w (k + (a.length + w.length + b.length)) := by
  have hs : Stop C.space (w ++ (b ++ r)) := by
    intro x l h
    cases w with
    | nil => exact absurd rfl hw
    | cons y w => simp only [List.cons_append, List.cons.injEq] at h; simp only [List.all_cons, Bool.and_eq_true] at hw'; rw [← h.1]; exact C.word_space y hw'.1
  have hs' : Stop C.word (b ++ r) := by
    intro x l h
    cases b with
    | nil => exact h1 x l h
    | cons y b =>
      simp only [List.cons_append, List.cons.injEq] at h; simp only [List.all_cons, Bool.and_eq_true] at hb
      rw [← h.1]; cases e : C.word y with | false => rfl | true => rw [C.word_space y e] at hb; exact absurd hb.1 (by simp)
  unfold Chars.wordAt
  simp only [(span a _ ha hs).2, (span w _ hw' hs').1, (span w _ hw' hs').2, (span b r hb h2).2, hw, ite_false, List.length_append]
  congr 2; omega
/-- What `d[i]` for the text in the brackets does -/
theorem bracket_run (d : J) (t b : T) (e : Nat) : bracket (cfgW C c) .self (.j d) (.m t e) () = ofE .j (d.step C (.br t b)) () := by
  have dp : (cfgW C c).attr "DIGIT_PATTERN" .self () = (.ok (.pat 3), ()) := rfl
  have gr : (cfgW C c).call "_.groups()" [.m t e] () = (.ok (.gs t), ()) := rfl
  have g0 : (cfgW C c).call "_[_]" [.gs t, (cfgW C c).int 0] () = (.ok (.str t), ()) := rfl
  have ma : (cfgW C c).call "_.match(_)" [.pat 3, .str t] () = (.ok (if C.digits t = true then .m t t.length else .none), ()) := rfl
  have it : (cfgW C c).call "_[_]" [.j d, .str t] () = ofE .j (d.at (.str t)) () := rfl
  have nn : (cfgW C c).call "int(_)" [.str t] () = (match C.int t with | some i => (.ok (.int i), ()) | none => (.error (.exc "ValueError"), ())) := by
    show (match C.int t with | some i => (pure (Y.int i) : M Unit Y Y) | none => raise (.exc "ValueError")) () = _
    cases C.int t <;> rfl
  unfold bracket group idx asks J.step
  simp only [bind_run, gr, g0, dp, ma]
  by_cases h : C.digits t = true
  · have tr : (cfgW C c).truth (.m t t.length) () = (.ok true, ()) := rfl
    simp only [h, ite_true, tr, ite_run, Bool.true_eq_false, ite_false]
    cases hi : C.int t with
    | none =>
      have m1 : (do (cfgW C c).call "_[_]" [.j d, ← (cfgW C c).call "int(_)" [.str t]] : M Unit Y Y) () = (.error (.exc "ValueError"), ()) := by rw [bind_run, nn, hi]
      exact tryX_pass m1 rfl
    | some i =>
      have m1 : (do (cfgW C c).call "_[_]" [.j d, ← (cfgW C c).call "int(_)" [.str t]] : M Unit Y Y) () = ofE .j (d.at (.int i)) () := by rw [bind_run, nn, hi]; rfl
      show _ = ofE .j (d.at (.int i)) ()
      cases hd : d.at (.int i) with
      | ok v => rw [hd] at m1; exact tryX_ok m1
      | error x =>
        rw [hd] at m1
        by_cases hx : x = "TypeError"
        · subst hx
          refine (tryX_to m1 (k := (cfgW C c).call "_[_]" [.j d, .str t]) rfl).trans ?_
          rw [it]
          have : d.at (.str t) = .error "TypeError" := by
            cases d with
            | other n => rfl
            | text t => rfl
            | list l => rfl
            | dict l => simp only [J.at] at hd; split at hd <;> simp at hd
          rw [this]
        · refine (tryX_pass m1 ?_).trans rfl
          show (if ("TypeError" == x) = true then _ else none) = none
          rw [if_neg (by simpa using fun h => hx h.symm)]
  · have tr : (cfgW C c).truth .none () = (.ok false, ()) := rfl
    simp only [h, ite_false, tr, ite_run, ite_true, it]; rfl
/-- One pass of the loop: the step is taken, and the text after it is left. -/
theorem seg_run (v : T) (d : J) (g : Seg) (r : T) (hg : g.ok C) (h1 : Stop C.word r) (h2 : Stop C.space r) : cfgPass (cfgW C c) .self (.str v) (.j d, .str (g.show ++ r)) () =
    (match d.step C g with | .ok d => (.ok (.inl (.j d, .str r)), ()) | .error e => (.error (.exc e), ())) := by
  have tr (t : T) : (cfgW C c).truth (.str t) () = (.ok (decide (t ≠ [])), ()) := rfl
  have tm (g : T) (e : Nat) : (cfgW C c).truth (.m g e) () = (.ok true, ()) := rfl
  have tn : (cfgW C c).truth .none () = (.ok false, ()) := rfl
  have dp : (cfgW C c).attr "DOT_PATTERN" .self () = (.ok (.pat 1), ()) := rfl
  have ip : (cfgW C c).attr "INDEX_PATTERN" .self () = (.ok (.pat 2), ()) := rfl
  have ma (k : Nat) (t : T) : (cfgW C c).call "_.match(_)" [.pat k, .str t] () = (.ok (C.match k t), ()) := rfl
  have gr (t : T) (e : Nat) : (cfgW C c).call "_.groups()" [.m t e] () = (.ok (.gs t), ()) := rfl
  have g0 (t : T) : (cfgW C c).call "_[_]" [.gs t, (cfgW C c).int 0] () = (.ok (.str t), ()) := rfl
  have it (t : T) : (cfgW C c).call "_[_]" [.j d, .str t] () = ofE .j (d.at (.str t)) () := rfl
  have en (t : T) (e : Nat) : (cfgW C c).call "_.end()" [.m t e] () = (.ok (.int e), ()) := rfl
  have dr (t : T) (e : Nat) : (cfgW C c).call "_[_:]" [.str t, .int e] () = (.ok (.str (t.drop e)), ()) := rfl
  have ex (e : String) : ofE Y.j (.error e) () = (.error (.exc e), ()) := rfl
  have ok (d : J) : ofE Y.j (.ok d) () = (.ok (.j d), ()) := rfl
  unfold cfgPass
  cases g with
  | dot a w b =>
    obtain ⟨ha, hw, hw', hb⟩ := hg
    have e : Seg.show (.dot a w b) ++ r = 46 :: (a ++ (w ++ (b ++ r))) := by simp [Seg.show]
    have m : C.match 1 (46 :: (a ++ (w ++ (b ++ r)))) = .m w (1 + (a.length + w.length + b.length)) := wordAt_run C 1 a w b r ha hw hw' hb h1 h2
    have l : (46 :: (a ++ (w ++ (b ++ r)))).drop (1 + (a.length + w.length + b.length)) = r := by
      have : 46 :: (a ++ (w ++ (b ++ r))) = (46 :: (a ++ (w ++ b))) ++ r := by simp
      rw [this]; exact List.drop_left' (by simp; omega)
    rw [e]
    simp only [bind_run, tr, ne_eq, reduceCtorEq, not_false_eq_true, decide_true, Bool.true_eq_false, ite_false, ite_run, dp, ma, m, tm, ite_true, group, idx, gr, g0, it, J.step]
    cases d.at (.str w) with
    | error e => simp only [ex]
    | ok d => simp only [ok, pure_run, tm, ite_true, ite_run, after_, bind_run, en, dr, l]
  | br t b =>
    obtain ⟨ht, hb⟩ := hg
    have e : Seg.show (.br t b) ++ r = 91 :: (t ++ (93 :: (b ++ r))) := by simp [Seg.show]
    have hp : t.all (fun c => c != 91 && c != 93) = true := by
      rw [List.all_eq_true]; intro x hx; have := ht x hx; simp [this.1, this.2]
    have hs : Stop (fun c => c != 91 && c != 93) (93 :: (b ++ r)) := by intro x l h; rw [← (List.cons.inj h).1]; rfl
    have m1 : C.match 1 (91 :: (t ++ (93 :: (b ++ r)))) = .none := rfl
    have m : C.match 2 (91 :: (t ++ (93 :: (b ++ r)))) = .m t (1 + (t.length + 1 + b.length)) := by
      show (match (t ++ (93 :: (b ++ r))).dropWhile (fun c => c != 91 && c != 93) with
        | 93 :: q => Y.m ((t ++ (93 :: (b ++ r))).takeWhile fun c => c != 91 && c != 93) (1 + ((t ++ (93 :: (b ++ r))).length - (q.dropWhile C.space).length))
        | _ => Y.none) = _
      rw [(span t _ hp hs).1, (span t _ hp hs).2]
      show Y.m t (1 + ((t ++ (93 :: (b ++ r))).length - ((b ++ r).dropWhile C.space).length)) = _
      rw [(span b r hb h2).2]; congr 2; simp only [List.length_append, List.length_cons]; omega
    have l : (91 :: (t ++ (93 :: (b ++ r)))).drop (1 + (t.length + 1 + b.length)) = r := by
      have : 91 :: (t ++ (93 :: (b ++ r))) = (91 :: (t ++ 93 :: b)) ++ r := by simp
      rw [this]; exact List.drop_left' (by simp; omega)
    rw [e]
    simp only [bind_run, tr, ne_eq, reduceCtorEq, not_false_eq_true, decide_true, Bool.true_eq_false, ite_false, ite_run, dp, ip, ma, m1, m, tm, tn, ite_true, Bool.false_eq_true, bracket_run C c d t b]
    cases d.step C (.br t b) with
    | error e => simp only [ex]
    | ok d => simp only [ok, pure_run, tm, ite_true, ite_run, after_, bind_run, en, dr, l]
theorem loop_run (v : T) : ∀ (l : List Seg) (n : Nat) (d : J), l.length < n → (∀ g ∈ l, g.ok C) → whileX (cfgW C c) (cfgPass (cfgW C c) .self (.str v)) n (.j d, .str (render l)) () = ofE .j (J.walk (J.step C) d l) ()
  | [], n, d, h, _ => by
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by simp at h; omega⟩
    have : cfgPass (cfgW C c) .self (.str v) (.j d, .str []) () = (.ok (.inr (.j d)), ()) := rfl
    unfold whileX; simp only [render, bind_run, this, pure_run]; rfl
  | g :: l, n, d, h, hl => by
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by simp at h; omega⟩
    have := seg_run C c v d g (render l) (hl g (by simp)) (stop_render _ (C.marks 46 (by simp)).1 (C.marks 91 (by simp)).1 l) (stop_render _ (C.marks 46 (by simp)).2 (C.marks 91 (by simp)).2 l)
    unfold whileX; simp only [render, bind_run, this, J.walk]
    cases d.step C g with
    | error e => rfl
    | ok d => exact loop_run v l n d (by simp at h; omega) fun g hg => hl g (by simp [hg])
end
/-- For each configuration of dicts, lists, texts and other values, and each path that is written as `  word  ` and then steps `.word` and `[text]` (with spaces where the patterns allow them): `cfg_convert` gives exactly what indexing gives, `config[word]`, then for each step the item by the word, by the int if the text in the brackets is a number, or by the text;
or the exception of the first indexing that fails. -/
def PathLaw : Prop := ∀ (C : Chars) (c : J) (a w b : T) (l : List Seg) (n : Nat), a.all C.space = true → w ≠ [] → w.all C.word = true → b.all C.space = true → (∀ g ∈ l, g.ok C) → l.length < n →
  cfgConvert (cfgW C c) n (.self, .str (a ++ (w ++ (b ++ render l)))) () = ofE .j (match c.at (.str w) with | .ok d => J.walk (J.step C) d l | .error e => .error e) ()
theorem pathLaw_proven : PathLaw := fun C c a w b l n ha hw hw' hb hl hn => by
  have m := wordAt_run C 0 a w b (render l) ha hw hw' hb (stop_render _ (C.marks 46 (by simp)).1 (C.marks 91 (by simp)).1 l) (stop_render _ (C.marks 46 (by simp)).2 (C.marks 91 (by simp)).2 l)
  have wp : (cfgW C c).attr "WORD_PATTERN" .self () = (.ok (.pat 0), ()) := rfl
  have co : (cfgW C c).attr "config" .self () = (.ok (.j c), ()) := rfl
  have ma (t : T) : (cfgW C c).call "_.match(_)" [.pat 0, .str t] () = (.ok (C.wordAt 0 t), ()) := rfl
  have nn (g : T) (e : Nat) : (cfgW C c).isNone (.m g e) = false := rfl
  have gr (t : T) (e : Nat) : (cfgW C c).call "_.groups()" [.m t e] () = (.ok (.gs t), ()) := rfl
  have g0 (t : T) : (cfgW C c).call "_[_]" [.gs t, (cfgW C c).int 0] () = (.ok (.str t), ()) := rfl
  have it (t : T) : (cfgW C c).call "_[_]" [.j c, .str t] () = ofE .j (c.at (.str t)) () := rfl
  have en (t : T) (e : Nat) : (cfgW C c).call "_.end()" [.m t e] () = (.ok (.int e), ()) := rfl
  have dr (t : T) (e : Nat) : (cfgW C c).call "_[_:]" [.str t, .int e] () = (.ok (.str (t.drop e)), ()) := rfl
  have ld : (a ++ (w ++ (b ++ render l))).drop (0 + (a.length + w.length + b.length)) = render l := by
    have : a ++ (w ++ (b ++ render l)) = (a ++ (w ++ b)) ++ render l := by simp
    rw [this]; exact List.drop_left' (by simp; omega)
  unfold cfgConvert
  simp only [bind_run, wp, ma, m, nn, Bool.false_eq_true, ite_false, ite_run, after_, en, dr, ld, co, group, idx, gr, g0, it]
  cases c.at (.str w) with
  | error e => rfl
  | ok d => exact loop_run C c _ l n d hn hl
/-- What the documentation says of a number in brackets: the item by the int, and if that fails the item by the text -/
def J.stepDoc (C : Chars) (d : J) : Seg → Except String J
  | .dot _ w _ => d.at (.str w)
  | .br t _ => if C.digits t = true then (match C.int t with
      | some i => match d.at (.int i) with | .ok v => .ok v | .error _ => d.at (.str t)
      | none => d.at (.str t)) else d.at (.str t)
/-- The same law with the steps as the documentation describes them -/
def PathLawDoc : Prop := ∀ (C : Chars) (c : J) (a w b : T) (l : List Seg) (n : Nat), a.all C.space = true → w ≠ [] → w.all C.word = true → b.all C.space = true → (∀ g ∈ l, g.ok C) → l.length < n →
  cfgConvert (cfgW C c) n (.self, .str (a ++ (w ++ (b ++ render l)))) () = ofE .j (match c.at (.str w) with | .ok d => J.walk (J.stepDoc C) d l | .error e => .error e) ()
/-- The characters of ASCII -/
def ascii : Chars where
  word c := decide (48 ≤ c ∧ c ≤ 57 ∨ 65 ≤ c ∧ c ≤ 90 ∨ c = 95 ∨ 97 ≤ c ∧ c ≤ 122)
  space c := decide (9 ≤ c ∧ c ≤ 13 ∨ 28 ≤ c ∧ c ≤ 32)
  digits t := t ≠ [] && t.all fun c => decide (48 ≤ c ∧ c ≤ 57)
  int t := some (t.foldl (fun (n : Int) (c : Nat) => n * 10 + ((c : Int) - 48)) 0)
  word_space c h := by simp only [decide_eq_true_eq] at h; simp only [decide_eq_false_iff_not]; omega
  marks c h := by simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl <;> decide
/-- `cfg://a[1]` for `{"a": {"1": x}}` is a KeyError; the item by the text is there, and is not looked for. -/
theorem pathLawDoc_refuted : ¬PathLawDoc := fun H => by
  have := H ascii (.dict [(.str [97], .dict [(.str [49], .other 7)])]) [] [97] [] [.br [49] []] 5 (by decide) (by decide) (by decide) (by decide) (by simp [Seg.ok]) (by decide)
  rw [pathLaw_proven ascii _ [] [97] [] [.br [49] []] 5 (by decide) (by decide) (by decide) (by decide) (by simp [Seg.ok]) (by decide)] at this
  exact absurd (congrArg (fun r => match r.1 with | .error (.exc _) => true | _ => false) this) (by decide)
end PyLean.TextLibs.Lf
