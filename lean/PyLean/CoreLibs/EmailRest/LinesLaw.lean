import PyLean.CoreLibs.EmailRest.CharsetWrongDefs
import PyLean.CoreLibs.EmailRest.LawLoops

/-! `Charset.header_encode_lines`: the lines put together are the text, and they are within their limits where that is possible. -/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PyLean.CoreLibs.EmailRest

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.EmailMod
open PyLean.CoreLibs.Cli (raise bind_run pure_run raise_run cs)

/-- What the codec, the module of the encoding and the caller's `maxlengths` are; each is any function. -/
structure Lines where
  /-- the bytes of a text in a codec -/
  enc : T → T → T
  /-- `header_length` of bytes -/
  len : T → Int
  /-- the encoded word of bytes -/
  word : T → T
  /-- the items of `maxlengths` -/
  max : Nat → Int
  codec : T
  charset : T
def textsOf (l : List Val) : T := l.flatMap fun x => match x with | .str t => t | _ => []
/-- The state is the number of items of `maxlengths` that are used. The world is that of a charset with an encoder. -/
def linesOut (K : Lines) : Out' Nat where
  attr n _ _ := if n = "output_codec" then .str K.codec else .obj n
  setattr _ _ _ s := s
  call n a s := match n, a with
    | "_encode(_, _)", [.str t, .str c] => (.ok (.str (K.enc c t)), s)
    | "_._get_encoder(_)", _ => (.ok (.obj "m"), s)
    | "partial(_, charset=_)", _ => (.ok (.obj "e"), s)
    | "_.get_output_charset()", _ => (.ok (.str K.charset), s)
    | "next(_)", _ => (.ok (.int (K.max s)), s + 1)
    | "_ - _", [.int a, .int b] => (.ok (.int (a - b)), s)
    | "_.join(_)", [_, .lst l] => (.ok (.str (textsOf l)), s)
    | "_.header_length(_)", [_, .str b] => (.ok (.int (K.len b)), s)
    | "_(_)", [_, .str b] => (.ok (.str (K.word b)), s)
    | n, a => (.ok (.obj n), s)
  num _ a _ := match a with | [.str t] => t.length | _ => 0
  test _ a _ := match a with | [.int a, .int b] => a > b | _ => false
  same _ _ := false
  isExc _ _ := false
  view v _ := match v with | .str t => some (t.map fun c : Nat => .str [c]) | _ => none
/-- The room for the text of line `j` -/
def Lines.room (K : Lines) (j : Nat) : Int := K.max j - (K.charset.length + 7)
def Lines.size (K : Lines) (t : T) : Int := K.len (K.enc K.charset t)
def Lines.line (K : Lines) (t : T) : Val := .str (K.word (K.enc K.codec t))
/-- For a charset that has an output codec and an encoder, and every text, there are parts that, put together, are the text; none is empty unless the text is. The result is the encoded word of each part, in order, with None before them exactly if the first character does not fit into the first line. The part on line `j`, where None is a line too, fits, unless it is one character. -/
def LinesOf (f : ∀ {U O : Type}, World U O → Nat → O × O × O → M U O O) : Prop := ∀ (K : Lines), K.codec ≠ [] → ∀ (t : T) (n : Nat), t.length < n →
  ∃ (none : Bool) (P : List T), P.flatten = t ∧ (t ≠ [] → ∀ p ∈ P, p ≠ []) ∧
    (f (linesOut K).W n (.obj "self", .str t, .obj "maxlengths") ⟨0, []⟩).1 = .ok (.lst ((if none = true then [Val.none] else []) ++ P.map K.line)) ∧
    (none = true ↔ ∃ x r, t = x :: r ∧ K.room 0 < K.size [x]) ∧
    ∀ j p, P[j]? = some p → p.length ≤ 1 ∨ K.size p ≤ K.room (j + if none = true then 1 else 0)
def LinesLaw : Prop := LinesOf headerEncodeLines

section
variable (K : Lines)
abbrev LV := List Val × List Val × Val
/-- One character -/
def lineF (q : LV × Nat) (x : Val) : LV × Nat := match q.1.2.2 with
  | .int r => if K.size (textsOf (q.1.2.1 ++ [x])) ≤ r then ((q.1.1, q.1.2.1 ++ [x], q.1.2.2), q.2)
    else ((q.1.1 ++ [if (q.1.1.isEmpty && q.1.2.1.isEmpty) = true then Val.none else K.line (textsOf q.1.2.1)], [x], .int (K.room q.2)), q.2 + 1)
  | _ => q
theorem lineChar_run (l cur : List Val) (r : Int) (x : Val) (s : Nat) (i : List (List Val)) :
    lineChar (linesOut K).W (.obj "m") (.str K.codec) (.str K.charset) (.obj "e") (.obj "maxlengths") (K.charset.length + 7) (l, cur, .int r) x ⟨s, i⟩ =
      (.ok (lineF K ((l, cur, .int r), s) x).1, ⟨(lineF K ((l, cur, .int r), s) x).2, i⟩) := by
  unfold lineChar
  dsimp only
  rw [bind_run, show ∀ l : List Val, TextLibs.Op.join (linesOut K).W "" ((linesOut K).W.lst l) ⟨s, i⟩ = (.ok (.str (textsOf l)), ⟨s, i⟩) from fun _ => rfl]; dsimp only
  rw [bind_run, show ∀ t c : T, (linesOut K).W.call "_encode(_, _)" [.str t, .str c] ⟨s, i⟩ = (.ok (.str (K.enc c t)), ⟨s, i⟩) from fun _ _ => rfl]; dsimp only
  rw [bind_run, show ∀ b : T, (linesOut K).W.call "_.header_length(_)" [.obj "m", .str b] ⟨s, i⟩ = (.ok (.int (K.len b)), ⟨s, i⟩) from fun _ => rfl]; dsimp only
  rw [bind_run, show ∀ a b : Int, (linesOut K).W.test "_ > _" [.int a, .int b] ⟨s, i⟩ = (.ok (decide (a > b)), ⟨s, i⟩) from fun _ _ => rfl]; dsimp only
  unfold lineF; dsimp only
  by_cases h : K.size (textsOf (cur ++ [x])) ≤ r
  · rw [ite_eq_left h, show decide (K.len (K.enc K.charset (textsOf (cur ++ [x]))) > r) = false from decide_eq_false (by unfold Lines.size at h; omega)]; rfl
  · rw [ite_eq_right h, show decide (K.len (K.enc K.charset (textsOf (cur ++ [x]))) > r) = true from decide_eq_true (by unfold Lines.size at h; omega)]
    cases (l.isEmpty && cur.isEmpty) <;> rfl

/-- What is known after the characters `t` -/
def Known (t : T) (q : LV × Nat) : Prop := ∃ (none : Bool) (D : List T) (c : T), D.flatten ++ c = t ∧ q = (((if none = true then [Val.none] else []) ++ D.map K.line, c.map fun x : Nat => .str [x], .int (K.room (D.length + if none = true then 1 else 0))), D.length + (if none = true then 1 else 0) + 1) ∧
  (t ≠ [] → (∀ p ∈ D, p ≠ []) ∧ c ≠ []) ∧ (t = [] → none = false ∧ D = []) ∧ (none = true ↔ ∃ x r, t = x :: r ∧ K.room 0 < K.size [x]) ∧
  ∀ j p, (D ++ [c])[j]? = some p → p.length ≤ 1 ∨ K.size p ≤ K.room (j + if none = true then 1 else 0)
theorem texts_map (c : T) : textsOf (c.map fun x : Nat => .str [x]) = c := by
  unfold textsOf; induction c with
  | nil => rfl
  | cons a c ih => simp only [List.map_cons, List.flatMap_cons, ih]; rfl
theorem known_step (t : T) (x : Nat) (q : LV × Nat) (h : Known K t q) : Known K (t ++ [x]) (lineF K q (.str [x])) := by
  obtain ⟨none, D, c, h1, rfl, h3, h4, h5, h6⟩ := h
  have e : textsOf ((c.map fun x : Nat => Val.str [x]) ++ [.str [x]]) = c ++ [x] := by rw [← texts_map (c ++ [x])]; simp
  have first : ∀ y s, (∃ z r, y :: s ++ [x] = z :: r ∧ K.room 0 < K.size [z]) ↔ ∃ z r, y :: s = z :: r ∧ K.room 0 < K.size [z] := by
    intro y s; constructor
    · rintro ⟨z, r, h, h'⟩; injection h with h _; exact ⟨y, s, rfl, h ▸ h'⟩
    · rintro ⟨z, r, h, h'⟩; injection h with h _; exact ⟨y, s ++ [x], rfl, h ▸ h'⟩
  unfold lineF; dsimp only
  rw [e, texts_map]
  by_cases hf : K.size (c ++ [x]) ≤ K.room (D.length + if none = true then 1 else 0)
  · rw [ite_eq_left hf]
    refine ⟨none, D, c ++ [x], by rw [← h1, List.append_assoc], by simp, fun _ => ⟨?_, by simp⟩, by simp, ?_, ?_⟩
    · cases t with
      | nil => rw [(h4 rfl).2]; simp
      | cons y s => exact (h3 (by simp)).1
    · cases t with
      | nil =>
        obtain ⟨rfl, rfl⟩ := h4 rfl
        obtain rfl : c = [] := by simpa using h1
        constructor
        · intro h; cases h
        · rintro ⟨z, r, h, h'⟩; injection h with h _; subst h; simp at hf; omega
      | cons y s => rw [h5]; exact (first y s).symm
    · intro j p hj
      by_cases hj' : j < D.length
      · exact h6 j p (by rw [List.getElem?_append_left hj'] at hj ⊢; exact hj)
      · rw [List.getElem?_append_right (by omega)] at hj
        have : j - D.length = 0 := by
          cases hk : j - D.length with
          | zero => rfl
          | succ k => rw [hk] at hj; simp at hj
        rw [this] at hj
        obtain rfl : c ++ [x] = p := by simpa using hj
        obtain rfl : j = D.length := by omega
        exact .inr hf
  · rw [ite_eq_right hf]
    cases t with
    | nil =>
      obtain ⟨rfl, rfl⟩ := h4 rfl
      obtain rfl : c = [] := by simpa using h1
      refine ⟨true, [], [x], by simp, by simp, by simp, by simp, ?_, ?_⟩
      · constructor
        · intro _; exact ⟨x, [], rfl, by simp at hf; omega⟩
        · intro _; rfl
      · intro j p hj
        cases j with
        | zero => obtain rfl : [x] = p := by simpa using hj
                  exact .inl (by simp)
        | succ j => simp at hj
    | cons y s =>
      have hc := (h3 (by simp)).2
      have hc' : (c.map fun x : Nat => Val.str [x]).isEmpty = false := by cases c <;> simp_all
      refine ⟨none, D ++ [c], [x], by simp [← h1], ?_, fun _ => ⟨?_, by simp⟩, by simp, ?_, ?_⟩
      · rw [hc', Bool.and_false]
        simp only [Bool.false_eq_true, ite_false, List.map_append, List.map_cons, List.map_nil, List.append_assoc, List.length_append, List.length_cons, List.length_nil]
        have : D.length + (0 + 1) + (if none = true then 1 else 0) = D.length + (if none = true then 1 else 0) + 1 := by omega
        rw [this]
      · intro p hp
        rcases List.mem_append.1 hp with hp | hp
        · exact (h3 (by simp)).1 p hp
        · rw [List.mem_singleton.1 hp]; exact hc
      · rw [h5]; exact (first y s).symm
      · intro j p hj
        by_cases hj' : j < (D ++ [c]).length
        · exact h6 j p (by rw [List.getElem?_append_left hj'] at hj; exact hj)
        · rw [List.getElem?_append_right (by omega)] at hj
          cases hk : j - (D ++ [c]).length with
          | zero => rw [hk] at hj; obtain rfl : [x] = p := by simpa using hj
                    exact .inl (by simp)
          | succ k => rw [hk] at hj; simp at hj
theorem known_fold : ∀ (r t : T) (q : LV × Nat), Known K t q → Known K (t ++ r) ((r.map fun x : Nat => Val.str [x]).foldl (lineF K) q)
  | [], t, q, h => by simpa using h
  | x :: r, t, q, h => by
    have := known_fold r (t ++ [x]) _ (known_step K t x q h)
    simpa using this
theorem linesLaw_proven : LinesLaw := by
  intro K hK t n hn
  have h0 : Known K [] (([], [], .int (K.room 0)), 1) := ⟨false, [], [], rfl, rfl, by simp, by simp, by simp, by
    intro j p hj
    cases j with
    | zero => obtain rfl : [] = p := by simpa using hj
              exact .inl (by simp)
    | succ j => simp at hj⟩
  have hk := known_fold K t [] _ h0
  rw [List.nil_append] at hk
  have hl := over_inv (linesOut K) (fun q : LV × Nat => ∃ r, q.1.2.2 = .int r) (n := n) (o := .str t) (l := t.map fun x : Nat => .str [x]) (b := []) (s := 1)
    (body := lineChar (linesOut K).W (.obj "m") (.str K.codec) (.str K.charset) (.obj "e") (.obj "maxlengths") (K.charset.length + 7)) (f := lineF K)
    (by
      rintro ⟨l, cur, v⟩ x s i - ⟨r, rfl⟩
      refine ⟨lineChar_run K l cur r x s i, ?_⟩
      unfold lineF; dsimp only; split <;> exact ⟨_, rfl⟩)
    (by simpa using hn) (iter_view _ _ rfl fun _ h => by cases h) ([], [], .int (K.room 0)) ⟨_, rfl⟩
  revert hl hk
  generalize (t.map fun x : Nat => Val.str [x]).foldl (lineF K) (([], [], .int (K.room 0)), 1) = q
  rintro ⟨none, D, c, h1, rfl, h3, h4, h5, h6⟩ hl
  refine ⟨none, D ++ [c], by simp [h1], ?_, ?_, h5, h6⟩
  · intro ht p hp
    rcases List.mem_append.1 hp with hp | hp
    · exact (h3 ht).1 p hp
    · rw [List.mem_singleton.1 hp]; exact (h3 ht).2
  · unfold headerEncodeLines
    dsimp only
    rw [bind_run, show outputCodec (linesOut K).W (.obj "self") ⟨0, []⟩ = (.ok (if K.codec = [] then .str (cs "us-ascii") else .str K.codec), ⟨0, []⟩) from by
      unfold outputCodec TextLibs.Lg.orV
      rw [bind_run, show (linesOut K).W.attr "output_codec" (.obj "self") ⟨0, []⟩ = (.ok (.str K.codec), ⟨0, []⟩) from rfl]; dsimp only
      rw [bind_run, show (linesOut K).W.truth (.str K.codec) ⟨0, []⟩ = (.ok (!K.codec.isEmpty), ⟨0, []⟩) from rfl]
      cases K.codec <;> rfl, ite_eq_right hK]
    dsimp only
    rw [bind_run, show ∀ t c : T, (linesOut K).W.call "_encode(_, _)" [.str t, .str c] ⟨0, []⟩ = (.ok (.str (K.enc c t)), ⟨0, []⟩) from fun _ _ => rfl]; dsimp only
    rw [bind_run, show ∀ t : T, (linesOut K).W.call "_._get_encoder(_)" [.obj "self", .str t] ⟨0, []⟩ = (.ok (.obj "m"), ⟨0, []⟩) from fun _ => rfl]; dsimp only
    rw [bind_run, show (linesOut K).W.attr "header_encode" (.obj "m") ⟨0, []⟩ = (.ok (.obj "header_encode"), ⟨0, []⟩) from rfl]; dsimp only
    rw [bind_run, show (linesOut K).W.call "partial(_, charset=_)" [.obj "header_encode", .str K.codec] ⟨0, []⟩ = (.ok (.obj "e"), ⟨0, []⟩) from rfl]; dsimp only
    rw [bind_run, show (linesOut K).W.call "_.get_output_charset()" [.obj "self"] ⟨0, []⟩ = (.ok (.str K.charset), ⟨0, []⟩) from rfl]; dsimp only
    rw [bind_run, show (linesOut K).W.num "len(_)" [.str K.charset] ⟨0, []⟩ = (.ok (K.charset.length : Int), ⟨0, []⟩) from rfl]; dsimp only
    rw [bind_run, show (linesOut K).W.call "next(_)" [.obj "maxlengths"] ⟨0, []⟩ = (.ok (.int (K.max 0)), ⟨1, []⟩) from rfl]; dsimp only
    rw [bind_run, show (linesOut K).W.call "_ - _" [.int (K.max 0), (linesOut K).W.int (K.charset.length + 7)] ⟨1, []⟩ = (.ok (.int (K.room 0)), ⟨1, []⟩) from rfl]; dsimp only
    rw [bind_run, hl]; dsimp only
    rw [bind_run, show ∀ (c : T) s, lineWord (linesOut K).W (.obj "e") (.str K.codec) (c.map fun x : Nat => .str [x]) s = (.ok (K.line c), s) from fun c s => by
      show (Except.ok (K.line (textsOf (c.map fun x : Nat => .str [x]))), s) = _
      rw [texts_map]]
    show Except.ok (Val.lst (_ ++ [K.line c])) = _
    simp
end
/-- Lines that lose the character that did not fit break the law: `ab` with room for one character, and then for 9. -/
def tiny : Lines := ⟨fun _ t => t, fun t => t.length, id, fun j => if j = 0 then 8 else 20, [1], []⟩
def textR (r : Except Val Val) : T := match r with | .ok (.lst l) => textsOf l | _ => []
theorem texts_lines (P : List T) : textsOf (P.map tiny.line) = P.flatten := by
  induction P with
  | nil => rfl
  | cons a P ih => exact congrArg (a ++ ·) ih
theorem drop_text : textR ((linesDrop (linesOut tiny).W 5 (.obj "self", .str [97, 98], .obj "maxlengths") ⟨0, []⟩).1) = [97] := by decide +kernel
theorem linesDrop_law_wrong : ¬LinesOf linesDrop := by
  intro h
  have hk : tiny.codec ≠ [] := List.cons_ne_nil _ _
  obtain ⟨none, P, h1, -, h3, -⟩ := h tiny hk [97, 98] 5 (Nat.lt_of_sub_pos (by decide))
  have e := drop_text
  revert h3 e
  generalize (linesDrop (linesOut tiny).W 5 (.obj "self", .str [97, 98], .obj "maxlengths") ⟨0, []⟩).1 = r
  rintro rfl e
  have h10 : textsOf ((if none = true then [Val.none] else []) ++ P.map tiny.line) = P.flatten := by
    cases none <;> exact texts_lines P
  have h11 : textsOf ((if none = true then [Val.none] else []) ++ P.map tiny.line) = [97] := e
  rw [h10, h1] at h11
  exact absurd h11 (by decide)
end PyLean.CoreLibs.EmailRest
