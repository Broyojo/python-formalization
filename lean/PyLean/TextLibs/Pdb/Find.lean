import PyLean.TextLibs.Bd.Model

/-! Lib/pdb.py: the helpers that find a line, `_rstr`, and the default backend -/

namespace PyLean.TextLibs.Pdb

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T E err)

/-- An instruction, as dis gives it: opname, positions.lineno -/
structure Instr where
  op : T
  line : Option Int
  deriving DecidableEq, Repr
/-- What is read of a code object: co_name, co_firstlineno, its instructions -/
structure Code where
  name : T
  first : Int
  instrs : List Instr
  deriving DecidableEq, Repr
/-- `prev is not None and prev.opname == 'RESUME'` -/
def isRes : Option Instr → Bool | some p => p.op == cs "RESUME" | none => false
theorem isRes_no {prev : Option Instr} (hp : ∀ y, prev = some y → y.op ≠ cs "RESUME") : isRes prev = false := by
  cases prev with
  | none => rfl
  | some y => simpa [isRes] using hp y rfl
/-- The loop of `find_first_executable_line` (:127-134) -/
def ffelLoop (first : Int) : Option Instr → List Instr → Int
  | _, [] => first
  | prev, i :: l =>
    if isRes prev = true then (match i.line with | some n => n | none => first)
    else ffelLoop first (some i) l
def ffel (c : Code) : Int := ffelLoop c.first none c.instrs
/-- The first line after the first RESUME, when an instruction comes after it and has a line; else co_firstlineno. -/
def FirstLaw (p : Code → Int) : Prop := ∀ c : Code,
  (∀ a r x b, c.instrs = a ++ r :: x :: b → r.op = cs "RESUME" → (∀ y ∈ a, y.op ≠ cs "RESUME") → (∀ n, x.line = some n → p c = n) ∧ (x.line = none → p c = c.first)) ∧
  ((∀ y ∈ c.instrs.dropLast, y.op ≠ cs "RESUME") → p c = c.first)
theorem ffel_at (f : Int) (r x : Instr) (b : List Instr) (hr : r.op = cs "RESUME") : ∀ (a : List Instr) (prev : Option Instr), (∀ y ∈ a, y.op ≠ cs "RESUME") → (∀ y, prev = some y → y.op ≠ cs "RESUME") →
    ffelLoop f prev (a ++ r :: x :: b) = x.line.getD f
  | [], prev, _, hp => by
    have h := isRes_no hp
    show ffelLoop f prev (r :: x :: b) = _
    unfold ffelLoop; rw [h, if_neg (by decide)]; unfold ffelLoop
    rw [if_pos (by simp [isRes, hr])]; cases x.line <;> rfl
  | y :: a, prev, ha, hp => by
    have h := isRes_no hp
    show ffelLoop f prev (y :: (a ++ r :: x :: b)) = _
    unfold ffelLoop; rw [h, if_neg (by decide)]
    exact ffel_at f r x b hr a _ (fun z hz => ha z (List.mem_cons_of_mem _ hz)) fun z hz => by cases hz; exact ha _ (List.mem_cons_self ..)
theorem ffel_none (f : Int) : ∀ (l : List Instr) (prev : Option Instr), (∀ y ∈ l.dropLast, y.op ≠ cs "RESUME") → (∀ y, prev = some y → y.op ≠ cs "RESUME") → ffelLoop f prev l = f
  | [], _, _, _ => rfl
  | y :: l, prev, ha, hp => by
    have h := isRes_no hp
    unfold ffelLoop; rw [h, if_neg (by decide)]
    cases l with
    | nil => rfl
    | cons z l => exact ffel_none f (z :: l) _ (fun u hu => ha u (by rw [List.dropLast_cons₂]; exact List.mem_cons_of_mem _ hu)) fun u hu => by cases hu; exact ha _ (by rw [List.dropLast_cons₂]; exact List.mem_cons_self ..)
theorem firstLaw_proven : FirstLaw ffel := by
  intro c
  refine ⟨fun a r x b e hr ha => ?_, fun h => ffel_none _ _ _ h fun _ h => nomatch h⟩
  have := ffel_at c.first r x b hr a none ha fun _ h => nomatch h
  unfold ffel; rw [e, this]
  exact ⟨fun n h => by rw [h]; rfl, fun h => by rw [h]; rfl⟩

/-- `lasti2lineno` (:167-173), for the pairs of dis.findlinestarts -/
def lasti (l : List (Int × Option Int)) (i : Int) : Option Int := match l.reverse.find? fun p => decide (p.1 ≤ i) with | some p => p.2 | none => some 0
/-- The line, which can be None, of the last entry that does not start behind the offset; 0 when there is none -/
def LastiLaw (p : List (Int × Option Int) → Int → Option Int) : Prop := ∀ (i : Int),
  (∀ a x b, x.1 ≤ i → (∀ y ∈ b, i < y.1) → p (a ++ x :: b) i = x.2) ∧ ∀ l, (∀ y ∈ l, i < y.1) → p l i = some 0
theorem lastiLaw_proven : LastiLaw lasti := by
  intro i
  have none' : ∀ b : List (Int × Option Int), (∀ y ∈ b, i < y.1) → b.reverse.find? (fun p => decide (p.1 ≤ i)) = none := fun b hb => List.find?_eq_none.2 fun y hy => by
    have := hb y (List.mem_reverse.1 hy); simp; omega
  refine ⟨fun a x b hx hb => ?_, fun l h => by unfold lasti; rw [none' l h]⟩
  unfold lasti
  rw [List.reverse_append, List.reverse_cons, List.append_assoc, List.find?_append, none' b hb]
  have : ([x] ++ a.reverse).find? (fun p => decide (p.1 ≤ i)) = some x := List.find?_cons_of_pos (by simpa using hx)
  rw [this]; rfl

/-! ### find_function -/
/-- What is left after the first n characters, for each n for which these are all white space -/
def sufs : T → List T
  | [] => [[]]
  | c :: l => (c :: l) :: if UnicodeObj.isSpace c = true then sufs l else []
/-- The same with one or more -/
def sufs1 : T → List T
  | [] => []
  | c :: l => if UnicodeObj.isSpace c = true then sufs l else []
/-- What is left after a text at the front -/
def after (p t : T) : List T := if p.isPrefixOf t = true then [t.drop p.length] else []
/-- What is left after `.+\]`: one or more characters but no line end, and then a bracket -/
def brack : Bool → T → List T
  | _, [] => []
  | some1, c :: l => (if some1 = true ∧ c = 93 then [l] else []) ++ if c = 10 then [] else brack true l
/-- What is left after `(?:async\s+)?`, after `def\s+NAME`, and after `(\s*\[.+\])?` -/
def heads (line : T) : List T := (after (cs "async") line).flatMap sufs1 ++ [line]
def names (name line : T) : List T := (((heads line).flatMap (after (cs "def"))).flatMap sufs1).flatMap (after name)
def ends (name line : T) : List T := (((names name line).flatMap sufs).flatMap (after (cs "["))).flatMap (brack false) ++ names name line
/-- `cre.match(line)` (:137): `(?:async\s+)?def\s+NAME(\s*\[.+\])?\s*[(]` at the start of the line -/
def isDef (name line : T) : Bool := ((ends name line).flatMap sufs).any fun t => t.head? == some 40
/-- White space -/
def Ws (t : T) : Prop := ∀ c ∈ t, UnicodeObj.isSpace c = true
/-- The line as the pattern has it: `async` or not, `def`, the name, type parameters or not, an open parenthesis, and anything -/
def IsDef (name line : T) : Prop := ∃ a w1 b w2 rest, (a = [] ∨ ∃ w, w ≠ [] ∧ Ws w ∧ a = cs "async" ++ w) ∧ w1 ≠ [] ∧ Ws w1 ∧ (b = [] ∨ ∃ w x, Ws w ∧ x ≠ [] ∧ 10 ∉ x ∧ b = w ++ cs "[" ++ x ++ cs "]") ∧ Ws w2 ∧
  line = a ++ cs "def" ++ w1 ++ name ++ b ++ w2 ++ cs "(" ++ rest
theorem mem_sufs {t u : T} : u ∈ sufs t ↔ ∃ w, Ws w ∧ t = w ++ u := by
  induction t with
  | nil => exact ⟨fun h => ⟨[], (fun _ h => nomatch h), by cases List.mem_singleton.1 h; rfl⟩, fun ⟨w, _, h⟩ => by have := List.append_eq_nil_iff.1 h.symm; rw [this.2]; exact List.mem_singleton.2 rfl⟩
  | cons c l ih =>
    unfold sufs
    constructor
    · intro h
      rcases List.mem_cons.1 h with rfl | h
      · exact ⟨[], (fun _ h => nomatch h), rfl⟩
      · split at h
        · rename_i hc
          obtain ⟨w, h1, h2⟩ := ih.1 h
          exact ⟨c :: w, fun x hx => by rcases List.mem_cons.1 hx with rfl | hx; exact hc; exact h1 x hx, by rw [h2]; rfl⟩
        · cases h
    · rintro ⟨w, h1, h2⟩
      cases w with
      | nil => rw [h2]; exact List.mem_cons_self ..
      | cons x w =>
        cases h2
        rw [if_pos (h1 _ (List.mem_cons_self ..))]
        exact List.mem_cons_of_mem _ (ih.2 ⟨w, fun y hy => h1 y (List.mem_cons_of_mem _ hy), rfl⟩)
theorem mem_sufs1 {t u : T} : u ∈ sufs1 t ↔ ∃ w, w ≠ [] ∧ Ws w ∧ t = w ++ u := by
  cases t with
  | nil => exact ⟨fun h => (nomatch h), fun ⟨w, h1, _, h⟩ => absurd (List.append_eq_nil_iff.1 h.symm).1 h1⟩
  | cons c l =>
    have e : sufs1 (c :: l) = if UnicodeObj.isSpace c = true then sufs l else [] := rfl
    rw [e]
    constructor
    · intro h
      by_cases hc : UnicodeObj.isSpace c = true
      · rw [if_pos hc] at h
        obtain ⟨w, h1, h2⟩ := mem_sufs.1 h
        exact ⟨c :: w, by simp, fun x hx => by rcases List.mem_cons.1 hx with rfl | hx; exact hc; exact h1 x hx, by rw [h2]; rfl⟩
      · rw [if_neg hc] at h; cases h
    · rintro ⟨w, h0, h1, h2⟩
      cases w with
      | nil => exact absurd rfl h0
      | cons x w =>
        have h2 := List.cons.inj h2
        rw [h2.1, if_pos (h1 _ (List.mem_cons_self ..))]; exact mem_sufs.2 ⟨w, fun y hy => h1 y (List.mem_cons_of_mem _ hy), h2.2⟩
theorem mem_after {p t u : T} : u ∈ after p t ↔ t = p ++ u := by
  unfold after
  constructor
  · intro h
    split at h
    · rename_i hp
      obtain ⟨r, hr⟩ := List.isPrefixOf_iff_prefix.1 hp
      cases List.mem_singleton.1 h
      rw [← hr, List.drop_left]
    · cases h
  · intro h
    rw [if_pos (List.isPrefixOf_iff_prefix.2 ⟨u, h.symm⟩), h, List.drop_left]; exact List.mem_singleton.2 rfl
theorem mem_brack {t u : T} : ∀ {b : Bool}, u ∈ brack b t ↔ ∃ x, (b = false → x ≠ []) ∧ 10 ∉ x ∧ t = x ++ 93 :: u := by
  induction t with
  | nil => intro b; exact ⟨fun h => (nomatch h), fun ⟨x, _, _, h⟩ => by simp at h⟩
  | cons c l ih =>
    intro b
    unfold brack
    rw [List.mem_append]
    constructor
    · rintro (h | h)
      · split at h
        · rename_i hc; cases List.mem_singleton.1 h; exact ⟨[], fun e => absurd (hc.1.symm.trans e) (by decide), by simp, by rw [hc.2]; rfl⟩
        · cases h
      · split at h
        · cases h
        · rename_i hc
          obtain ⟨x, _, h2, h3⟩ := ih.1 h
          exact ⟨c :: x, fun _ => by simp, fun hm => by rcases List.mem_cons.1 hm with e | hm; exact hc e.symm; exact h2 hm, by rw [h3]; rfl⟩
    · rintro ⟨x, h1, h2, h3⟩
      cases x with
      | nil =>
        cases h3
        cases b with
        | false => exact absurd rfl (h1 rfl)
        | true => exact .inl (by rw [if_pos ⟨rfl, rfl⟩]; exact List.mem_singleton.2 rfl)
      | cons y x =>
        cases h3
        refine .inr ?_
        rw [if_neg fun e => h2 (by rw [e]; exact List.mem_cons_self ..)]
        exact ih.2 ⟨x, fun e => (nomatch e), fun hm => h2 (List.mem_cons_of_mem _ hm), rfl⟩
theorem mem_heads {line h : T} : h ∈ heads line ↔ ∃ a, (a = [] ∨ ∃ w, w ≠ [] ∧ Ws w ∧ a = cs "async" ++ w) ∧ line = a ++ h := by
  unfold heads
  rw [List.mem_append, List.mem_flatMap]
  constructor
  · rintro (⟨z, hz, hw⟩ | hh)
    · obtain ⟨w, h0, h1, rfl⟩ := mem_sufs1.1 hw
      exact ⟨_, .inr ⟨w, h0, h1, rfl⟩, by rw [mem_after.1 hz, List.append_assoc]⟩
    · exact ⟨[], .inl rfl, (List.mem_singleton.1 hh).symm⟩
  · rintro ⟨a, rfl | ⟨w, h0, h1, rfl⟩, e⟩
    · exact .inr (List.mem_singleton.2 e.symm)
    · exact .inl ⟨w ++ h, mem_after.2 (by rw [e, List.append_assoc]), mem_sufs1.2 ⟨w, h0, h1, rfl⟩⟩
theorem mem_names {name line n : T} : n ∈ names name line ↔ ∃ a w1, (a = [] ∨ ∃ w, w ≠ [] ∧ Ws w ∧ a = cs "async" ++ w) ∧ w1 ≠ [] ∧ Ws w1 ∧ line = a ++ (cs "def" ++ (w1 ++ (name ++ n))) := by
  unfold names
  constructor
  · intro h
    obtain ⟨x, hx, h3⟩ := List.mem_flatMap.1 h
    obtain ⟨y, hy, h2⟩ := List.mem_flatMap.1 hx
    obtain ⟨z, hz, h1⟩ := List.mem_flatMap.1 hy
    obtain ⟨a, ha, e⟩ := mem_heads.1 hz
    obtain ⟨w, w0, w1, e2⟩ := mem_sufs1.1 h2
    exact ⟨a, w, ha, w0, w1, by rw [e, mem_after.1 h1, e2, mem_after.1 h3]⟩
  · rintro ⟨a, w, ha, w0, w1, e⟩
    exact List.mem_flatMap.2 ⟨_, List.mem_flatMap.2 ⟨_, List.mem_flatMap.2 ⟨_, mem_heads.2 ⟨a, ha, e⟩, mem_after.2 rfl⟩, mem_sufs1.2 ⟨w, w0, w1, rfl⟩⟩, mem_after.2 rfl⟩
theorem mem_ends {name line n : T} : n ∈ ends name line ↔ ∃ b, (b = [] ∨ ∃ w x, Ws w ∧ x ≠ [] ∧ 10 ∉ x ∧ b = w ++ cs "[" ++ x ++ cs "]") ∧ b ++ n ∈ names name line := by
  unfold ends
  rw [List.mem_append]
  constructor
  · rintro (h | h)
    · obtain ⟨x, hx, h3⟩ := List.mem_flatMap.1 h
      obtain ⟨y, hy, h2⟩ := List.mem_flatMap.1 hx
      obtain ⟨z, hz, h1⟩ := List.mem_flatMap.1 hy
      obtain ⟨w, w1, rfl⟩ := mem_sufs.1 h1
      obtain ⟨v, v0, v1, rfl⟩ := mem_brack.1 h3
      cases mem_after.1 h2
      exact ⟨_, .inr ⟨w, v, w1, v0 rfl, v1, rfl⟩, by simpa [cs, List.append_assoc] using hz⟩
    · exact ⟨[], .inl rfl, h⟩
  · rintro ⟨b, rfl | ⟨w, x, w1, x0, x1, rfl⟩, h⟩
    · exact .inr h
    · exact .inl (List.mem_flatMap.2 ⟨x ++ 93 :: n, List.mem_flatMap.2 ⟨cs "[" ++ (x ++ 93 :: n), List.mem_flatMap.2 ⟨_, h, mem_sufs.2 ⟨w, w1, by simp [cs, List.append_assoc]⟩⟩, mem_after.2 rfl⟩, mem_brack.2 ⟨x, fun _ => x0, x1, rfl⟩⟩)
theorem isDef_iff (name line : T) : isDef name line = true ↔ IsDef name line := by
  unfold isDef IsDef
  rw [List.any_eq_true]
  constructor
  · rintro ⟨t, h, ht⟩
    obtain ⟨n, hn, h2⟩ := List.mem_flatMap.1 h
    obtain ⟨w2, hw2, rfl⟩ := mem_sufs.1 h2
    obtain ⟨b, hb, h3⟩ := mem_ends.1 hn
    obtain ⟨a, w1, ha, w0, w3, e⟩ := mem_names.1 h3
    cases t with
    | nil => simp at ht
    | cons c l =>
      have hc : c = 40 := by simpa using ht
      subst hc
      exact ⟨a, w1, b, w2, l, ha, w0, w3, hb, hw2, by rw [e]; simp [cs, List.append_assoc]⟩
  · rintro ⟨a, w1, b, w2, rest, ha, w0, w3, hb, hw2, e⟩
    exact ⟨40 :: rest, List.mem_flatMap.2 ⟨w2 ++ 40 :: rest, mem_ends.2 ⟨b, hb, mem_names.2 ⟨a, w1, ha, w0, w3, by rw [e]; simp [cs, List.append_assoc]⟩⟩, mem_sufs.2 ⟨w2, hw2, rfl⟩⟩, by simp⟩

/-- What `tokenize.open(filename)` and the reading of the lines give: OSError, another exception (a bad coding line is a SyntaxError), or the lines, after which reading may raise -/
inductive Src | os | bad (e : E) | lines (l : List T) (after : Option E)
/-- What `compile(text, filename, 'exec')` gives: the code objects among the constants, an Exception, or an exception that is not one -/
inductive Comp | code (l : List Code) | exc | base (e : E)
/-- `return funcname, filename, line` (:164), or None -/
abbrev Ans := Except E (Option (T × T × Int))
/-- The loop (:148-164); no is lineno, start and text are funcstart and funcdef; comp is what compile gives for a text -/
def scan (comp : T → Comp) (name file : T) (last : Option E) : Nat → Nat → T → List T → Ans
  | _, _, _, [] => match last with | some e => .error e | none => .ok none
  | no, start, text, line :: l =>
    let (start, text) := if isDef name line = true then (no, line) else if text ≠ [] then (start, text ++ line) else (start, text)
    if text ≠ [] then
      match comp text with
      | .exc => scan comp name file last (no + 1) start text l
      | .base e => .error e
      | .code cs' => match cs'.find? fun c => c.name == name with
        | none => .error ⟨"StopIteration", []⟩
        | some c => .ok (some (name, file, start + ffel c - 1))
    else scan comp name file last (no + 1) start text l
/-- The lines of `io.StringIO(text)`: a line ends behind each LF, and with the text; acc is the line so far. CR stays as it is. -/
def linesOf : T → T → List T
  | acc, [] => if acc = [] then [] else [acc]
  | acc, c :: r => if c = 10 then (acc ++ [10]) :: linesOf [] r else linesOf (acc ++ [c]) r
/-- What find_function asks: `tokenize.open(filename)`, `linecache.getlines(filename)`, `compile(text, filename, mode)` -/
structure Io where
  openf : T → Src
  cache : T → List T
  compile : T → T → T → Comp
/-- `find_function(name, filename)` (:136-165) -/
def findFunction (io : Io) (name file : T) : Ans :=
  let comp := fun text => io.compile text file (cs "exec")
  match io.openf file with
  | .bad e => .error e
  | .lines l e => scan comp name file e 1 0 [] l
  | .os =>
    let lines := io.cache file
    if lines = [] then .ok none else scan comp name file none 1 0 [] (linesOf [] lines.flatten)
/-- The text that is tried at the line j: from the last line up to j that is a def of the name, through j -/
def Tried (name : T) (l : List T) (i j : Nat) (text : T) : Prop := i ≤ j ∧ j < l.length ∧ (∃ x, l[i]? = some x ∧ IsDef name x) ∧ (∀ k x, i < k → k ≤ j → l[k]? = some x → ¬IsDef name x) ∧ text = ((l.drop i).take (j + 1 - i)).flatten
/-- The lines are tried in their order, up to the first whose text is no Exception for compile.
A code object with the name among the constants: the answer is the name, the file, and the line of the def, moved by the first executable line of the first such code. None: StopIteration. Another exception goes on.
When every text is an Exception: the exception that ended the reading, or None. -/
def Scanned (comp : T → Comp) (name file : T) (l : List T) (last : Option E) (r : Ans) : Prop :=
  (∀ i j text, Tried name l i j text → comp text ≠ .exc → (∀ i' j' t', Tried name l i' j' t' → j' < j → comp t' = .exc) →
    (∀ e, comp text = .base e → r = .error e) ∧ ∀ c, comp text = .code c →
      (∀ a x b, c = a ++ x :: b → x.name = name → (∀ y ∈ a, y.name ≠ name) → r = .ok (some (name, file, i + 1 + ffel x - 1))) ∧ ((∀ y ∈ c, y.name ≠ name) → r = .error ⟨"StopIteration", []⟩)) ∧
  ((∀ i j text, Tried name l i j text → comp text = .exc) → (∀ e, last = some e → r = .error e) ∧ (last = none → r = .ok none))
/-- l are the lines of the text t: together they are t, none is empty, each but the last ends in LF, and LF is nowhere else in them. -/
def IsLines (t : T) (l : List T) : Prop := l.flatten = t ∧ (∀ x ∈ l, x ≠ []) ∧ (∀ x ∈ l.dropLast, x.getLast? = some 10) ∧ ∀ x ∈ l, 10 ∉ x.dropLast
/-- find_function. The file is read when it can be opened; an OSError of the opening leads to linecache, whose empty list is None, and whose entries, which need not be lines, are joined and split into lines; another exception of the opening goes on. compile is given the text, the file and 'exec'. -/
def FindLaw (p : Io → T → T → Ans) : Prop := ∀ (io : Io) (name file : T),
  (∀ e, io.openf file = .bad e → p io name file = .error e) ∧ (∀ l e, io.openf file = .lines l e → Scanned (fun t => io.compile t file (cs "exec")) name file l e (p io name file)) ∧
  (io.openf file = .os → (io.cache file = [] → p io name file = .ok none) ∧
    (io.cache file ≠ [] → ∃ l, IsLines (io.cache file).flatten l ∧ Scanned (fun t => io.compile t file (cs "exec")) name file l none (p io name file)))
theorem linesOf_line (r : T) : ∀ (y acc : T), 10 ∉ y → linesOf acc (y ++ 10 :: r) = (acc ++ y ++ [10]) :: linesOf [] r
  | [], acc, _ => by show (if (10 : Nat) = 10 then _ else _) = _; rw [if_pos rfl, List.append_nil]
  | c :: y, acc, h => by
    have h : 10 ≠ c ∧ 10 ∉ y := ⟨fun e => h (e ▸ .head _), fun e => h (.tail _ e)⟩
    show (if c = 10 then _ else linesOf (acc ++ [c]) (y ++ 10 :: r)) = _
    rw [if_neg fun e => h.1 e.symm, linesOf_line r y _ h.2]; simp
theorem linesOf_last : ∀ (y acc : T), 10 ∉ y → linesOf acc y = if acc ++ y = [] then [] else [acc ++ y]
  | [], acc, _ => by show (if acc = [] then _ else _) = _; rw [List.append_nil]
  | c :: y, acc, h => by
    have h : 10 ≠ c ∧ 10 ∉ y := ⟨fun e => h (e ▸ .head _), fun e => h (.tail _ e)⟩
    show (if c = 10 then _ else linesOf (acc ++ [c]) y) = _
    rw [if_neg fun e => h.1 e.symm, linesOf_last y _ h.2]; simp
/-- A text without LF, or up to the first one -/
theorem cut (t : T) : 10 ∉ t ∨ ∃ y r, t = y ++ 10 :: r ∧ 10 ∉ y := by
  by_cases h : 10 ∈ t
  · obtain ⟨y, r, e, hy⟩ := List.eq_append_cons_of_mem h
    exact .inr ⟨y, r, e, hy⟩
  · exact .inl h
theorem linesOf_ok : ∀ (n : Nat) (t : T), t.length ≤ n → IsLines t (linesOf [] t)
  | n, t, hn => by
    rcases cut t with h | ⟨y, r, rfl, hy⟩
    · rw [linesOf_last t [] h]
      by_cases e : t = []
      · subst e; exact ⟨rfl, by simp, by simp, by simp⟩
      · rw [List.nil_append, if_neg e]
        refine ⟨by simp, by simpa using e, by simp, fun x hx hm => ?_⟩
        cases List.mem_singleton.1 hx; exact h (List.dropLast_subset _ hm)
    · rw [linesOf_line r y [] hy, List.nil_append]
      cases n with
      | zero => simp at hn
      | succ n =>
        obtain ⟨h1, h2, h3, h4⟩ := linesOf_ok n r (by simp at hn; omega)
        refine ⟨by rw [List.flatten_cons, h1]; simp, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
        · rcases List.mem_cons.1 hx with rfl | hx; simp; exact h2 x hx
        · cases hq : linesOf [] r with
          | nil => rw [hq] at hx; cases hx
          | cons a q =>
            rw [hq, List.dropLast_cons₂] at hx
            rcases List.mem_cons.1 hx with rfl | hx; simp; exact h3 x (by rw [hq]; exact hx)
        · rcases List.mem_cons.1 hx with rfl | hx; simpa using hy; exact h4 x hx
/-- A text has one list of lines. -/
theorem lines_only : ∀ (l : List T) (t : T), IsLines t l → l = linesOf [] t
  | [], t, ⟨h, _⟩ => by cases h; rfl
  | x :: l, t, ⟨h1, h2, h3, h4⟩ => by
    subst h1
    have hx := h2 x (.head _); have h4' := h4 x (.head _)
    cases l with
    | nil =>
      rw [List.flatten_cons, List.flatten_nil, List.append_nil]
      by_cases c : x.getLast? = some 10
      · obtain ⟨y, rfl⟩ := List.getLast?_eq_some_iff.1 c
        rw [linesOf_line [] y [] (by simpa using h4')]; rfl
      · have : 10 ∉ x := fun hm => by
          rw [← List.dropLast_concat_getLast hx] at hm
          rcases List.mem_append.1 hm with hm | hm
          · exact h4' hm
          · exact c (by rw [List.getLast?_eq_some_getLast hx, List.mem_singleton.1 hm])
        rw [linesOf_last x [] this, List.nil_append, if_neg hx]
    | cons a l =>
      obtain ⟨y, rfl⟩ := List.getLast?_eq_some_iff.1 (h3 x (by rw [List.dropLast_cons₂]; exact .head _))
      rw [List.flatten_cons, List.append_assoc, List.singleton_append, linesOf_line _ y [] (by simpa using h4'), List.nil_append]
      rw [← lines_only (a :: l) _ ⟨rfl, fun x hx => h2 x (.tail _ hx), fun x hx => h3 x (by rw [List.dropLast_cons₂]; exact .tail _ hx), fun x hx => h4 x (.tail _ hx)⟩]

/-- What funcstart and funcdef are after the lines pre -/
def St (name : T) (pre : List T) (start : Nat) (text : T) : Prop :=
  (text = [] ∧ ∀ x ∈ pre, ¬IsDef name x) ∨ ∃ i, start = i + 1 ∧ text ≠ [] ∧ i < pre.length ∧ (∃ x, pre[i]? = some x ∧ IsDef name x) ∧ (∀ k x, i < k → pre[k]? = some x → ¬IsDef name x) ∧ text = (pre.drop i).flatten
theorem isDef_ne {name line : T} (h : IsDef name line) : line ≠ [] := by
  obtain ⟨a, w1, b, w2, rest, _, _, _, _, _, e⟩ := h
  intro h; rw [h] at e; have := congrArg List.length e; simp [cs] at this
theorem tried_only {name : T} {l : List T} {i i' j : Nat} {t t' : T} (h : Tried name l i j t) (h' : Tried name l i' j t') : i = i' ∧ t = t' := by
  obtain ⟨a1, a2, ⟨x, a3, a4⟩, a5, a6⟩ := h
  obtain ⟨b1, b2, ⟨y, b3, b4⟩, b5, b6⟩ := h'
  have : i = i' := by
    rcases Nat.lt_trichotomy i i' with c | c | c
    · exact absurd b4 (a5 i' y c b1 b3)
    · exact c
    · exact absurd a4 (b5 i x c a1 a3)
  subst this; exact ⟨rfl, by rw [a6, b6]⟩
theorem st_tried {name : T} {pre rest : List T} {start j : Nat} {text : T} (h : St name pre start text) (hj : pre.length = j + 1) (ht : text ≠ []) : ∃ i, start = i + 1 ∧ Tried name (pre ++ rest) i j text := by
  rcases h with ⟨h, _⟩ | ⟨i, h1, _, h3, ⟨x, h4, h5⟩, h6, h7⟩
  · exact absurd h ht
  refine ⟨i, h1, by omega, by rw [List.length_append]; omega, ⟨x, by rw [List.getElem?_append_left h3]; exact h4, h5⟩, fun k y k1 k2 k3 => h6 k y k1 (by rwa [List.getElem?_append_left (by omega)] at k3), ?_⟩
  rw [h7, List.drop_append_of_le_length (by omega), List.take_left' (by rw [List.length_drop]; omega)]
theorem st_next {name : T} {pre : List T} {start : Nat} {text : T} (h : St name pre start text) (line : T) :
    St name (pre ++ [line]) (if isDef name line = true then (pre.length + 1, line) else if text ≠ [] then (start, text ++ line) else (start, text)).1
      (if isDef name line = true then (pre.length + 1, line) else if text ≠ [] then (start, text ++ line) else (start, text)).2 := by
  by_cases hd : isDef name line = true
  · rw [if_pos hd]
    have hd := (isDef_iff _ _).1 hd
    refine .inr ⟨pre.length, rfl, isDef_ne hd, by simp, ⟨line, by simp, hd⟩, fun k x hk hx => ?_, by simp⟩
    rw [List.getElem?_eq_none (by simp; omega)] at hx; cases hx
  · rw [if_neg hd]
    have hd : ¬IsDef name line := fun h => hd ((isDef_iff _ _).2 h)
    rcases h with ⟨h, h'⟩ | ⟨i, h1, h2, h3, ⟨x, h4, h5⟩, h6, h7⟩
    · rw [if_neg fun c => c h]
      exact .inl ⟨h, fun x hx => by rcases List.mem_append.1 hx with hx | hx; exact h' x hx; cases List.mem_singleton.1 hx; exact hd⟩
    · rw [if_pos h2]
      refine .inr ⟨i, h1, by simp [h2], by simp; omega, ⟨x, by rw [List.getElem?_append_left h3]; exact h4, h5⟩, fun k y hk hy => ?_, by rw [h7, List.drop_append_of_le_length (by omega)]; simp⟩
      by_cases c : k < pre.length
      · rw [List.getElem?_append_left c] at hy; exact h6 k y hk hy
      · rw [List.getElem?_append_right (by omega)] at hy
        cases hk : k - pre.length with
        | zero => rw [hk] at hy; cases hy; exact hd
        | succ n => rw [hk] at hy; cases hy
theorem scan_ok (comp : T → Comp) (name file : T) (last : Option E) : ∀ (rest pre : List T) (start : Nat) (text : T), St name pre start text → (∀ i j t, Tried name (pre ++ rest) i j t → j < pre.length → comp t = .exc) →
    Scanned comp name file (pre ++ rest) last (scan comp name file last (pre.length + 1) start text rest)
  | [], pre, start, text, _, hx => by
    refine ⟨fun i j t h1 h2 _ => absurd (hx i j t h1 (by have := h1.2.1; simpa using this)) h2, fun _ => ⟨fun e h => ?_, fun h => ?_⟩⟩
    · unfold scan; rw [h]
    · unfold scan; rw [h]
  | line :: rest, pre, start, text, st, hx => by
    have st' := st_next st line
    have eq : pre ++ line :: rest = (pre ++ [line]) ++ rest := by simp
    have len : (pre ++ [line]).length = pre.length + 1 := by simp
    unfold scan
    dsimp only
    generalize (if isDef name line = true then (pre.length + 1, line) else if text ≠ [] then (start, text ++ line) else (start, text)) = q at st' ⊢
    obtain ⟨s', t'⟩ := q
    dsimp only at st' ⊢
    have ih := scan_ok comp name file last rest (pre ++ [line]) s' t' st'
    rw [← eq, len] at ih
    by_cases ht : t' ≠ []
    · rw [if_pos ht]
      obtain ⟨i, hi, tr⟩ := st_tried (rest := rest) st' len ht
      rw [← eq] at tr
      have cont : comp t' = .exc → ∀ i j t, Tried name (pre ++ line :: rest) i j t → j < pre.length + 1 → comp t = .exc := fun h i j t h1 h2 => by
        by_cases c : j < pre.length
        · exact hx i j t h1 c
        · obtain rfl : j = pre.length := by omega
          rw [(tried_only h1 tr).2]; exact h
      have found : comp t' ≠ .exc → ∀ r : Ans, ((∀ e, comp t' = .base e → r = .error e) ∧ ∀ c, comp t' = .code c →
          (∀ a x b, c = a ++ x :: b → x.name = name → (∀ y ∈ a, y.name ≠ name) → r = .ok (some (name, file, i + 1 + ffel x - 1))) ∧ ((∀ y ∈ c, y.name ≠ name) → r = .error ⟨"StopIteration", []⟩)) → Scanned comp name file (pre ++ line :: rest) last r := fun h r hr => by
        refine ⟨fun i0 j0 t0 h1 h2 h3 => ?_, fun h1 => absurd (h1 _ _ _ tr) h⟩
        have : j0 = pre.length := by
          rcases Nat.lt_trichotomy j0 pre.length with c | c | c
          · exact absurd (hx _ _ _ h1 c) h2
          · exact c
          · exact absurd (h3 _ _ _ tr c) h
        subst this
        obtain ⟨rfl, rfl⟩ := tried_only h1 tr
        exact hr
      cases hc : comp t' with
      | exc => exact ih (cont hc)
      | base e => exact found (by rw [hc]; exact fun h => nomatch h) _ ⟨fun e' h => by rw [hc] at h; cases h; rfl, fun c h => by rw [hc] at h; cases h⟩
      | code l =>
        refine found (by rw [hc]; exact fun h => nomatch h) _ ⟨fun e' h => by rw [hc] at h; (cases h), fun c h => ?_⟩
        rw [hc] at h; cases h
        refine ⟨fun a x b e h1 h2 => ?_, fun h => ?_⟩
        · have : l.find? (fun c => c.name == name) = some x := by
            rw [e, List.find?_append, List.find?_eq_none.2 fun y hy => by simpa using h2 y hy, List.find?_cons_of_pos (by simpa using h1)]; rfl
          dsimp only; rw [this, hi]; dsimp only; push_cast; rfl
        · have : l.find? (fun c => c.name == name) = none := List.find?_eq_none.2 fun y hy => by simpa using h y hy
          dsimp only; rw [this]
    · rw [if_neg ht]
      refine ih fun i j t h1 h2 => ?_
      by_cases c : j < pre.length
      · exact hx i j t h1 c
      · obtain rfl : j = pre.length := by omega
        rcases st' with ⟨_, h⟩ | ⟨_, _, h, _⟩
        · obtain ⟨a1, _, ⟨x, a3, a4⟩, _⟩ := h1
          rw [eq, List.getElem?_append_left (by simp; omega)] at a3
          exact absurd a4 (h x (List.mem_of_getElem? a3))
        · exact absurd h ht
theorem findLaw_proven : FindLaw findFunction := by
  intro io name file
  have go : ∀ l e, Scanned (fun t => io.compile t file (cs "exec")) name file l e (scan (fun t => io.compile t file (cs "exec")) name file e 1 0 [] l) := fun l e =>
    scan_ok _ name file e l [] 0 [] (.inl ⟨rfl, fun _ h => nomatch h⟩) fun _ _ _ _ h => absurd h (Nat.not_lt_zero _)
  unfold findFunction; dsimp only
  refine ⟨fun e h => by rw [h], fun l e h => by rw [h]; exact go l e, fun h => ⟨fun k => by rw [h]; exact if_pos k, fun k => ⟨_, linesOf_ok _ _ (Nat.le_refl _), ?_⟩⟩⟩
  rw [h]; dsimp only; rw [if_neg k]; exact go _ none

/-- `_rstr.__repr__` (:178-179) gives the object itself; objects are numbers. -/
def rstrRepr (self : Nat) : Nat := self
/-- `set_default_backend` (:364-369): the new value of the global `_default_backend`, or the exception; `get_default_backend` (:372-374) -/
def setBackend (b : T) (cur : T) : Except E Unit × T := if b ≠ cs "settrace" ∧ b ≠ cs "monitoring" then (.error (err "ValueError" (cs "Invalid backend: " ++ b)), cur) else (.ok (), b)
def getBackend (cur : T) : T × T := (cur, cur)
/-- set takes one of two names, and the next get gives it; another text is a ValueError, and the backend stays. get changes nothing. -/
def BackendLaw (se : T → T → Except E Unit × T) (ge : T → T × T) (rr : Nat → Nat) : Prop := ∀ b cur : T,
  (b = cs "settrace" ∨ b = cs "monitoring" → se b cur = (.ok (), b)) ∧ (b ≠ cs "settrace" → b ≠ cs "monitoring" → se b cur = (.error ⟨"ValueError", [.s (cs "Invalid backend: " ++ b)]⟩, cur)) ∧ ge cur = (cur, cur) ∧ ∀ o, rr o = o
theorem backendLaw_proven : BackendLaw setBackend getBackend rstrRepr := fun b cur =>
  ⟨fun h => if_neg fun ⟨h1, h2⟩ => h.elim h1 h2, fun h1 h2 => if_pos ⟨h1, h2⟩, rfl, fun _ => rfl⟩
end PyLean.TextLibs.Pdb
