import PyLean.TextLibs.Tb.FrameText

/-!
`TracebackException._find_keyword_typos`, Lib/traceback.py:1416-1518: a keyword that makes the source of a SyntaxError compile, put in the place of a name. The tokenizer, the
compiler, the search for close words, and the file system are parameters.
-/

namespace PyLean.TextLibs.Tb

open PyLean PyLean.CoreLibs.Cli

/-- The attributes that are read. `lineno` is `int()` of the text that `__init__` stores; `info` is `_exc_metadata`, `(line, offset, source)` or something false. -/
structure TypoIn where
  isSyntax : Bool
  msg : T
  info : Option (Int × Int × Option T)
  lineno : Option Int
  filename : Option T
  text : Option T
structure Tok where
  isName : Bool
  string : T
  line0 : Int
  col0 : Nat
  line1 : Int
  col1 : Nat
  line : T
/-- `text`, `offset`, `end_offset`, `lineno`, `end_lineno` and `msg` are set to these. -/
structure Fix where
  text : T
  offset : Int
  endOffset : Int
  lineno : Int
  endLineno : Int
  msg : T
  deriving DecidableEq
structure Tools where
  keywords : List T
  /-- `_suggestions._generate_suggestions(keyword.kwlist, _)`, None if there is no such module -/
  suggest : Option (T → Py (Option T))
  /-- `difflib.get_close_matches(_, keyword.kwlist, n=3, cutoff=0.5)` -/
  close : T → Py (List T)
  /-- The text of a file, None after an Exception. -/
  read : T → Option T
  /-- `codeop.compile_command(_, symbol="exec", flags=codeop.PyCF_ONLY_AST)` -/
  compile : T → Py Unit
  /-- The tokens, and the exception that ends them, if any. -/
  tokens : T → List Tok × Option PyExc

def contains (p t : T) : Bool := (List.range (t.length + 1)).any fun i => p.isPrefixOf (t.drop i)
structure Start where
  code : T
  line : Int
  endLine : Int
  fromFile : Bool
/-- :1417-1449: the source, if there is something to search. -/
def begin_ (w : Tools) (x : TypoIn) : Py (Option Start) :=
  if x.isSyntax = false then .error (.assertionError "")
  else if x.msg ≠ cs "invalid syntax" ∧ contains (cs "Perhaps you forgot a comma") x.msg = false then .ok none
  else match x.info with
  | none => .ok none
  | some (line, _, source) => do
    let stop := x.lineno.getD 0
    let own : Py (List T) := match x.text with | some t => .ok (lines t) | none => .error (.named "AttributeError" "'NoneType' object has no attribute 'splitlines'")
    let (ls, line, stop, file) ← match source with
      | some s => pure (lines s, line, stop, false)
      | none => match x.filename with
        | none | some [] => do pure (← own, line, stop, false)
        | some f => match w.read f with
          | some t => pure (lines t, line, stop, true)
          | none => do pure (← own, 0, 1, false)
    let code ← dedent (join ((before ls stop).drop (if line > 0 then line - 1 else 0 : Int).toNat))
    return some ⟨code, line, stop, file⟩
/-- :1469-1478: a token that counts. -/
def counts (w : Tools) (s : Start) (t : Tok) : Bool :=
  t.isName && !(s.fromFile && t.line0 + s.line != (if s.line = 0 then s.endLine else s.endLine + 1)) && !(w.keywords.contains t.string)
/-- :1486-1493 -/
def matchesOf (w : Tools) (name : T) : Py (List T) := do
  let first ← match w.suggest with
    | none => pure []
    | some f => do match ← f name with | none | some [] => pure [] | some x => pure [x]
  return (first ++ (← w.close name)).take 3
/-- :1494-1518: one word in the place of the token; None if the source still has a SyntaxError. -/
def attempt (w : Tools) (ls : List T) (t : Tok) (x : T) : Py (Option Fix) := do
  let l ← getI ls (t.line0 - 1)
  let l := l.take t.col0 ++ x ++ l.drop (max t.col0 t.col1)
  let k := (if t.line0 - 1 < 0 then t.line0 - 1 + ls.length else t.line0 - 1).toNat
  match w.compile (join (ls.set k l)) with
  | .error e => if isA "SyntaxError" e = true then return none else .error e
  | .ok _ => return some ⟨t.line, t.col0 + 1, t.col1 + 1, t.line0, t.line1, cs "invalid syntax. Did you mean '" ++ x ++ cs "'?"⟩
def tryWords (w : Tools) (ls : List T) (t : Tok) : List T → Py (Option Fix)
  | [] => .ok none
  | x :: r => if x = [] ∨ x = t.string then tryWords w ls t r else do
    match ← attempt w ls t x with
    | some f => return some f
    | none => tryWords w ls t r
def tokenLoop (w : Tools) (s : Start) (ls : List T) (fin : Option PyExc) : Nat → List Tok → Py (Option Fix)
  | _, [] => match fin with | some e => .error e | none => .ok none
  | n, t :: r => if counts w s t = false then tokenLoop w s ls fin n r else match n with
    | 0 => .ok none
    | n + 1 => do
      let ms ← matchesOf w t.string
      match ← tryWords w ls t ms with
      | some f => return some f
      | none => tokenLoop w s ls fin n r
/-- `_find_keyword_typos()`, :1416-1518; None if no attribute is changed. -/
def findTypos (w : Tools) (x : TypoIn) : Py (Option Fix) := do
  match ← begin_ w x with
  | none => return none
  | some s =>
    if s.code.length > 1024 then return none
    else match w.compile s.code with
    | .ok _ => return none
    | .error e => if isA "SyntaxError" e = false then .error e else
      let t := w.tokens s.code
      tokenLoop w s (lines s.code) t.2 10 t.1

/-! ### The statement -/

/-- Everything that is tried, in order: for each of the first ten tokens that count, its words but for the empty one and the name itself. Then, if there are no more than ten, what the
tokenizer raises. -/
def Trials (w : Tools) (s : Start) (ls : List T) (toks : List Tok) (fin : Option PyExc) : List (Py (Option Fix)) :=
  let l := toks.filter (counts w s)
  (l.take 10).flatMap (fun t => match matchesOf w t.string with
    | .error e => [.error e]
    | .ok ms => (ms.filter fun x => x ≠ [] ∧ x ≠ t.string).map (attempt w ls t)) ++ if l.length > 10 then [] else match fin with | some e => [.error e] | none => []
/-- The first of them that is no failure: a word with which the source compiles, or an exception. -/
def firstHit (l : List (Py (Option Fix))) : Py (Option Fix) := (l.find? fun r => match r with | .ok none => false | _ => true).getD (.ok none)
/-- Nothing without a message to improve or metadata, for a source of more than 1024 characters, or for one that compiles; else the first trial that is no failure. -/
def TypoSpec (w : Tools) (x : TypoIn) (r : Py (Option Fix)) : Prop :=
  match begin_ w x with
  | .error e => r = .error e
  | .ok none => r = .ok none
  | .ok (some s) => (s.code.length > 1024 → r = .ok none) ∧ (s.code.length ≤ 1024 → match w.compile s.code with
    | .ok _ => r = .ok none
    | .error e => r = if isA "SyntaxError" e = true then firstHit (Trials w s (lines s.code) (w.tokens s.code).1 (w.tokens s.code).2) else .error e)
def TyposExact : Prop := ∀ w x r, TypoSpec w x r ↔ r = findTypos w x

theorem hit_none (l : List (Py (Option Fix))) : firstHit (.ok none :: l) = firstHit l := rfl
theorem hit_some (f : Fix) (l : List (Py (Option Fix))) : firstHit (.ok (some f) :: l) = .ok (some f) := rfl
theorem hit_err (e : PyExc) (l : List (Py (Option Fix))) : firstHit (.error e :: l) = .error e := rfl
theorem words_hit (w : Tools) (ls : List T) (t : Tok) (rest : List (Py (Option Fix))) : ∀ ms,
    firstHit ((ms.filter fun x => x ≠ [] ∧ x ≠ t.string).map (attempt w ls t) ++ rest) = match tryWords w ls t ms with
      | .ok none => firstHit rest
      | r => r
  | [] => rfl
  | x :: r => by
    unfold tryWords
    by_cases h : x = [] ∨ x = t.string
    · have : (decide (x ≠ [] ∧ x ≠ t.string)) = false := by rcases h with h | h <;> simp [h]
      rw [List.filter_cons, this, if_pos h]
      exact words_hit w ls t rest r
    · have : (decide (x ≠ [] ∧ x ≠ t.string)) = true := by simpa [not_or] using h
      rw [List.filter_cons, this, if_neg h]
      simp only [if_true, List.map_cons, List.cons_append]
      cases attempt w ls t x with
      | error e => rfl
      | ok o => cases o with
        | some f => rfl
        | none => rw [hit_none]; exact words_hit w ls t rest r
theorem loop_hit (w : Tools) (s : Start) (ls : List T) (fin : Option PyExc) : ∀ n toks, tokenLoop w s ls fin n toks =
    firstHit (((toks.filter (counts w s)).take n).flatMap (fun t => match matchesOf w t.string with
      | .error e => [.error e]
      | .ok ms => (ms.filter fun x => x ≠ [] ∧ x ≠ t.string).map (attempt w ls t)) ++ if (toks.filter (counts w s)).length > n then [] else match fin with | some e => [.error e] | none => [])
  | n, [] => by cases n <;> cases fin <;> rfl
  | n, t :: r => by
    unfold tokenLoop
    by_cases h : counts w s t = false
    · rw [if_pos h, List.filter_cons, h]; exact loop_hit w s ls fin n r
    · rw [if_neg h, List.filter_cons, (by simpa using h : counts w s t = true)]
      cases n with
      | zero => simp [firstHit]
      | succ n =>
        simp only [if_true, List.take_succ_cons, List.flatMap_cons, List.length_cons, List.append_assoc, gt_iff_lt, Nat.add_lt_add_iff_right, bind, Except.bind]
        cases matchesOf w t.string with
        | error e => rfl
        | ok ms =>
          dsimp only
          rw [words_hit]
          cases tryWords w ls t ms with
          | error e => rfl
          | ok o => cases o with
            | some f => rfl
            | none => exact loop_hit w s ls fin n r
theorem typos_proven : TyposExact := by
  intro w x r
  unfold TypoSpec findTypos
  cases begin_ w x with
  | error e => exact Iff.rfl
  | ok o => cases o with
    | none => exact Iff.rfl
    | some s =>
      simp only [bind, Except.bind]
      by_cases h : s.code.length > 1024
      · have h' : ¬ s.code.length ≤ 1024 := by omega
        simp only [h, h', if_true, forall_const, false_implies, and_true]; exact Iff.rfl
      · have h' : s.code.length ≤ 1024 := by omega
        simp only [h, h', if_false, forall_const, false_implies, true_and]
        cases w.compile s.code with
        | ok u => exact Iff.rfl
        | error e =>
          have hh := loop_hit w s (lines s.code) (w.tokens s.code).2 10 (w.tokens s.code).1
          cases hs : isA "SyntaxError" e with
          | false => dsimp only; rw [if_neg (by rw [hs]; decide), if_pos hs]
          | true => dsimp only; rw [if_pos hs, if_neg (by rw [hs]; decide), hh]; exact Iff.rfl

/-! ### Other functions -/

/-- `improt x`: the word import makes it compile. -/
def wT (words : List T) (good : T) : Tools :=
  { keywords := [cs "import", cs "for"], suggest := none, close := fun _ => .ok words, read := fun _ => none, compile := fun t => if t = good then .ok () else .error (.named "SyntaxError" "x"),
    tokens := fun _ => ([⟨true, cs "improt", 1, 0, 1, 6, cs "improt x"⟩, ⟨true, cs "x", 1, 7, 1, 8, cs "improt x"⟩], none) }
def xT : TypoIn := ⟨true, cs "invalid syntax", some (1, 0, some (cs "improt x")), some 1, none, none⟩
/-- Never a word; the first word without a look whether it compiles; also for another message; only the first name. -/
theorem typos_wrong : ¬(∀ w x, TypoSpec w x (.ok none)) ∧ ¬(∀ w x, TypoSpec w x (findTypos { w with compile := fun t => if t = cs "improt x" then w.compile t else .ok () } x)) ∧
    ¬(∀ w x, TypoSpec w x (findTypos w { x with msg := cs "invalid syntax" })) ∧ ¬(∀ w x, TypoSpec w x (findTypos { w with tokens := fun t => ((w.tokens t).1.take 1, none) } x)) := by
  have key : ∀ w x r, r ≠ findTypos w x → ¬TypoSpec w x r := fun w x r hr h => hr ((typos_proven w x r).1 h)
  exact ⟨fun h => key (wT [cs "import"] (cs "import x")) xT _ (by decide +kernel) (h _ _), fun h => key (wT [cs "for", cs "import"] (cs "import x")) xT _ (by decide +kernel) (h _ _),
    fun h => key (wT [cs "import"] (cs "import x")) { xT with msg := cs "other" } _ (by decide +kernel) (h _ _), fun h => key (wT [cs "for"] (cs "improt for")) xT _ (by decide +kernel) (h _ _)⟩
end PyLean.TextLibs.Tb
