import PyLean.CoreLibs.InspectMod.Files

/-! Lib/inspect.py, CPython 3.15.2: `getcomments`, :1040-1083, and `BlockFinder`, `getblock`, :1085-1163. -/

namespace PyLean.CoreLibs.InspectMod

open PyLean PyLean.CoreLibs.Cli
set_option linter.unusedSimpArgs false

/-! ### Comments -/

section
variable (space : Nat → Bool)
def lws (l : PStr) : PStr := l.dropWhile space
def strip_ (l : PStr) : PStr := ((lws space l).reverse.dropWhile space).reverse
def sharp (l : PStr) : Bool := l.head? = some 35
/-- `while start < len(lines) and lines[start].strip() in ('', '#')`, on the lines from `start` on; `while end < len(lines) and lines[end][:1] == '#'`. -/
def skipLines : List PStr → List PStr
  | [] => []
  | l :: r => if strip_ space l = [] ∨ strip_ space l = [35] then skipLines r else l :: r
def takeSharp : List PStr → List PStr
  | [] => []
  | l :: r => if sharp l then expand 0 l :: takeSharp r else []
/-- :1052-1063. -/
def topComments (l : List PStr) : Option PStr :=
  match skipLines space (match l with | [] => [] | f :: r => if (cs "#!").isPrefixOf f then r else f :: r) with
  | [] => none
  | f :: r => if sharp f then some (join [] (takeSharp (f :: r))) else none
/-- :1073-1077, over the lines above, the nearest first. -/
def above (ind : Nat) : List PStr → List PStr → List PStr
  | [], acc => acc
  | l :: r, acc => if sharp (lws space (expand 0 l)) ∧ indentsize space l = ind then above ind r (lws space (expand 0 l) :: acc) else acc
/-- `while comments and comments[0].strip() == '#'`, and the same at the end. -/
def dropBare : List PStr → List PStr
  | [] => []
  | l :: r => if strip_ space l = [35] then dropBare r else l :: r
/-- :1066-1083, with `up` the lines above the first one, the nearest first. -/
def nearComments (ind : Nat) : List PStr → Option PStr
  | [] => none
  | l :: r => if sharp (lws space l) ∧ indentsize space l = ind then some (join [] (dropBare space (dropBare space (above space ind r [lws space (expand 0 l)])).reverse).reverse) else none
/-- What is made of the lines and the number of the first one. -/
def commentsOf (module : Bool) (l : List PStr) (n : Int) : Except (Exc U) (Option PStr) :=
  if module then .ok (topComments space l)
  else if n > 0 then match l[n.toNat]? with
    | none => .error (.py "IndexError" (cs "list index out of range"))
    | some f => .ok (nearComments space (indentsize space f) (l.take n.toNat).reverse)
  else .ok none
def bare (l : PStr) : Bool := strip_ space l = [35]
/-- For a module: the lines from the first that is neither blank nor a bare `#`, without a first line `#!`, as long as they begin with `#`, their tabs expanded. Else: the lines directly above that are comments with the same indent as the first line, their indent
taken away, without the bare `#` lines at both ends. None if there is no such line. -/
def CommentsIs (i : Bool × List PStr × Int) (r : Except (Exc U) (Option PStr)) : Prop :=
  let l := i.2.1
  (i.1 = true → let c := (l.drop (if ∃ f, l.head? = some f ∧ cs "#!" <+: f then 1 else 0)).dropWhile (fun x => decide (strip_ space x = [] ∨ bare space x = true)) |>.takeWhile sharp
    r = .ok (if c = [] then none else some (c.map (expand 0)).flatten)) ∧
  (i.1 = false → i.2.2 ≤ 0 → r = .ok none) ∧
  (i.1 = false → 0 < i.2.2 → (l.length ≤ i.2.2.toNat → r = .error (.py "IndexError" (cs "list index out of range"))) ∧ ∀ f, l[i.2.2.toNat]? = some f →
    let same (x : PStr) : Prop := indentsize space x = indentsize space f
    match (l.take i.2.2.toNat).reverse with
    | [] => r = .ok none
    | a :: up => (¬ (sharp (lws space a) = true ∧ same a) → r = .ok none) ∧ (sharp (lws space a) = true ∧ same a →
        let c := ((a :: up.takeWhile fun x => decide (sharp (lws space (expand 0 x)) = true ∧ same x)).reverse.map fun x => lws space (expand 0 x)).dropWhile (bare space)
        r = .ok (some (c.reverse.dropWhile (bare space)).reverse.flatten)))
theorem skip_eq : ∀ l, skipLines space l = l.dropWhile fun x => decide (strip_ space x = [] ∨ bare space x = true)
  | [] => rfl
  | l :: r => by unfold skipLines; rw [List.dropWhile_cons, skip_eq r]; by_cases h : strip_ space l = [] ∨ strip_ space l = [35] <;> simp [h, bare]
theorem takeSharp_eq : ∀ l, takeSharp l = (l.takeWhile sharp).map (expand 0)
  | [] => rfl
  | l :: r => by unfold takeSharp; rw [List.takeWhile_cons, takeSharp_eq r]; cases sharp l <;> simp
theorem dropBare_eq : ∀ l, dropBare space l = l.dropWhile (bare space)
  | [] => rfl
  | l :: r => by unfold dropBare; rw [List.dropWhile_cons, dropBare_eq r]; by_cases h : strip_ space l = [35] <;> simp [h, bare]
theorem above_eq (ind : Nat) : ∀ l acc, above space ind l acc = ((l.takeWhile fun x => decide (sharp (lws space (expand 0 x)) = true ∧ indentsize space x = ind)).reverse.map fun x => lws space (expand 0 x)) ++ acc
  | [], acc => rfl
  | l :: r, acc => by
    unfold above; rw [List.takeWhile_cons]
    by_cases h : sharp (lws space (expand 0 l)) = true ∧ indentsize space l = ind
    · rw [if_pos h, above_eq ind r]; simp [h]
    · rw [if_neg h]; simp only [h, decide_false]; rfl
theorem comments_is (i : Bool × List PStr × Int) (r : Except (Exc U) (Option PStr)) : CommentsIs space i r ↔ r = commentsOf space i.1 i.2.1 i.2.2 := by
  rcases i with ⟨m, l, n⟩
  unfold CommentsIs commentsOf
  dsimp only
  cases m with
  | true =>
    simp only [true_implies, Bool.true_eq_false, false_implies, and_true, if_true]
    have e : (l.drop (if ∃ f, l.head? = some f ∧ cs "#!" <+: f then 1 else 0)) = match l with | [] => [] | f :: r => if (cs "#!").isPrefixOf f then r else f :: r := by
      cases l with
      | nil => simp
      | cons f r => by_cases h : cs "#!" <+: f <;> simp [h]
    rw [e, ← skip_eq]
    unfold topComments
    generalize skipLines space _ = c
    cases c with
    | nil => simp
    | cons f r =>
      dsimp only
      by_cases h : sharp f = true
      · rw [if_pos h, flat_join, takeSharp_eq, if_neg (by simp [List.takeWhile_cons, h])]
      · rw [if_neg h, if_pos (by simp [List.takeWhile_cons, h])]
  | false =>
    simp only [Bool.false_eq_true, false_implies, true_implies, true_and, if_false]
    by_cases hn : 0 < n
    · have hn' : ¬ n ≤ 0 := by omega
      simp only [hn, hn', false_implies, true_implies, true_and, if_true, gt_iff_lt]
      cases hf : l[n.toNat]? with
      | none => have := List.getElem?_eq_none_iff.1 hf; simp [this]
      | some f =>
        have : ¬ l.length ≤ n.toNat := fun h => by rw [List.getElem?_eq_none_iff.2 h] at hf; simp at hf
        simp only [this, false_implies, true_and, Option.some.injEq, forall_eq']
        cases (l.take n.toNat).reverse with
        | nil => simp [nearComments]
        | cons a up =>
          dsimp only
          unfold nearComments
          dsimp only
          by_cases h : sharp (lws space a) = true ∧ indentsize space a = indentsize space f
          · simp only [h, and_self, not_true_eq_false, false_implies, true_implies, true_and, if_true]
            rw [flat_join, dropBare_eq, dropBare_eq, above_eq, List.reverse_cons, List.map_append]
            rfl
          · rw [if_neg h]; exact ⟨fun H => H.1 h, fun H => ⟨fun _ => H, fun h' => absurd h' h⟩⟩
    · have hn' : n ≤ 0 := by omega
      simp [hn, hn']
end
section
variable {ω U β : Type} [DecidableEq U] (W : F ω U)
def giveE {A : Type} (r : Except (Exc U) A) : M ω U A := fun s => (r, s)
/-- `getcomments`, :1040-1083. -/
def getcomments (o : U) : M ω U (Option PStr) := do
  match ← tryX (do pure (some (← findsource W o))) fun e => if W.isOT e then some (pure none) else none with
  | none => pure none
  | some r => do
    let m ← isA W.toI .module o
    giveE (commentsOf W.space m r.1 r.2)
def GetcommentsIs (o : U) (s : ω) (R : Out (Exc U) ω β) (k : Option PStr → ω → Prop) : Prop :=
  Tries (findsource W o s) (fun r s => Inst W.toI R o .module (fun m s => ∃ c, CommentsIs W.space (m, r) c ∧ match c with | .ok c => k c s | .error e => R = (.error e, s)) s) fun e s => if W.isOT e then k none s else R = (.error e, s)
theorem getcommentsE : Only (GetcommentsIs W) (getcomments W) := only fun o s R k => by
  unfold GetcommentsIs getcomments Inst isA
  rw [then_bind, then_caught]
  refine tries_congr (fun r s => ?_) fun e s => ?_
  · dsimp only
    rw [then_bind]; refine then_congr fun m s => ?_
    simp only [comments_is, exists_eq_left, giveE]
    cases commentsOf W.space m r.1 r.2
    · dsimp only; exact (then_error ..).symm
    · dsimp only; exact (then_ok ..).symm
  · dsimp only; rw [then_pure]
end

/-! ### Blocks -/

/-- The kinds of a token that matter. -/
inductive Tk where | indent | dedent | comment | nl | newline | other
  deriving DecidableEq, Repr
/-- The type, the text, the row and column of the start, the column of the end. -/
structure Tok where
  kind : Tk
  text : PStr
  row : Nat
  col : Nat
  ecol : Nat
/-- `BlockFinder.__init__`, :1089-1096. -/
structure BF where
  indent : Int := 0
  singleline : Bool := false
  started : Bool := false
  passline : Bool := false
  indecorator : Bool := false
  last : Nat := 1
  body : Option Nat := none
  deriving DecidableEq
/-- `BlockFinder.tokeneater`, :1098-1144; the second part is whether EndOfBlock is raised. -/
def eat (b : BF) (t : Tok) : BF × Bool :=
  if ¬ b.started ∧ ¬ b.indecorator then
    let b := if t.kind = .indent ∨ t.kind = .comment ∨ t.kind = .nl then b else if t.text = cs "async" then b else if t.text = cs "@" then { b with indecorator := true }
      else { b with singleline := t.text ≠ cs "def" ∧ t.text ≠ cs "class", started := true }
    ({ b with passline := true }, false)
  else if t.kind = .newline then
    let b := { b with passline := false, last := t.row }
    if b.singleline then (b, true) else (if b.indecorator then { b with indecorator := false } else b, false)
  else if b.passline then (b, false)
  else if t.kind = .indent then
    let b := if b.body = none ∧ b.started then { b with body := some t.ecol } else b
    ({ b with indent := b.indent + 1, passline := true }, false)
  else if t.kind = .dedent then ({ b with indent := b.indent - 1 }, b.indent - 1 ≤ 0)
  else if t.kind = .comment then (match b.body with | some c => if t.col ≥ c then { b with last := t.row } else b | none => b, false)
  else if b.indent = 0 ∧ t.kind ≠ .nl then (b, true) else (b, false)
/-- How the tokens end: they do; an IndentationError; a SyntaxError whose text has "unmatched" in it; any other exception, such as another SyntaxError or a TokenError. -/
inductive End where | done | indentation | unmatched | other (e : PStr)
/-- The loop of `getblock`, :1149-1163; `lt` is the last token. -/
def blockLoop (e : End) : List Tok → BF → Option Tok → Except PStr BF
  | t :: l, b, _ => let r := eat b t; if r.2 then .ok r.1 else blockLoop e l r.1 (some t)
  | [], b, lt => match e with
    | .done | .indentation => .ok b
    | .other m => .error m
    | .unmatched => match lt with
      | none => .error (cs "unbound")
      | some t => .ok (eat b { t with kind := .newline }).1
def getblock (l : List PStr) (toks : List Tok) (e : End) : Except PStr (List PStr) := match blockLoop e toks {} none with | .ok b => .ok (l.take b.last) | .error m => .error m

/-- `eat` in the words of the state: before the start, in a decorator, in a line that is passed, and in the block. -/
def EatIs (b : BF) (t : Tok) (r : BF × Bool) : Prop :=
  let quiet := t.kind = .indent ∨ t.kind = .comment ∨ t.kind = .nl ∨ t.text = cs "async"
  let before := b.started = false ∧ b.indecorator = false
  (before → r.2 = false ∧ r.1 = { b with
    passline := true, indecorator := decide (¬ quiet ∧ t.text = cs "@"), started := decide (¬ quiet ∧ t.text ≠ cs "@"), singleline := if ¬ quiet ∧ t.text ≠ cs "@" then decide (t.text ≠ cs "def" ∧ t.text ≠ cs "class") else b.singleline }) ∧
  (¬ before → t.kind = .newline → r.2 = b.singleline ∧ r.1 = { b with passline := false, last := t.row, indecorator := b.indecorator && b.singleline }) ∧
  (¬ before → t.kind ≠ .newline → b.passline = true → r = (b, false)) ∧
  (¬ before → b.passline = false → match t.kind with
    | .newline => True
    | .indent => r = ({ b with body := if b.body = none ∧ b.started = true then some t.ecol else b.body, indent := b.indent + 1, passline := true }, false)
    | .dedent => r = ({ b with indent := b.indent - 1 }, decide (b.indent ≤ 1))
    | .comment => r = ({ b with last := if ∃ c, b.body = some c ∧ c ≤ t.col then t.row else b.last }, false)
    | .nl => r = (b, false)
    | .other => r = (b, decide (b.indent = 0)))
theorem eatE (b : BF) (t : Tok) (r : BF × Bool) : EatIs b t r ↔ r = eat b t := by
  rcases b with ⟨i, sl, st, pl, de, la, bo⟩
  rcases t with ⟨k, x, ro, co, ec⟩
  rcases r with ⟨r1, r2⟩
  unfold EatIs eat
  have d : decide (i ≤ 1) = decide (i - 1 ≤ 0) := by congr 1; exact propext (by omega)
  cases st <;> cases de <;> cases k <;> cases pl <;> cases sl <;> cases bo <;> simp [Prod.ext_iff, and_comm, d] <;> (repeat' split) <;> simp_all [and_comm]
end PyLean.CoreLibs.InspectMod
