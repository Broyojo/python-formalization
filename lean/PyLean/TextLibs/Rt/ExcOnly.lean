import PyLean.TextLibs.Tb.Format
import PyLean.TextLibs.Rt.Val

/-! `TracebackException.format_exception_only` (Lib/traceback.py:1357-1414) on every exception: the whole text that it gives. -/

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace PyLean.TextLibs.Rt.Eo

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Tb

/-- An object with what `str()` and `repr()` give; none: they raise. -/
structure Ob where
  str : Option T
  repr : Option T
  deriving DecidableEq
/-- `__notes__`: None, a list or a tuple, or another object (a str or bytes too) -/
inductive Notes where
  | none | seq (l : List Ob) | other (o : Ob)
  deriving DecidableEq
/-- A `TracebackException`: `exc_type_str` (None without a type), `_str`, what `_format_syntax_error` yields if it is a SyntaxError, the notes and the nested exceptions of a group -/
inductive E where
  | mk (typ : Option T) (str : T) (syn : Option (List T)) (notes : Notes) (exs : List E)
mutual
def eqE : E → E → Bool | .mk a b c d l, .mk a' b' c' d' l' => a == a' && b == b' && c == c' && decide (d = d') && eqEs l l'
def eqEs : List E → List E → Bool | [], [] => true | a :: l, b :: m => eqE a b && eqEs l m | _, _ => false
end
mutual
theorem eqE_iff : ∀ a b, eqE a b = true ↔ a = b
  | .mk a b c d l, .mk a' b' c' d' l' => by simp [eqE, eqEs_iff l, and_assoc]
theorem eqEs_iff : ∀ a b, eqEs a b = true ↔ a = b
  | [], b => by cases b <;> simp [eqEs]
  | a :: l, b => by cases b <;> simp [eqEs, eqE_iff a, eqEs_iff l]
end
/-- The colours -/
structure Theme where
  typ : T
  message : T
  note : T
  reset : T

/-! ### What is written -/

def lines : T → List T
  | [] => [[]]
  | c :: t => if c = 10 then [] :: lines t else match lines t with | l :: r => (c :: l) :: r | [] => [[c]]
/-- `lines` cuts a text at its line feeds. -/
def LinesOk : Prop := ∀ t, [10].intercalate (lines t) = t ∧ ∀ l ∈ lines t, 10 ∉ l
def blank3 : T := [32, 32, 32]
def noteLines (th : Theme) (t : T) : List T := (lines t).map fun l => th.note ++ l ++ th.reset ++ [10]
def finalText (th : Theme) (typ str : T) : T := th.typ ++ typ ++ th.reset ++ if str = [] then [] else cs ": " ++ th.message ++ str ++ th.reset
def Ob.noteText (o : Ob) : T := o.str.getD (cs "<note str() failed>")
def Ob.otherText (o : Ob) : T := o.repr.getD (cs "<__notes__ repr() failed>")
def Notes.block (th : Theme) : Notes → List T
  | .none => []
  | .seq l => l.flatMap fun o => noteLines th o.noteText
  | .other o => noteLines th o.otherText
/-- The pieces of an exception that is not nested: without a type None and the text; else the type and the text, line by line, or the pieces of a SyntaxError; the lines of the notes; and, if groups are shown, the pieces of the exceptions in it, each behind three blanks -/
def E.block (th : Theme) (group : Bool) : E → List T
  | .mk none str _ _ _ => [finalText th (cs "None") str ++ [10]]
  | .mk (some typ) str syn notes exs => syn.getD ((lines (finalText th typ str)).map (· ++ [10])) ++ (notes.block th ++ if group = true then blocks exs else [])
where blocks : List E → List T | [] => [] | x :: r => (block th group x).map (blank3 ++ ·) ++ blocks r
def Notes.big : Notes → Nat | .none => 0 | .seq l => (l.map fun o => 2 + o.noteText.length).sum | .other o => 2 + o.otherText.length
/-- More than the number of the pieces and objects in it -/
def E.big (th : Theme) : E → Nat
  | .mk typ str syn notes exs => 9 + (finalText th (typ.getD []) str).length + (syn.getD []).length + notes.big + (exs.length + bigs exs)
where bigs : List E → Nat | [] => 0 | x :: r => big th x + bigs r

/-! ### The world -/

inductive F where
  | none | bool (b : Bool) | int (n : Int) | str (t : T) | lst (l : List F) | it (k : Nat) | exc (e : E) | ob (o : Ob) | notes (l : List Ob) | theme (b : Bool) | name (n : String)
mutual
def eqF : F → F → Bool
  | .none, .none => true
  | .bool a, .bool b => a == b | .int a, .int b => a == b | .str a, .str b => a == b | .it a, .it b => a == b | .ob a, .ob b => decide (a = b) | .notes a, .notes b => decide (a = b) | .theme a, .theme b => a == b | .name a, .name b => a == b
  | .exc a, .exc b => eqE a b | .lst a, .lst b => eqFs a b
  | _, _ => false
def eqFs : List F → List F → Bool | [], [] => true | a :: l, b :: m => eqF a b && eqFs l m | _, _ => false
end
mutual
theorem eqF_iff : ∀ a b, eqF a b = true ↔ a = b
  | .none, b | .bool _, b | .int _, b | .str _, b | .it _, b | .ob _, b | .notes _, b | .theme _, b | .name _, b => by cases b <;> simp [eqF]
  | .exc e, b => by cases b <;> simp [eqF, eqE_iff e]
  | .lst l, b => by cases b <;> simp [eqF, eqFs_iff l]
theorem eqFs_iff : ∀ a b, eqFs a b = true ↔ a = b
  | [], b => by cases b <;> simp [eqFs]
  | a :: l, b => by cases b <;> simp [eqFs, eqF_iff a, eqFs_iff l]
end
/-- The iterators and what has been yielded -/
structure Fs where
  its : Nat → List F
  top : Nat
  out : List F
abbrev Mf (α : Type) := M Fs α
def lost {α : Type} : Mf α := raise (.named "unmodelled" "")
def openF (l : List F) : Mf F := fun s => (.ok (.it s.top), { s with its := fun j => if j = s.top then l else s.its j, top := s.top + 1 })
def nextF : F → Mf (Option F)
  | .it k => fun s => match s.its k with | [] => (.ok .none, s) | v :: r => (.ok (some v), { s with its := fun j => if j = k then r else s.its j })
  | _ => lost
def yldF (v : F) : Mf Unit := fun s => (.ok (), { s with out := s.out ++ [v] })
section
variable (th : Bool → Theme)
def attrF (n : String) : F → Mf F
  | .theme b => match n with
    | "traceback" => pure (.theme b) | "type" => pure (.str (th b).typ) | "message" => pure (.str (th b).message) | "note" => pure (.str (th b).note) | "reset" => pure (.str (th b).reset)
    | _ => lost
  | .name f => if n = "__name__" then pure (.str (cs f)) else lost
  | .exc (.mk typ str syn notes exs) => match n with
    | "_have_exc_type" => pure (.bool typ.isSome) | "_str" => pure (.str str) | "exc_type_str" => pure (match typ with | some t => .str t | none => .none)
    | "_is_syntax_error" => pure (.bool syn.isSome) | "exceptions" => pure (.lst (exs.map .exc))
    | "__notes__" => pure (match notes with | .none => .none | .seq l => .notes l | .other o => .ob o)
    | _ => lost
  | _ => lost
def textF : F → Mf T | .str t => pure t | .none => pure (cs "None") | _ => lost
def truthF : F → Bool | .none => false | .bool b => b | .str t => !t.isEmpty | .lst l => !l.isEmpty | .notes l => !l.isEmpty | .int n => n != 0 | _ => true
/-- `func(value)`: `str` and `repr` of an object, `str` of a text -/
def apply (f v : F) : Mf F := match f, v with
  | .name "str", .str t => pure (.str t)
  | .name "str", .none => pure (.str (cs "None"))
  | .name "str", .ob o => match o.str with | some t => pure (.str t) | none => raise (.valueError "")
  | .name "repr", .ob o => match o.repr with | some t => pure (.str t) | none => raise (.valueError "")
  | _, _ => lost
def call0 (n : String) (a : List F) : Mf F := match n, a with
  | "_(_)", [f, v] => apply f v
  | "_ + _", [.str a, .str b] => pure (.str (a ++ b))
  | "_.split(_)", [.str t, .str [10]] => pure (.lst ((lines t).map .str))
  | "iter(_)", [.lst l] => openF l
  | "iter(_)", [.notes l] => openF (l.map .ob)
  | "_safe_get_theme(force_color=_)", [.bool true] => pure (.theme true)
  | "_safe_get_theme(force_no_color=_)", [.bool true] => pure (.theme false)
  | _, _ => lost
def testF (n : String) (a : List F) : Mf Bool := match n, a with
  | "isinstance(_, collections.abc.Sequence)", [.notes _] => pure true
  | "isinstance(_, collections.abc.Sequence)", [.none] => pure false
  /- a str or bytes is a sequence, another object none: the next test makes no difference between them -/
  | "isinstance(_, collections.abc.Sequence)", [.ob _] => pure true
  | "isinstance(_, (str, bytes))", [.notes _] => pure false
  | "isinstance(_, (str, bytes))", [.ob _] => pure true
  | _, _ => lost
def wOf (call : String → List F → Mf F) : World Fs F where
  none := .none
  bool := .bool
  int := .int
  str := .str
  tup := .lst
  lst := .lst
  typ _ := .name "type"
  sentinel := .name "_sentinel"
  builtinLimit := .name "BUILTIN_EXCEPTION_LIMIT"
  notImplemented := .name "NotImplemented"
  isNone x := eqF x .none
  same := eqF
  same_eq := eqF_iff
  attr := attrF th
  setattr _ _ _ := lost
  call := call
  num _ _ := lost
  test := testF
  truth v := pure (truthF v)
  text := textF
  next := nextF
  pair _ := lost
  triple _ := lost
  quad _ := lost
  isExc _ _ := false
/-- What a generator yields when it is run to its end, as a list -/
def collect (m : Mf Unit) : Mf F := fun s => match m { s with out := [] } with
  | (.ok _, s') => (.ok (.lst s'.out), { s' with out := s.out })
  | (.error e, s') => (.error e, { s' with out := s.out })
/-- `_safe_string` runs its body -/
def call1 (n : String) (a : List F) : Mf F := match n, a with
  | "_safe_string(_, _)", [v, .str what] => safeString (wOf th call0) (.name "str") v what none
  | "_safe_string(_, _, func=repr)", [v, .str what] => safeString (wOf th call0) (.name "str") v what (some (.name "repr"))
  | n, a => call0 n a
/-- and `_format_final_exc_line` and `_format_note` theirs -/
def call2 (k : Nat) (n : String) (a : List F) : Mf F := match n, a with
  | "_format_final_exc_line(_, _, colorize=_)", [t, v, c] => do return .str (← formatFinalExcLine (wOf th (call1 th)) t v none (some c))
  | "_format_final_exc_line(_, _, insert_final_newline=_, colorize=_)", [t, v, b, c] => do return .str (← formatFinalExcLine (wOf th (call1 th)) t v (some b) (some c))
  | "_format_note(_, _, _)", [t, i, c] => collect (formatNote (wOf th (call1 th)) k yldF t i c)
  | "_._format_syntax_error(_, colorize=_)", [.exc (.mk _ _ (some l) _ _), .str _, _] => pure (.lst (l.map .str))
  | n, a => call1 th n a
/-- and the method itself for a nested exception, at most `d` levels deep -/
def wF (k : Nat) : Nat → World Fs F
  | 0 => wOf th (call2 th k)
  | d + 1 => wOf th fun n a => match n, a with
    | "_.format_exception_only(show_group=_, _depth=_, colorize=_)", [.exc e, g, .int i, c] => collect (formatOnlyGen (wF k d) k yldF (.exc e) (some g) (some c) i.toNat)
    | n, a => call2 th k n a
end
/-- `f th k d e show_group colorize depth`: the generator, run to its end -/
abbrev OnlyFn := (Bool → Theme) → Nat → Nat → E → Option Bool → Option Bool → Nat → Mf Unit
def onlyReal : OnlyFn := fun th k d e group color depth => formatOnlyGen (wF th k d) k yldF (.exc e) (group.map .bool) (color.map .bool) depth
def pieces : List F → Option (List T) | [] => some [] | .str t :: r => (pieces r).map (t :: ·) | _ => none
/-- The text of what is yielded for an exception with the depth `depth` is that of the pieces of `E.block`, each behind `3 * depth` blanks. -/
def OnlyLaw (f : OnlyFn) : Prop := ∀ (th : Bool → Theme) (k d : Nat) (e : E) (group color : Option Bool) (depth : Nat) (s : Fs), e.big (th (color.getD false)) < k → e.big (th (color.getD false)) < d →
  ∃ (s' : Fs) (l : List T), f th k d e group color depth s = (.ok (), s') ∧ s'.out = s.out ++ l.map .str ∧
    l.flatten = ((e.block (th (color.getD false)) (group.getD false)).map (List.replicate (3 * depth) 32 ++ ·)).flatten
def OnlyReal : Prop := OnlyLaw onlyReal ∧ LinesOk

theorem lines_ne (t : T) : lines t ≠ [] := by
  cases t with
  | nil => simp [lines]
  | cons c t => unfold lines; split; simp; split <;> simp
theorem linesOk : LinesOk := by
  intro t; induction t with
  | nil => exact ⟨rfl, by simp [lines]⟩
  | cons c t ih =>
    obtain ⟨a, b⟩ := ih
    unfold lines
    obtain ⟨x, r, e⟩ : ∃ x r, lines t = x :: r := by cases h : lines t with | nil => exact absurd h (lines_ne t) | cons x r => exact ⟨x, r, rfl⟩
    rw [e] at a b ⊢
    split
    · next h => subst h; exact ⟨by rw [← a]; simp [List.intercalate, List.intersperse], by intro l hl; rcases List.mem_cons.1 hl with rfl | h; simp; exact b l h⟩
    · next h => refine ⟨?_, ?_⟩
                · rw [← a]; cases r <;> simp [List.intercalate, List.intersperse]
                · intro l hl; rcases List.mem_cons.1 hl with rfl | h2
                  · intro h3; rcases List.mem_cons.1 h3 with h4 | h4; exact h h4.symm; exact b x (by simp) h4
                  · exact b l (by simp [h2])
theorem ends_flat : ∀ l : List T, l ≠ [] → (l.map (· ++ [10])).flatten = [10].intercalate l ++ [10]
  | [], h => absurd rfl h
  | [x], _ => by simp [List.intercalate]
  | x :: y :: l, _ => by rw [List.map_cons, List.flatten_cons, ends_flat (y :: l) (by simp)]; simp [List.intercalate, List.intersperse]
theorem lines_len (t : T) : (lines t).length ≤ t.length + 1 := by
  induction t with
  | nil => simp [lines]
  | cons c t ih => unfold lines; split; simpa using ih; split <;> (simp_all) <;> omega
theorem bk {α β : Type} {m : Mf α} {f : α → Mf β} {s s' : Fs} {a : α} (h : m s = (.ok a, s')) : (m >>= f) s = f a s' := by rw [bind_run, h]
section
variable {th : Bool → Theme} {c : String → List F → Mf F}
theorem for_nil {α : Type} {body : α → F → Mf α} {k n : Nat} {b : α} {s : Fs} (h : s.its k = []) : forX (wOf th c) body (.it k) (n + 1) b s = (.ok b, s) := by
  unfold forX; refine (bk (a := none) (s' := s) ?_).trans rfl
  show (match s.its k with | [] => _ | v :: r => _ : Out PyExc Fs (Option F)) = _; rw [h]
def popF (s : Fs) (k : Nat) (l : List F) : Fs := { s with its := fun j => if j = k then l else s.its j }
theorem for_cons {α : Type} {body : α → F → Mf α} {k n : Nat} {b b' : α} {s s' : Fs} {x : F} {l : List F} (h : s.its k = x :: l) (e : body b x (popF s k l) = (.ok b', s')) :
    forX (wOf th c) body (.it k) (n + 1) b s = forX (wOf th c) body (.it k) n b' s' := by
  rw [forX]; refine (bk (a := some x) (s' := popF s k l) ?_).trans ((bk e).trans rfl)
  show (match s.its k with | [] => _ | v :: r => _ : Out PyExc Fs (Option F)) = _; rw [h]; rfl
/-- A pass uses only iterators that are newer than `k`. -/
structure Later (s s' : Fs) (l : List T) : Prop where
  out : s'.out = s.out ++ l.map .str
  its : ∀ j < s.top, s'.its j = s.its j
  top : s.top ≤ s'.top
theorem Later.refl (s : Fs) : Later s s [] := ⟨by simp, fun _ _ => rfl, Nat.le_refl _⟩
theorem Later.trans {a b c : Fs} {l m} (h : Later a b l) (h' : Later b c m) : Later a c (l ++ m) :=
  ⟨by rw [h'.out, h.out]; simp, fun j hj => (h'.its j (Nat.lt_of_lt_of_le hj h.top)).trans (h.its j hj), Nat.le_trans h.top h'.top⟩
theorem open_run (l : List F) (s : Fs) : openF l s = (.ok (.it s.top), { s with its := fun j => if j = s.top then l else s.its j, top := s.top + 1 }) := rfl
theorem loopF {γ : Type} {mk : γ → F} {body : Unit → F → Mf Unit} {G : γ → List T} : ∀ (l : List γ) (n k : Nat) (s : Fs), (∀ x ∈ l, ∀ s, ∃ s', body () (mk x) s = (.ok (), s') ∧ Later s s' (G x)) → l.length < n → k < s.top → s.its k = l.map mk →
    ∃ s', forX (wOf th c) body (.it k) n () s = (.ok (), s') ∧ s'.out = s.out ++ (l.flatMap G).map .str ∧ (∀ j < s.top, j ≠ k → s'.its j = s.its j) ∧ s.top ≤ s'.top
  | [], n + 1, k, s, _, _, _, h => ⟨s, for_nil h, by simp, fun _ _ _ => rfl, Nat.le_refl _⟩
  | x :: l, n + 1, k, s, hb, hn, hk, h => by
    obtain ⟨s1, e1, o1, i1, t1⟩ := hb x (by simp) (popF s k (l.map mk))
    obtain ⟨s2, e2, o2, i2, t2⟩ := loopF l n k s1 (fun y hy => hb y (by simp [hy])) (by simpa using hn) (Nat.lt_of_lt_of_le hk t1) (by rw [i1 k hk]; simp [popF])
    refine ⟨s2, (for_cons h e1).trans e2, by rw [o2, o1]; simp [popF], fun j hj hjk => ?_, Nat.le_trans t1 t2⟩
    rw [i2 j (Nat.lt_of_lt_of_le hj t1) hjk, i1 j hj]; simp [popF, hjk]
  | l, 0, _, _, _, hn, _, _ => absurd hn (by omega)
/-- A whole `for x in l:` with a new iterator -/
theorem eachF {γ : Type} {mk : γ → F} {body : Unit → F → Mf Unit} {G : γ → List T} (l : List γ) (n : Nat) (s : Fs) (hb : ∀ x ∈ l, ∀ s, ∃ s', body () (mk x) s = (.ok (), s') ∧ Later s s' (G x)) (hn : l.length < n) :
    ∃ s', (do forX (wOf th c) body (← openF (l.map mk)) n () : Mf Unit) s = (.ok (), s') ∧ Later s s' (l.flatMap G) := by
  obtain ⟨s', e, o, i, t⟩ := loopF (th := th) (c := c) (mk := mk) (G := G) l n s.top { s with its := fun j => if j = s.top then l.map mk else s.its j, top := s.top + 1 } hb hn (Nat.lt_succ_self _) (by simp)
  exact ⟨s', (bk (open_run _ s)).trans e, o, fun j hj => by rw [i j (Nat.lt_succ_of_lt hj) (Nat.ne_of_lt hj)]; simp [Nat.ne_of_lt hj], Nat.le_trans (Nat.le_succ _) t⟩
/-- `yield from` a list of texts -/
theorem fromF (hc : ∀ l, c "iter(_)" [.lst l] = openF l) (l : List T) (n : Nat) (s : Fs) (hn : l.length < n) : ∃ s', yieldFrom (wOf th c) n yldF (.lst (l.map .str)) s = (.ok (), s') ∧ Later s s' l := by
  have h := eachF (th := th) (c := c) (mk := .str) (body := fun _ x => yldF x) (G := fun x => [x]) l n s (fun x _ s => ⟨_, rfl, ⟨rfl, fun _ _ => rfl, Nat.le_refl _⟩⟩) hn
  rw [show l.flatMap (fun x => [x]) = l by simp] at h
  unfold yieldFrom; rw [show (wOf th c).call "iter(_)" [.lst (l.map .str)] = openF (l.map .str) from hc _]; exact h
/-- `[f(l) for l in texts]` -/
theorem mapF (hc : ∀ l, c "iter(_)" [.lst l] = openF l) {f : F → Mf F} {g : T → T} (hf : ∀ t s, f (.str t) s = (.ok (.str (g t)), s)) (l : List T) (n : Nat) (s : Fs) (hn : l.length < n) :
    ∃ s', mapX (wOf th c) n (.lst (l.map .str)) f s = (.ok (l.map fun t => .str (g t)), s') ∧ Later s s' [] := by
  have key : ∀ (l : List T) (n k : Nat) (b : List F) (s : Fs), l.length < n → s.its k = l.map .str → k < s.top →
      ∃ s', forX (wOf th c) (fun l x => do return l ++ [← f x]) (.it k) n b s = (.ok (b ++ l.map fun t => .str (g t)), s') ∧ s'.out = s.out ∧ (∀ j, j ≠ k → s'.its j = s.its j) ∧ s'.top = s.top := by
    intro l; induction l with
    | nil => intro n k b s hn h _; obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩; exact ⟨s, by rw [for_nil h]; simp, rfl, fun _ _ => rfl, rfl⟩
    | cons t l ih =>
      intro n k b s hn h hk; obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      obtain ⟨s2, e2, o2, i2, t2⟩ := ih n k (b ++ [.str (g t)]) (popF s k (l.map .str)) (by simpa using hn) (by simp [popF]) hk
      refine ⟨s2, (for_cons (b' := b ++ [.str (g t)]) h ((bk (hf t _)).trans rfl)).trans (by rw [e2]; simp), o2, fun j hj => by rw [i2 j hj]; simp [popF, hj], t2⟩
  obtain ⟨s', e, o, i, t⟩ := key l n s.top [] { s with its := fun j => if j = s.top then l.map .str else s.its j, top := s.top + 1 } hn (by simp) (Nat.lt_succ_self _)
  refine ⟨s', ?_, by rw [o]; simp, fun j hj => by rw [i j (Nat.ne_of_lt hj)]; simp [Nat.ne_of_lt hj], by rw [t]; exact Nat.le_succ _⟩
  unfold mapX; rw [show (wOf th c).call "iter(_)" [.lst (l.map .str)] = openF (l.map .str) from hc _]
  exact (bk (open_run _ s)).trans e
theorem allF : ∀ (l : List T) (s : Fs), ∃ s', yieldAll yldF (l.map .str) s = (.ok (), s') ∧ Later s s' l
  | [], s => ⟨s, rfl, .refl s⟩
  | t :: l, s => by
    obtain ⟨s', e, h⟩ := allF l { s with out := s.out ++ [.str t] }
    exact ⟨s', e, by rw [h.out]; simp, h.its, h.top⟩
/-- What a generator yields is collected. -/
theorem collectF {m : Mf Unit} {s : Fs} {s' : Fs} {l : List T} (h : m { s with out := [] } = (.ok (), s')) (hl : Later { s with out := [] } s' l) : ∃ s2, collect m s = (.ok (.lst (l.map .str)), s2) ∧ Later s s2 [] := by
  refine ⟨{ s' with out := s.out }, ?_, by simp, hl.its, hl.top⟩
  unfold collect; rw [h]; dsimp only; rw [hl.out]; rfl
end

/-! ### The body -/

section
variable (th : Bool → Theme) (k : Nat)
def ind (d : Nat) (t : T) : T := List.replicate (3 * d) 32 ++ t
def headOf (th : Theme) (d : Nat) (syn : Option (List T)) (typ str : T) : List T := match syn with
  | some l => l.map (ind d)
  | none => if d > 0 then (lines (finalText th typ str)).map fun l => ind d l ++ [10] else [finalText th typ str ++ [10]]
/-- What is yielded, piece by piece -/
def E.raw (th : Theme) (group : Bool) (d : Nat) : E → List T
  | .mk none str _ _ _ => [ind d (finalText th (cs "None") str ++ [10])]
  | .mk (some typ) str syn notes exs => headOf th d syn typ str ++ ((notes.block th).map (ind d) ++ if group = true then raws exs else [])
where raws : List E → List T | [] => [] | x :: r => raw th group (d + 1) x ++ raws r
theorem raws_flat (g : Bool) (t : Theme) (d : Nat) : ∀ l, E.raw.raws t g d l = l.flatMap (E.raw t g (d + 1))
  | [] => rfl
  | x :: l => by rw [E.raw.raws, List.flatMap_cons, raws_flat g t d l]
theorem ind_succ (d : Nat) (t : T) : ind (d + 1) t = ind d (blank3 ++ t) := by
  unfold ind blank3; rw [show 3 * (d + 1) = 3 * d + 3 by omega, List.replicate_append_replicate.symm]; simp [List.replicate]
theorem head_flat (t : Theme) (d : Nat) (syn typ str) : (headOf t d syn typ str).flatten = ((syn.getD ((lines (finalText t typ str)).map (· ++ [10]))).map (ind d)).flatten := by
  unfold headOf; cases syn with
  | some l => rfl
  | none =>
    dsimp only [Option.getD_none]; split
    · rw [List.map_map]; congr 1; apply List.map_congr_left; intro l _; simp [ind]
    · next h =>
      have : d = 0 := by omega
      subst this
      rw [show ((lines (finalText t typ str)).map (· ++ [10])).map (ind 0) = (lines (finalText t typ str)).map (· ++ [10]) by simp [ind], ends_flat _ (lines_ne _), (linesOk _).1]; simp
mutual
theorem raw_flat (t : Theme) (g : Bool) (d : Nat) : ∀ e : E, (e.raw t g d).flatten = ((e.block t g).map (ind d)).flatten
  | .mk none str _ _ _ => rfl
  | .mk (some typ) str syn notes exs => by
    rw [E.raw, E.block]; simp only [List.map_append, List.flatten_append]
    rw [head_flat]; congr 2
    cases g
    · rfl
    · exact raws_flat' t true d exs
theorem raws_flat' (t : Theme) (g : Bool) (d : Nat) : ∀ l : List E, (E.raw.raws t g d l).flatten = ((E.block.blocks t g l).map (ind d)).flatten
  | [] => rfl
  | x :: l => by
    rw [E.raw.raws, E.block.blocks]; simp only [List.map_append, List.flatten_append, List.map_map]
    rw [raw_flat t g (d + 1) x, raws_flat' t g d l]; congr 2
    apply List.map_congr_left; intro y _; exact ind_succ d y
end
theorem sum_mem {α : Type} (f : α → Nat) {x : α} : ∀ {l : List α}, x ∈ l → f x ≤ (l.map f).sum
  | y :: l, h => by rcases List.mem_cons.1 h with rfl | h; simp; have := sum_mem f h; simp; omega
theorem noteLines_len (t : Theme) (x : T) : (noteLines t x).length ≤ x.length + 1 := by unfold noteLines; simpa using lines_len x
theorem notes_len (t : Theme) (n : Notes) : (n.block t).length ≤ n.big := by
  cases n with
  | none => exact Nat.le_refl _
  | other o => have := noteLines_len t o.otherText; simp only [Notes.block, Notes.big]; omega
  | seq l =>
    simp only [Notes.block, Notes.big]
    induction l with
    | nil => simp
    | cons o l ih => have := noteLines_len t o.noteText; simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons]; omega
theorem seq_len (l : List Ob) : l.length ≤ (Notes.seq l).big := by
  simp only [Notes.big]; induction l with
  | nil => simp
  | cons o l ih => simp only [List.length_cons, List.map_cons, List.sum_cons]; omega
theorem head_len (t : Theme) (d : Nat) (syn typ str) : (headOf t d syn typ str).length ≤ 1 + (finalText t typ str).length + (syn.getD []).length := by
  unfold headOf; cases syn with
  | some l => simp
  | none => dsimp only; split; have := lines_len (finalText t typ str); simp; omega; simp
mutual
theorem raw_len (t : Theme) (g : Bool) (d : Nat) : ∀ e : E, (e.raw t g d).length ≤ e.big t
  | .mk none str _ _ _ => by simp only [E.raw, E.big, List.length_singleton]; omega
  | .mk (some typ) str syn notes exs => by
    have h1 := head_len t d syn typ str; have h2 := notes_len t notes; have h3 := raws_len t g d exs
    have h4 : (if g = true then E.raw.raws t g d exs else []).length ≤ (E.raw.raws t g d exs).length := by split <;> simp
    simp only [E.raw, E.big, List.length_append, List.length_map, Option.getD_some]; omega
theorem raws_len (t : Theme) (g : Bool) (d : Nat) : ∀ l : List E, (E.raw.raws t g d l).length ≤ E.big.bigs t l
  | [] => Nat.le_refl _
  | x :: l => by have := raw_len t g (d + 1) x; have := raws_len t g d l; simp only [E.raw.raws, E.big.bigs, List.length_append]; omega
end
theorem bigs_mem (t : Theme) {x : E} : ∀ {l : List E}, x ∈ l → x.big t ≤ E.big.bigs t l
  | y :: l, h => by rw [E.big.bigs]; rcases List.mem_cons.1 h with rfl | h; omega; have := bigs_mem t h; omega

theorem safe_note (o : Ob) (s : Fs) : call1 th "_safe_string(_, _)" [.ob o, .str (cs "note")] s = (.ok (.str o.noteText), s) := by
  obtain ⟨a, b⟩ := o; cases a <;> rfl
theorem safe_other (o : Ob) (s : Fs) : call1 th "_safe_string(_, _, func=repr)" [.ob o, .str (cs "__notes__")] s = (.ok (.str o.otherText), s) := by
  obtain ⟨a, b⟩ := o; cases b <;> rfl
/-- `_format_final_exc_line` for a type (or None) and a text -/
theorem final_ok (typ : Option T) (str : T) (nl c : Bool) (o : Option F) (ho : o = some (.bool nl) ∨ (o = none ∧ nl = true)) (s : Fs) :
    formatFinalExcLine (wOf th (call1 th)) (match typ with | some t => .str t | none => .none) (.str str) o (some (.bool c)) s = (.ok (finalText (th c) (typ.getD (cs "None")) str ++ if nl = true then [10] else []), s) := by
  have e : o.getD ((wOf th (call1 th)).bool true) = .bool nl := by rcases ho with rfl | ⟨rfl, rfl⟩ <;> rfl
  unfold formatFinalExcLine; rw [e]
  refine (bk (a := F.str str) (s' := s) rfl).trans ?_
  refine (bk (a := nl) (s' := s) rfl).trans ?_
  dsimp only
  refine (bk (a := F.theme c) (s' := s) (by cases c <;> rfl)).trans ?_
  cases str with
  | nil => cases typ <;> cases nl <;> (show (Except.ok _, s) = _; simp [finalText])
  | cons x str => cases typ <;> cases nl <;> (show (Except.ok _, s) = _; simp [finalText])
/-- `_format_note` for a text -/
theorem note_ok (t i : T) (c : Bool) (s : Fs) (hn : (lines t).length < k) :
    ∃ s', call2 th k "_format_note(_, _, _)" [.str t, .str i, .theme c] s = (.ok (.lst (((noteLines (th c) t).map (i ++ ·)).map .str)), s') ∧ Later s s' [] := by
  obtain ⟨s', e, h⟩ := eachF (th := th) (c := call1 th) (mk := F.str) (body := fun _ x => do
      let t := (← (wOf th (call1 th)).text (.str i)) ++ (← color (wOf th (call1 th)) (.theme c) "note") ++ (← (wOf th (call1 th)).text x) ++ (← color (wOf th (call1 th)) (.theme c) "reset") ++ [10]
      yldF ((wOf th (call1 th)).str t)) (G := fun x => [i ++ ((th c).note ++ x ++ (th c).reset ++ [10])]) (lines t) k { s with out := [] }
    (fun x _ s => ⟨_, rfl, ⟨by show s.out ++ [F.str _] = _; simp, fun _ _ => rfl, Nat.le_refl _⟩⟩) hn
  have fl : (lines t).flatMap (fun x => [i ++ ((th c).note ++ x ++ (th c).reset ++ [10])]) = (noteLines (th c) t).map (i ++ ·) := by
    unfold noteLines; rw [List.map_map]; induction lines t with
    | nil => rfl
    | cons x l ih => rw [List.flatMap_cons, ih]; rfl
  rw [fl] at h
  exact collectF ((bk (a := F.lst ((lines t).map .str)) (s' := { s with out := [] }) rfl).trans e) h

theorem colour_ok {c : String → List F → Mf F} (hc : ∀ b, c "_safe_get_theme(force_color=_)" [.bool b] = call0 "_safe_get_theme(force_color=_)" [.bool b]) (hc' : ∀ b, c "_safe_get_theme(force_no_color=_)" [.bool b] = call0 "_safe_get_theme(force_no_color=_)" [.bool b])
    (b : Bool) (s : Fs) : themeFor (wOf th c) (.bool b) s = (.ok (.theme b), s) := by
  cases b
  · exact (bk (a := false) (s' := s) rfl).trans ((bk (a := F.theme false) (s' := s) (congrFun (hc' true) s)).trans rfl)
  · exact (bk (a := true) (s' := s) rfl).trans ((bk (a := F.theme true) (s' := s) (congrFun (hc true) s)).trans rfl)
/-- The calls of a world for the body: those of `call2`, but for the nested exceptions -/
structure Calls (c : String → List F → Mf F) : Prop where
  same : ∀ n a, n ≠ "_.format_exception_only(show_group=_, _depth=_, colorize=_)" → c n a = call2 th k n a
section
variable {th k} {c : String → List F → Mf F} (hc : Calls th k c)
include hc
theorem iter_c (l : List F) : c "iter(_)" [.lst l] = openF l := (hc.same _ _ (by decide)).trans rfl
theorem notes_ok (e : E) (d : Nat) (b : Bool) (s : Fs) (typ str syn notes exs) (he : e = .mk typ str syn notes exs) (hn : notes.big < k) :
    ∃ s', formatNotes (wOf th c) k yldF (.exc e) (pad (wOf th c) d) (.theme b) s = (.ok (), s') ∧ Later s s' ((notes.block (th b)).map (ind d)) := by
  subst he
  have one (t : T) (ht : (lines t).length < k) (s : Fs) : ∃ s', (do yieldFrom (wOf th c) k yldF (← (wOf th c).call "_format_note(_, _, _)" [.str t, pad (wOf th c) d, .theme b]) : Mf Unit) s = (.ok (), s') ∧ Later s s' ((noteLines (th b) t).map (ind d)) := by
    obtain ⟨s1, e1, h1⟩ := note_ok th k t (List.replicate (3 * d) 32) b s ht
    obtain ⟨s2, e2, h2⟩ := fromF (th := th) (iter_c hc) ((noteLines (th b) t).map (ind d)) k s1 (by simpa [noteLines] using ht)
    exact ⟨s2, (bk (((congrFun (hc.same _ _ (by decide)) s)).trans e1)).trans e2, by simpa using h1.trans h2⟩
  have ln (t : T) : (lines t).length ≤ t.length + 1 := lines_len t
  unfold formatNotes
  cases notes with
  | none => exact ⟨s, rfl, .refl s⟩
  | other o =>
    obtain ⟨s1, e1, h1⟩ := one o.otherText (by have := ln o.otherText; simp only [Notes.big] at hn; omega) s
    refine ⟨s1, ?_, h1⟩
    refine (bk (a := F.ob o) (s' := s) rfl).trans ((bk (a := true) (s' := s) rfl).trans ?_)
    dsimp only
    rw [if_pos rfl]
    refine (bk (a := F.ob o) (s' := s) rfl).trans ((bk (a := true) (s' := s) rfl).trans ((bk (a := false) (s' := s) rfl).trans ?_))
    rw [if_neg (by simp)]
    refine (bk (a := F.ob o) (s' := s) rfl).trans ?_
    rw [if_neg (show ¬(wOf th c).isNone (.ob o) = true from Bool.false_ne_true)]
    refine (bk (a := F.ob o) (s' := s) rfl).trans ((bk ((show (wOf th c).call "_safe_string(_, _, func=repr)" [.ob o, .str (cs "__notes__")] s = _ from (congrFun (hc.same _ _ (by decide)) s)).trans (safe_other th o s))).trans e1)
  | seq l =>
    obtain ⟨s1, e1, h1⟩ := eachF (th := th) (c := c) (mk := F.ob) (body := fun _ x => do
      let t ← (wOf th c).call "_safe_string(_, _)" [x, (wOf th c).str (cs "note")]
      yieldFrom (wOf th c) k yldF (← (wOf th c).call "_format_note(_, _, _)" [t, pad (wOf th c) d, .theme b])) (G := fun o => (noteLines (th b) o.noteText).map (ind d)) l k s (fun o ho s => by
        obtain ⟨s1, e1, h1⟩ := one o.noteText (by have := ln o.noteText; have := sum_mem (fun o : Ob => 2 + o.noteText.length) ho; simp only [Notes.big] at hn; omega) s
        exact ⟨s1, (bk ((show (wOf th c).call "_safe_string(_, _)" [.ob o, .str (cs "note")] s = _ from (congrFun (hc.same _ _ (by decide)) s)).trans (safe_note th o s))).trans e1, h1⟩) (by have := seq_len l; omega)
    refine ⟨s1, ?_, ?_⟩
    · refine (bk (a := F.notes l) (s' := s) rfl).trans ((bk (a := true) (s' := s) rfl).trans ?_)
      rw [if_pos rfl]
      refine (bk (a := F.notes l) (s' := s) rfl).trans ((bk (a := false) (s' := s) rfl).trans ((bk (a := true) (s' := s) rfl).trans ?_))
      dsimp only
      rw [if_pos rfl]
      refine (bk (a := F.notes l) (s' := s) rfl).trans ?_
      rw [show (wOf th c).call "iter(_)" [.notes l] = openF (l.map .ob) from (hc.same _ _ (by decide)).trans rfl]
      exact e1
    · have : (l.flatMap fun o => (noteLines (th b) o.noteText).map (ind d)) = ((Notes.seq l).block (th b)).map (ind d) := by simp only [Notes.block]; rw [List.map_flatMap]
      rw [← this]; exact h1
/-- The first pieces -/
theorem head_ok (e : E) (d : Nat) (b : Bool) (s : Fs) (typ str syn notes exs) (he : e = .mk (some typ) str syn notes exs) (hn : (finalText (th b) typ str).length + 1 < k) (hs : (syn.getD []).length < k) (rest : Mf Unit) (s2 : Fs) (l2 : List T)
    (hr : ∀ s1, Later s s1 (headOf (th b) d syn typ str) → ∃ s2, rest s1 = (.ok (), s2) ∧ Later s1 s2 l2) :
    ∃ s2, (do
      let syn ← (wOf th c).truth (← (wOf th c).attr "_is_syntax_error" (.exc e))
      if syn = false then
        if d > 0 then
          let f ← (wOf th c).call "_format_final_exc_line(_, _, insert_final_newline=_, colorize=_)" [.str typ, ← (wOf th c).attr "_str" (.exc e), (wOf th c).bool false, .bool b]
          let l ← mapX (wOf th c) k (← (wOf th c).call "_.split(_)" [f, (wOf th c).str [10]]) fun l => do (wOf th c).call "_ + _" [← (wOf th c).call "_ + _" [pad (wOf th c) d, l], (wOf th c).str [10]]
          yieldAll yldF l; rest
        else yldF (← (wOf th c).call "_format_final_exc_line(_, _, colorize=_)" [.str typ, ← (wOf th c).attr "_str" (.exc e), .bool b]); rest
      else
        let l ← mapX (wOf th c) k (← (wOf th c).call "_._format_syntax_error(_, colorize=_)" [.exc e, .str typ, .bool b]) fun l => (wOf th c).call "_ + _" [pad (wOf th c) d, l]
        yieldAll yldF l; rest : Mf Unit) s = (.ok (), s2) ∧ Later s s2 (headOf (th b) d syn typ str ++ l2) := by
  subst he
  have plus (x y : T) (s : Fs) : c "_ + _" [.str x, .str y] s = (.ok (.str (x ++ y)), s) := congrFun (hc.same _ _ (by decide)) s
  cases syn with
  | some l =>
    have hl : headOf (th b) d (some l) typ str = l.map (ind d) := rfl
    rw [hl] at hr ⊢
    obtain ⟨s1, e1, h1⟩ := mapF (th := th) (iter_c hc) (f := fun l => (wOf th c).call "_ + _" [pad (wOf th c) d, l]) (g := ind d) (fun t s => plus _ _ s) l k s hs
    obtain ⟨s3, e3, h3⟩ := allF (l.map (ind d)) s1
    obtain ⟨s2, e2, h2⟩ := hr s3 (by simpa using h1.trans h3)
    refine ⟨s2, ?_, by simpa using (h1.trans h3).trans h2⟩
    refine (bk (a := F.bool true) (s' := s) rfl).trans ((bk (a := true) (s' := s) rfl).trans ?_)
    rw [if_neg (by simp)]
    refine (bk (a := F.lst (l.map .str)) (s' := s) (congrFun (hc.same _ _ (by decide)) s)).trans ?_
    refine (bk e1).trans ?_
    rw [List.map_map] at e3
    exact (bk e3).trans e2
  | none =>
    by_cases hd : d > 0
    · have hl : headOf (th b) d none typ str = (lines (finalText (th b) typ str)).map fun l => ind d l ++ [10] := if_pos hd
      rw [hl] at hr ⊢
      obtain ⟨s1, e1, h1⟩ := mapF (th := th) (iter_c hc) (f := fun l => do (wOf th c).call "_ + _" [← (wOf th c).call "_ + _" [pad (wOf th c) d, l], (wOf th c).str [10]]) (g := fun l => ind d l ++ [10]) (fun t s => (bk (plus _ _ s)).trans (plus _ _ s)) (lines (finalText (th b) typ str)) k s (by have := lines_len (finalText (th b) typ str); omega)
      obtain ⟨s3, e3, h3⟩ := allF ((lines (finalText (th b) typ str)).map fun l => ind d l ++ [10]) s1
      obtain ⟨s2, e2, h2⟩ := hr s3 (by simpa using h1.trans h3)
      refine ⟨s2, ?_, by simpa using (h1.trans h3).trans h2⟩
      refine (bk (a := F.bool false) (s' := s) rfl).trans ((bk (a := false) (s' := s) rfl).trans ?_)
      rw [if_pos rfl, if_pos hd]
      refine (bk (a := F.str str) (s' := s) rfl).trans ?_
      refine (bk (a := F.str (finalText (th b) typ str)) (s' := s) ((congrFun (hc.same _ _ (by decide)) s).trans ((bk (final_ok th (some typ) str false b _ (.inl rfl) s)).trans (by simp; rfl)))).trans ?_
      refine (bk (a := F.lst ((lines (finalText (th b) typ str)).map .str)) (s' := s) (congrFun (hc.same _ _ (by decide)) s)).trans ?_
      refine (bk e1).trans ?_
      rw [List.map_map] at e3
      exact (bk e3).trans e2
    · have hl : headOf (th b) d none typ str = [finalText (th b) typ str ++ [10]] := if_neg hd
      rw [hl] at hr ⊢
      have h1 : Later s { s with out := s.out ++ [.str (finalText (th b) typ str ++ [10])] } [finalText (th b) typ str ++ [10]] := ⟨rfl, fun _ _ => rfl, Nat.le_refl _⟩
      obtain ⟨s2, e2, h2⟩ := hr _ h1
      refine ⟨s2, ?_, h1.trans h2⟩
      refine (bk (a := F.bool false) (s' := s) rfl).trans ((bk (a := false) (s' := s) rfl).trans ?_)
      rw [if_pos rfl, if_neg hd]
      refine (bk (a := F.str str) (s' := s) rfl).trans ?_
      refine (bk (a := F.str (finalText (th b) typ str ++ [10])) (s' := s) ((congrFun (hc.same _ _ (by decide)) s).trans ((bk (final_ok th (some typ) str true b _ (.inr ⟨rfl, rfl⟩) s)).trans rfl))).trans ?_
      exact (bk (f := fun _ => rest) (a := ()) (s' := { s with out := s.out ++ [.str (finalText (th b) typ str ++ [10])] }) rfl).trans e2
end
theorem only_run : ∀ (d : Nat) (e : E) (g b : Bool) (depth : Nat) (s : Fs), e.big (th b) < k → e.big (th b) < d →
    ∃ s', formatOnlyGen (wF th k d) k yldF (.exc e) (some (.bool g)) (some (.bool b)) depth s = (.ok (), s') ∧ Later s s' (e.raw (th b) g depth)
  | 0, _, _, _, _, _, _, h => absurd h (by omega)
  | d + 1, .mk typ str syn notes exs, g, b, depth, s, hk, hd => by
    obtain ⟨c, hw, hc, hnest⟩ : ∃ c, wF th k (d + 1) = wOf th c ∧ Calls th k c ∧ ∀ e g i b, c "_.format_exception_only(show_group=_, _depth=_, colorize=_)" [.exc e, g, .int i, b] = collect (formatOnlyGen (wF th k d) k yldF (.exc e) (some g) (some b) i.toNat) :=
      ⟨_, rfl, ⟨fun n a h => by split; exact absurd rfl h; rfl⟩, fun _ _ _ _ => rfl⟩
    rw [hw]
    unfold formatOnlyGen; dsimp only [Option.getD_some]
    have hth := colour_ok (th := th) (c := c) (fun b => (hc.same _ _ (by decide)).trans rfl) (fun b => (hc.same _ _ (by decide)).trans rfl) b s
    cases typ with
    | none =>
      refine ⟨{ s with out := s.out ++ [.str (ind depth (finalText (th b) (cs "None") str ++ [10]))] }, ?_, ⟨rfl, fun _ _ => rfl, Nat.le_refl _⟩⟩
      refine (bk hth).trans ((bk (a := F.bool false) (s' := s) rfl).trans ((bk (a := false) (s' := s) rfl).trans ?_))
      rw [if_pos rfl]
      refine (bk (a := F.str str) (s' := s) rfl).trans ?_
      refine (bk (a := F.str (finalText (th b) (cs "None") str ++ [10])) (s' := s) ((congrFun (hc.same _ _ (by decide)) s).trans ((bk (final_ok th none str true b _ (.inr ⟨rfl, rfl⟩) s)).trans rfl))).trans ?_
      exact (bk (a := F.str (ind depth (finalText (th b) (cs "None") str ++ [10]))) (s' := s) (congrFun (hc.same _ _ (by decide)) s)).trans rfl
    | some typ =>
      simp only [E.big, Option.getD_some] at hk hd
      have key := head_ok hc (.mk (some typ) str syn notes exs) depth b s typ str syn notes exs rfl (by omega) (by omega)
        (do formatNotes (wOf th c) k yldF (.exc (.mk (some typ) str syn notes exs)) (pad (wOf th c) depth) (.theme b); formatNested (wOf th c) k yldF (.exc (.mk (some typ) str syn notes exs)) (.bool g) (.bool b) depth)
      obtain ⟨s2, e2, h2⟩ : ∃ s2 : Fs, _ ∧ Later s s2 _ := by
        refine Exists.imp (fun _ h => h) (?_ : ∃ s2, _ ∧ Later s s2 (headOf (th b) depth syn typ str ++ ((notes.block (th b)).map (ind depth) ++ if g = true then E.raw.raws (th b) g depth exs else [])))
        have key := key s ((notes.block (th b)).map (ind depth) ++ if g = true then E.raw.raws (th b) g depth exs else []) (fun s1 _ => by
          obtain ⟨s2, e2, h2⟩ := notes_ok hc (.mk (some typ) str syn notes exs) depth b s1 (some typ) str syn notes exs rfl (by omega)
          have nest : ∃ s3, formatNested (wOf th c) k yldF (.exc (.mk (some typ) str syn notes exs)) (.bool g) (.bool b) depth s2 = (.ok (), s3) ∧ Later s2 s3 (if g = true then E.raw.raws (th b) g depth exs else []) := by
            unfold formatNested
            cases exs with
            | nil => exact ⟨s2, rfl, by rw [show (if g = true then E.raw.raws (th b) g depth [] else []) = [] by cases g <;> rfl]; exact .refl s2⟩
            | cons x xs =>
              cases g with
              | false => exact ⟨s2, rfl, .refl s2⟩
              | true =>
                obtain ⟨s3, e3, h3⟩ := eachF (th := th) (c := c) (mk := F.exc) (body := fun _ x => do yieldFrom (wOf th c) k yldF (← (wOf th c).call "_.format_exception_only(show_group=_, _depth=_, colorize=_)" [x, .bool true, (wOf th c).int (depth + 1), .bool b])) (G := E.raw (th b) true (depth + 1)) (x :: xs) k s2 (fun y hy s => by
                  have hb := bigs_mem (th b) hy
                  obtain ⟨s1, e1, h1⟩ := only_run d y true b (depth + 1) { s with out := [] } (by omega) (by omega)
                  obtain ⟨s2, e2, h2⟩ := collectF e1 h1
                  obtain ⟨s3, e3, h3⟩ := fromF (th := th) (iter_c hc) (y.raw (th b) true (depth + 1)) k s2 (by have := raw_len (th b) true (depth + 1) y; omega)
                  refine ⟨s3, (bk ?_).trans e3, by simpa using h2.trans h3⟩
                  exact (congrFun (hnest y (.bool true) (depth + 1) (.bool b)) s).trans e2) (by omega)
                refine ⟨s3, ?_, by rw [if_pos rfl, raws_flat]; exact h3⟩
                refine (bk (a := F.lst ((x :: xs).map .exc)) (s' := s2) rfl).trans ((bk (a := true) (s' := s2) rfl).trans ?_)
                rw [if_pos rfl]
                refine (bk (a := true) (s' := s2) rfl).trans ?_
                dsimp only
                rw [if_pos rfl]
                refine (bk (a := F.lst ((x :: xs).map .exc)) (s' := s2) rfl).trans ?_
                rw [show (wOf th c).call "iter(_)" [.lst ((x :: xs).map .exc)] = openF ((x :: xs).map .exc) from iter_c hc _]
                exact e3
          obtain ⟨s3, e3, h3⟩ := nest
          exact ⟨s3, (bk e2).trans e3, h2.trans h3⟩)
        exact key
      refine ⟨s2, ?_, h2⟩
      refine (bk hth).trans ((bk (a := F.bool true) (s' := s) rfl).trans ((bk (a := true) (s' := s) rfl).trans ?_))
      rw [if_neg (by simp)]
      exact (bk (a := F.str typ) (s' := s) rfl).trans e2
end
theorem onlyReal_proven : OnlyReal := by
  refine ⟨fun th k d e group color depth s hk hd => ?_, linesOk⟩
  obtain ⟨s', e', h⟩ := only_run th k d e (group.getD false) (color.getD false) depth s hk hd
  refine ⟨s', _, ?_, h.out, raw_flat _ _ _ _⟩
  have : onlyReal th k d e group color depth = formatOnlyGen (wF th k d) k yldF (.exc e) (some (.bool (group.getD false))) (some (.bool (color.getD false))) depth := by
    have hb : (wF th k d).bool = F.bool := by cases d <;> rfl
    unfold onlyReal formatOnlyGen; rw [hb]; cases group <;> cases color <;> rfl
  rw [this]; exact e'

/-! ### Wrong versions -/

local macro "no" h:term : term => `(absurd $h (by decide +kernel))
def joined : List F → T | [] => [] | .str t :: r => t ++ joined r | _ :: r => joined r
theorem joined_str (l : List T) : joined (l.map .str) = l.flatten := by induction l with | nil => rfl | cons x l ih => simp [joined, ih]
def noTheme : Bool → Theme := fun b => if b = true then ⟨cs "<", cs "(", cs "[", cs ">"⟩ else ⟨[], [], [], []⟩
def fs0 : Fs := ⟨fun _ => [], 0, []⟩
def saidF (r : Out PyExc Fs Unit) : Option T := match r.1 with | .ok _ => some (joined r.2.out) | .error _ => none
theorem only_at {f : OnlyFn} (h : OnlyLaw f) (e : E) (group color : Option Bool) (depth : Nat) (h1 : e.big (noTheme (color.getD false)) < 99) : saidF (f noTheme 99 99 e group color depth fs0) = some ((e.block (noTheme (color.getD false)) (group.getD false)).map (List.replicate (3 * depth) 32 ++ ·)).flatten := by
  obtain ⟨s', l, e', o, x⟩ := h noTheme 99 99 e group color depth fs0 h1 h1
  rw [e']; unfold saidF; dsimp only; rw [o, ← x]; exact congrArg some (joined_str l)
/-- The world with some calls and attributes changed, for the nested exceptions too -/
def wBad (cl : String → List F → Option (Mf F)) (at' : String → F → Option (Mf F)) (th : Bool → Theme) (k : Nat) : Nat → World Fs F
  | 0 => { wOf th (fun n a => (cl n a).getD (call2 th k n a)) with attr := fun n o => (at' n o).getD (attrF th n o) }
  | d + 1 => { wOf th (fun n a => (cl n a).getD (match n, a with
      | "_.format_exception_only(show_group=_, _depth=_, colorize=_)", [.exc e, g, .int i, c] => collect (formatOnlyGen (wBad cl at' th k d) k yldF (.exc e) (some g) (some c) i.toNat)
      | n, a => call2 th k n a)) with attr := fun n o => (at' n o).getD (attrF th n o) }
def onlyBad (cl : String → List F → Option (Mf F)) (at' : String → F → Option (Mf F)) : OnlyFn := fun th k d e group color depth => formatOnlyGen (wBad cl at' th k d) k yldF (.exc e) (group.map .bool) (color.map .bool) depth
def ex (t s : String) (n : Notes := .none) (l : List E := []) : E := .mk (some (cs t)) (cs s) none n l
def ob (t : String) : Ob := ⟨some (cs t), some (39 :: cs t ++ [39])⟩
/-- Only the first line of a nested message is indented; a note is one line, whatever it holds; a text as `__notes__` is written without its quotes; the notes are left out; the groups are always shown; nested exceptions are not indented; a note whose str() fails is empty -/
theorem only_wrong :
    ¬OnlyLaw (onlyBad (fun n a => match n, a with | "_.split(_)", [.str t, _] => some (pure (.lst [.str t])) | _, _ => none) fun _ _ => none) ∧
    ¬OnlyLaw (onlyBad (fun n a => match n, a with | "_format_note(_, _, _)", [.str t, .str i, _] => some (pure (.lst [.str (i ++ t ++ [10])])) | _, _ => none) fun _ _ => none) ∧
    ¬OnlyLaw (onlyBad (fun n a => match n, a with | "_safe_string(_, _, func=repr)", [.ob o, _] => some (pure (.str (o.str.getD []))) | _, _ => none) fun _ _ => none) ∧
    ¬OnlyLaw (onlyBad (fun _ _ => none) fun n _ => if n = "__notes__" then some (pure .none) else none) ∧
    ¬OnlyLaw (fun th k d e _ color depth => onlyReal th k d e (some true) color depth) ∧
    ¬OnlyLaw (fun th k d e g color _ => onlyReal th k d e g color 0) ∧
    ¬OnlyLaw (onlyBad (fun n a => match n, a with | "_safe_string(_, _)", [.ob o, _] => some (pure (.str (o.str.getD []))) | _, _ => none) fun _ _ => none) :=
  ⟨fun h => no (only_at h (ex "E" "a\nb") none none 1 (by decide)), fun h => no (only_at h (ex "E" "" (.seq [ob "a\nb"])) none none 1 (by decide)), fun h => no (only_at h (ex "E" "" (.other (ob "a"))) none none 0 (by decide)),
   fun h => no (only_at h (ex "E" "" (.seq [ob "a"])) none none 0 (by decide)), fun h => no (only_at h (ex "G" "" .none [ex "E" ""]) none none 0 (by decide)), fun h => no (only_at h (ex "E" "") none none 1 (by decide)),
   fun h => no (only_at h (ex "E" "" (.seq [⟨none, none⟩])) none none 0 (by decide))⟩
end PyLean.TextLibs.Rt.Eo
