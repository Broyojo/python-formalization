import PyLean.CoreLibs.EmailRest.HeaderWrongDefs
import PyLean.CoreLibs.EmailRest.LawLoops

/-! `_ValueFormatter._append_chunk`: nothing but blanks is lost or added; and a line can be longer than the limit though it could be split. -/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PyLean.CoreLibs.EmailRest

open PyLean
open PyLean.TextLibs.Sh
open PyLean.TextLibs.Op (over)
open PyLean.CoreLibs.EmailMod
open PyLean.CoreLibs.Cli (raise tryX bind_run pure_run raise_run cs)

/-- The formatter and its current line, an accumulator of white space and text -/
structure Fold where
  lines : List T
  cur : List (T × T)
  init : Nat
  maxlen : Int
  splits : List Nat
  /-- `_continuation_ws` -/
  ws : T
  /-- the list that `header_encode_lines` gave, in `feed` -/
  pend : List Val
def Fold.text (s : Fold) : T := s.cur.flatMap fun p => p.1 ++ p.2
/-- What is written: the lines and the current line -/
def Fold.written (s : Fold) : T := s.lines.flatten ++ s.text
def white (c : Nat) : Bool := c = 32 || (9 ≤ c && c ≤ 13)
def partV (p : T × T) : Val := .tup [.str p.1, .str p.2]
def partsV (l : List Val) : List (T × T) := l.map fun v => match v with | .tup [.str a, .str b] => (a, b) | _ => ([], [])
/-- What `newline` does, see `newline_computes` -/
def Fold.newline (s : Fold) : Fold :=
  let c := if s.cur.getLast? = some ([32], []) then s.cur.dropLast else s.cur
  let t : T := c.flatMap fun p => p.1 ++ p.2
  { s with cur := [], init := 0, lines := if s.init + t.length = 0 then s.lines else if s.init = 0 ∧ t.all white = true ∧ s.lines ≠ [] then s.lines.dropLast ++ [s.lines.getLast?.getD [] ++ t] else s.lines ++ [t] }
def foldOut : Out' Fold where
  attr n _ s := match n with | "_maxlen" => .int s.maxlen | n => .obj n
  setattr _ _ _ s := s
  call n a s := match n, a with
    | "_.push(_, _)", [_, .str x, .str y] => (.ok .none, { s with cur := s.cur ++ [(x, y)] })
    | "_[_]", [.obj "_lines", _] => (match s.lines.getLast? with | some p => .ok (.str p) | none => .error (.exc "IndexError" []), s)
    | "_[_] = _", [.obj "_lines", _, .str t] => (.ok .none, { s with lines := s.lines.dropLast ++ [t] })
    | "_ += _", [.str a, .str b] => (.ok (.str (a ++ b)), s)
    | "_.push(*_)", [_, .tup [.str x, .str y]] => (.ok .none, { s with cur := s.cur ++ [(x, y)] })
    | "_.is_onlyws()", _ => (.ok (.bool (s.init = 0 && (s.text = [] || s.text.all white))), s)
    | "_[_]", [.obj _, .int i] => (match s.cur[i.toNat]? with | some p => .ok (partV p) | none => .error (.exc "IndexError" []), s)
    | "_[_]", [.tup l, .int i] => (match l[i.toNat]? with | some p => .ok p | none => .error (.exc "IndexError" []), s)
    | "_[_]", [.str t, .int i] => (match (if i < 0 then t.getLast? else t[i.toNat]?) with | some p => .ok (.str [p]) | none => .error (.exc "IndexError" []), s)
    | "_.isspace()", [.str t] => (.ok (.bool (t.all white && !t.isEmpty)), s)
    | "_.pop_from(_)", [_, .int i] => (.ok (.lst ((s.cur.drop i.toNat).map partV)), { s with cur := s.cur.take i.toNat })
    | "_.append(_)", [_, .str t] => (.ok .none, { s with lines := s.lines ++ [t] })
    | "_.reset(_)", [_, .lst l] => (.ok .none, { s with cur := partsV l, init := 0 })
    | "_.reset()", _ => (.ok .none, { s with cur := [], init := 0 })
    | "_.pop()", _ => (.ok (partV (s.cur.getLast?.getD ([], []))), { s with cur := s.cur.dropLast })
    | "_.newline()", _ => (.ok .none, s.newline)
    | _, _ => (.error (.exc "TypeError" []), s)
  num n _ s := match n with | "len(_)" => ((s.init + s.text.length : Nat) : Int) | "_.part_count()" => s.cur.length | _ => s.init
  test n a _ := match n, a with
    | "_ > _", [.int a, .int b] => decide (a > b)
    | "_ == _", [.str a, .str b] => decide (a = b)
    | "_ != _", [.tup [.str a, .str b], .tup [.str x, .str y]] => decide ((a, b) ≠ (x, y))
    | _, _ => false
  same _ _ := false
  isExc _ _ := false
  view v s := match v with | .obj "_splitchars" => some (s.splits.map fun c => .str [c]) | _ => none
/-- The text of the current line is that of its parts. -/
def foldW : World (Store Fold) Val := { foldOut.W with
  text := fun _ => fun u => (.ok u.s.text, u)
  truth := fun v => fun u => (.ok (match v with | .obj "_lines" => !u.s.lines.isEmpty | v => v.truth), u) }
def dark (t : T) : T := t.filter fun c => !(c = 32)
/-- For every state of the formatter and all white space and text: `_append_chunk` ends without an exception, and what is written, the lines and the current line put together and without blanks, is what was written before and then the white space and the text. -/
def KeepsOf (f : ∀ {U O : Type}, World U O → Nat → O × O × O → M U O Unit) : Prop := ∀ (s : Fold) (ws t : T) (n : Nat), s.splits.length < n →
  ∃ s' i, f foldW n (.obj "self", .str ws, .str t) ⟨s, []⟩ = (.ok (), ⟨s', i⟩) ∧ dark s'.written = dark (s.written ++ ws ++ t)
def KeepsLaw : Prop := KeepsOf appendChunk

/-! ### The proof -/

theorem dark_append (a b : T) : dark (a ++ b) = dark a ++ dark b := List.filter_append ..
theorem text_append (l m : List (T × T)) : (l ++ m).flatMap (fun p : T × T => p.1 ++ p.2) = l.flatMap (fun p => p.1 ++ p.2) ++ m.flatMap (fun p => p.1 ++ p.2) := List.flatMap_append ..
theorem partsV_map (l : List (T × T)) : partsV (l.map partV) = l := by induction l with | nil => rfl | cons x r ih => exact congrArg (x :: ·) ih
theorem dark_newline (s : Fold) : dark s.newline.written = dark s.written := by
  have hc : dark ((if s.cur.getLast? = some ([32], []) then s.cur.dropLast else s.cur).flatMap fun p => p.1 ++ p.2) = dark s.text := by
    split
    · rename_i h
      obtain ⟨l, hl⟩ := List.getLast?_eq_some_iff.1 h
      unfold Fold.text; rw [hl, List.dropLast_concat, text_append, dark_append]; simp [dark]
    · rfl
  unfold Fold.newline Fold.written; dsimp only
  generalize (if s.cur.getLast? = some ([32], []) then s.cur.dropLast else s.cur) = c at hc ⊢
  rw [dark_append s.lines.flatten s.text, ← hc]
  generalize (c.flatMap fun p => p.1 ++ p.2) = t
  show dark ((if _ then _ else _ : List T).flatten ++ []) = _
  rw [List.append_nil]
  split
  · rename_i h; rw [List.length_eq_zero_iff.1 (show t.length = 0 by omega)]; simp [dark]
  · split
    · rename_i h; obtain ⟨_, _, h⟩ := h
      obtain ⟨l, x, hl⟩ := List.eq_nil_or_concat s.lines |>.resolve_left h
      rw [hl]; simp [dark]
    · simp [dark]
theorem bind_ok {α β : Type} {m : LM Fold α} {f : α → LM Fold β} {u v : Store Fold} {a : α} (h : m u = (.ok a, v)) : (m >>= f) u = f a v := by rw [bind_run, h]
/-- `m` ends with a value for which `Q` holds, and changes nothing. -/
def Calm {α : Type} (s : Fold) (Q : α → Prop) (m : LM Fold α) : Prop := ∀ b, ∃ a, m ⟨s, b⟩ = (.ok a, ⟨s, b⟩) ∧ Q a
section
variable {s : Fold} {α β : Type}
theorem calm_pure {Q : α → Prop} {a : α} (h : Q a) : Calm s Q (pure a) := fun _ => ⟨a, rfl, h⟩
theorem calm_bind {P : α → Prop} {Q : β → Prop} {m : LM Fold α} {f : α → LM Fold β} (h : Calm s P m) (h' : ∀ a, P a → Calm s Q (f a)) : Calm s Q (m >>= f) := fun b => by
  obtain ⟨a, e, ha⟩ := h b; rw [bind_ok e]; exact h' a ha b
abbrev Any' (_ : α) : Prop := True
theorem calm_andB {a c : LM Fold Bool} (h : Calm s Any' a) (h' : Calm s Any' c) : Calm s Any' (andB a c) := calm_bind h fun x _ => by cases x; exact calm_pure trivial; exact h'
theorem calm_orB {a c : LM Fold Bool} (h : Calm s Any' a) (h' : Calm s Any' c) : Calm s Any' (orB a c) := calm_bind h fun x _ => by cases x; exact h'; exact calm_pure trivial
theorem calm_cur {i : Int} {p : T × T} (h : s.cur[i.toNat]? = some p) : Calm s (· = partV p) (do idx foldW (← cur foldW (.obj "self")) (.int i)) := fun b => by
  refine ⟨partV p, ?_, rfl⟩
  have : (match s.cur[i.toNat]? with | some p => (Except.ok (partV p) : Except Val Val) | none => .error (.exc "IndexError" []), s) = (.ok (partV p), s) := by rw [h]
  show ((_ : Except Val Val × Fold).1, Store.mk (_ : Except Val Val × Fold).2 b) = _
  exact congrArg (fun r : Except Val Val × Fold => (r.1, Store.mk r.2 b)) this
theorem calm_last (x : T) (c : Nat) : Calm s Any' (andB (foldW.truth (.str x)) (do foldW.test "_ == _" [← idx foldW (.str x) (foldW.int (-1)), .str [c]])) := fun b => by
  rcases List.eq_nil_or_concat x with rfl | ⟨l, y, rfl⟩
  · exact ⟨false, rfl, trivial⟩
  · rw [List.concat_eq_append]
    have : (match (l ++ [y]).getLast? with | some p => (Except.ok (Val.str [p]) : Except Val Val) | none => .error (.exc "IndexError" []), s) = (.ok (.str [y]), s) := by simp
    have e : idx foldW (.str (l ++ [y])) (foldW.int (-1)) ⟨s, b⟩ = (.ok (.str [y]), ⟨s, b⟩) := congrArg (fun r : Except Val Val × Fold => (r.1, Store.mk r.2 b)) this
    refine ⟨decide ([y] = [c]), ?_, trivial⟩
    unfold andB
    rw [bind_ok (a := true) (v := ⟨s, b⟩) (show foldW.truth (.str (l ++ [y])) ⟨s, b⟩ = _ by show (Except.ok (!(l ++ [y]).isEmpty), _) = _; simp), ite_eq_left rfl, bind_ok e]; rfl
theorem calm_first (x : T) (c : Nat) : Calm s Any' (andB (foldW.truth (.str x)) (do foldW.test "_ == _" [← idx foldW (.str x) (foldW.int 0), .str [c]])) := fun b => by
  cases x with
  | nil => exact ⟨false, rfl, trivial⟩
  | cons y l => exact ⟨decide ([y] = [c]), rfl, trivial⟩
theorem splitHere_calm (c : Nat) (i : Int) (h1 : 1 ≤ i) (h2 : i < s.cur.length) : Calm s Any' (splitHere foldW (.obj "self") (.str [c]) i) := by
  obtain ⟨p, hp⟩ : ∃ p, s.cur[i.toNat]? = some p := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨q, hq⟩ : ∃ q, s.cur[(i - 1).toNat]? = some q := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  unfold splitHere
  refine calm_orB (calm_andB (fun b => ⟨_, rfl, trivial⟩) ?_) ?_
  · have := calm_bind (Q := Any') (f := fun v => do let fws ← idx foldW v (foldW.int 0); andB (foldW.truth fws) (do foldW.test "_ == _" [← idx foldW fws (foldW.int 0), .str [c]])) (calm_cur hp) fun a ha => by
      subst ha; exact calm_bind (P := (· = .str p.1)) (fun b => ⟨_, rfl, rfl⟩) fun a ha => by subst ha; exact calm_first p.1 c
    exact this
  · have := calm_bind (Q := Any') (f := fun v => do let prev ← idx foldW v (foldW.int 1); andB (foldW.truth prev) (do foldW.test "_ == _" [← idx foldW prev (foldW.int (-1)), .str [c]])) (calm_cur hq) fun a ha => by
      subst ha; exact calm_bind (P := (· = .str q.2)) (fun b => ⟨_, rfl, rfl⟩) fun a ha => by subst ha; exact calm_last q.2 c
    exact this
theorem calm_eachE {γ : Type} {Q : β ⊕ γ → Prop} {R : γ → Prop} {body : β → α → LM Fold (β ⊕ γ)} {fin : β → γ} (hr : ∀ c, Q (.inr c) → R c) (hf : ∀ b, R (fin b)) :
    ∀ (l : List α) (b : β), (∀ x ∈ l, ∀ b, Calm s Q (body b x)) → Calm s R (eachE body fin l b)
  | [], b, _ => calm_pure (hf b)
  | x :: r, b, h => by
    unfold eachE
    refine calm_bind (h x (by simp) b) fun a ha => ?_
    cases a with
    | inl b => exact calm_eachE hr hf r b fun y hy => h y (List.mem_cons_of_mem _ hy)
    | inr c => exact calm_pure (hr c ha)
theorem overE_calm {γ : Type} (l : List Val) (hv : foldOut.view (.obj "_splitchars") s = some l) (n : Nat) (hn : l.length < n) (body : β → Val → LM Fold (β ⊕ γ)) (fin : β → γ) (v : β) (h : ∀ x ∈ l, ∀ b, Calm s Any' (body b x)) :
    ∃ a b', overE foldW n (.obj "_splitchars") v body fin ⟨s, []⟩ = (.ok a, ⟨s, b'⟩) := by
  have hi : foldW.call "iter(_)" [.obj "_splitchars"] ⟨s, []⟩ = (.ok (.iter 0), ⟨s, [l]⟩) := iter_view foldOut [] hv (by simp)
  unfold overE; rw [bind_ok hi]
  generalize hG : (fun v : β => _) = G
  have h1 : ∀ v x r, G v ⟨s, [x :: r]⟩ = body v x ⟨s, [r]⟩ := by intro v x r; rw [← hG]; rfl
  have h0 : ∀ v, G v ⟨s, [[]]⟩ = (.ok (.inr (fin v)), ⟨s, [[]]⟩) := by intro v; rw [← hG]; rfl
  have key : ∀ (l : List Val) (n : Nat) (v : β), l.length < n → (∀ x ∈ l, ∀ b, Calm s Any' (body b x)) → ∃ a b', whileX foldW G n v ⟨s, [l]⟩ = (.ok a, ⟨s, b'⟩) := by
    intro l; induction l with
    | nil =>
      intro n v hn _; obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at hn; omega⟩
      exact ⟨fin v, [[]], by unfold whileX; rw [bind_ok (h0 v)]; rfl⟩
    | cons x r ih =>
      intro n v hn h; obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at hn; omega⟩
      obtain ⟨a, e, -⟩ := h x (by simp) v [r]
      rw [← h1 v x r] at e
      unfold whileX
      cases a with
      | inl w => obtain ⟨a, b', e2⟩ := ih n w (by simp at hn; omega) fun y hy => h y (List.mem_cons_of_mem _ hy); exact ⟨a, b', by rw [bind_ok e]; exact e2⟩
      | inr c => exact ⟨c, [r], by rw [bind_ok e]; rfl⟩
  exact key l n v hn h
end
theorem splitPlace_run (s : Fold) (n : Nat) (hn : s.splits.length < n) : ∃ r b, splitPlace foldW n (.obj "self") ⟨s, []⟩ = (.ok r, ⟨s, b⟩) := by
  have := overE_calm (s := s) (s.splits.map fun c => .str [c]) rfl n (by simpa using hn) (fun (_ : Unit) ch => do
    let k ← foldW.num "_.part_count()" [← cur foldW (.obj "self")]
    eachE (fun _ (i : Nat) => do if (← splitHere foldW (.obj "self") ch (k - 1 - i)) = true then return .inr (.inr (some (k - 1 - i))) else return .inl ()) (fun _ => .inl ()) (List.range (k - 1).toNat) ()) (fun _ => (none : Option Int)) () (by
      intro x hx _
      obtain ⟨c, -, rfl⟩ := List.mem_map.1 hx
      refine calm_bind (P := (· = .obj "_current_line")) (fun b => ⟨_, rfl, rfl⟩) fun a ha => ?_
      refine calm_bind (P := (· = (s.cur.length : Int))) (fun b => ⟨_, rfl, rfl⟩) fun k hk => ?_
      subst hk
      refine calm_eachE (Q := Any') (fun _ _ => trivial) (fun _ => trivial) _ _ fun i hi _ => ?_
      have := List.mem_range.1 hi
      refine calm_bind (splitHere_calm c _ (by omega) (by omega)) fun a _ => ?_
      cases a <;> exact calm_pure trivial)
  exact this
theorem written_push (s : Fold) (ws t : T) : ({ s with cur := s.cur ++ [(ws, t)] } : Fold).written = s.written ++ ws ++ t := by
  unfold Fold.written Fold.text; dsimp only; rw [text_append]; simp
theorem append_fits (s : Fold) (ws t : T) (n : Nat) (h : ((s.init + (s.text ++ ws ++ t).length : Nat) : Int) ≤ s.maxlen) :
    appendChunk foldW n (.obj "self", .str ws, .str t) ⟨s, []⟩ = (.ok (), ⟨{ s with cur := s.cur ++ [(ws, t)] }, []⟩) := by
  let s1 : Fold := { s with cur := s.cur ++ [(ws, t)] }
  have ht : s1.text = s.text ++ ws ++ t := by show List.flatMap _ (s.cur ++ [(ws, t)]) = _; rw [text_append]; simp [Fold.text]
  unfold appendChunk; dsimp only
  have c1 : ∀ u, cur foldW (.obj "self") u = (.ok (.obj "_current_line"), u) := fun _ => rfl
  rw [bind_ok (c1 _), bind_ok (show do_ foldW "_.push(_, _)" [.obj "_current_line", .str ws, .str t] ⟨s, []⟩ = (.ok (), ⟨s1, []⟩) from rfl), bind_ok (c1 _),
    bind_ok (show foldW.num "len(_)" [.obj "_current_line"] ⟨s1, []⟩ = (.ok ((s1.init + s1.text.length : Nat) : Int), ⟨s1, []⟩) from rfl), bind_ok (show foldW.attr "_maxlen" (.obj "self") ⟨s1, []⟩ = (.ok (.int s1.maxlen), ⟨s1, []⟩) from rfl),
    bind_ok (show foldW.test "_ > _" [foldW.int ((s1.init + s1.text.length : Nat) : Int), .int s1.maxlen] ⟨s1, []⟩ = (.ok (decide (((s1.init + s1.text.length : Nat) : Int) > s1.maxlen)), ⟨s1, []⟩) from rfl)]
  rw [ht, decide_eq_false (Int.not_lt.2 h), ite_eq_right (by decide)]; rfl
theorem keepsLaw_proven : KeepsLaw := by
  intro s ws t n hn
  let s1 : Fold := { s with cur := s.cur ++ [(ws, t)] }
  have hs1 : s1.written = s.written ++ ws ++ t := written_push s ws t
  unfold appendChunk; dsimp only
  have c1 : ∀ u, cur foldW (.obj "self") u = (.ok (.obj "_current_line"), u) := fun _ => rfl
  rw [bind_ok (c1 _), bind_ok (show do_ foldW "_.push(_, _)" [.obj "_current_line", .str ws, .str t] ⟨s, []⟩ = (.ok (), ⟨s1, []⟩) from rfl), bind_ok (c1 _),
    bind_ok (show foldW.num "len(_)" [.obj "_current_line"] ⟨s1, []⟩ = (.ok ((s1.init + s1.text.length : Nat) : Int), ⟨s1, []⟩) from rfl), bind_ok (show foldW.attr "_maxlen" (.obj "self") ⟨s1, []⟩ = (.ok (.int s1.maxlen), ⟨s1, []⟩) from rfl),
    bind_ok (show foldW.test "_ > _" [foldW.int ((s1.init + s1.text.length : Nat) : Int), .int s1.maxlen] ⟨s1, []⟩ = (.ok (decide (((s1.init + s1.text.length : Nat) : Int) > s1.maxlen)), ⟨s1, []⟩) from rfl)]
  by_cases hm : ((s1.init + s1.text.length : Nat) : Int) > s1.maxlen
  · rw [decide_eq_true hm, ite_eq_left rfl]
    obtain ⟨r, b, hr⟩ := splitPlace_run s1 n hn
    rw [bind_ok hr]
    cases r with
    | some i =>
      refine ⟨{ s1 with lines := s1.lines ++ [(s1.cur.take i.toNat).flatMap fun p => p.1 ++ p.2], cur := partsV ((s1.cur.drop i.toNat).map partV), init := 0 }, b, rfl, ?_⟩
      rw [← hs1, partsV_map]; congr 1
      unfold Fold.written Fold.text; dsimp only
      rw [List.flatten_append, List.append_assoc]; congr 1
      rw [show ∀ x : T, [x].flatten = x from fun x => by simp, ← text_append, List.take_append_drop]
    | none =>
      have hl : s1.cur.getLast? = some (ws, t) := by simp [s1]
      have hd : ({ s1 with cur := s1.cur.dropLast } : Fold) = s := by simp [s1]
      dsimp only
      have hp : foldW.call "_.pop()" [.obj "_current_line"] ⟨s1, b⟩ = (.ok (partV (ws, t)), ⟨s, b⟩) := by
        show (Except.ok (partV (s1.cur.getLast?.getD ([], []))), Store.mk { s1 with cur := s1.cur.dropLast } b) = _
        rw [hl, hd]; rfl
      rw [bind_ok (c1 _), bind_ok hp, bind_ok (show foldW.pair (partV (ws, t)) ⟨s, b⟩ = (.ok (.str ws, .str t), ⟨s, b⟩) from rfl), bind_ok (c1 _), bind_ok (show foldW.num "._initial_size" [.obj "_current_line"] ⟨s, b⟩ = (.ok (s.init : Int), ⟨s, b⟩) from rfl)]
      by_cases h0 : (s.init : Int) > 0
      · rw [ite_eq_left h0, bind_ok (show do_ foldW "_.newline()" [.obj "self"] ⟨s, b⟩ = (.ok (), ⟨s.newline, b⟩) from rfl)]
        cases ws with
        | nil =>
          refine ⟨{ s.newline with cur := s.newline.cur ++ [([32], t)] }, b, rfl, ?_⟩
          rw [written_push, dark_append, dark_append, dark_newline, dark_append, dark_append]; simp [dark]
        | cons x r =>
          refine ⟨{ s.newline with cur := s.newline.cur ++ [(x :: r, t)] }, b, rfl, ?_⟩
          rw [written_push, dark_append, dark_append, dark_newline, dark_append, dark_append]
      · rw [ite_eq_right h0]
        exact ⟨s1, b, rfl, by rw [hs1]⟩
  · rw [decide_eq_false hm, ite_eq_right (by decide)]
    exact ⟨s1, [], rfl, by rw [hs1]⟩
/-- What is left of `newline` after the transition at the end of the line -/
def newlineRest (W : World (Store Fold) Val) (self : Val) : LM Fold Unit := do
  if (← W.num "len(_)" [← cur W self]) > 0 then
    if (← andB (do asks W "_.is_onlyws()" [← cur W self]) (do W.truth (← W.attr "_lines" self))) = true then
      let lines ← W.attr "_lines" self
      let old ← idx W lines (W.int (-1))
      let new ← W.call "_ += _" [old, ← curText W self]
      putItem W lines (W.int (-1)) new
    else
      let lines ← W.attr "_lines" self
      do_ W "_.append(_)" [lines, ← curText W self]
  do_ W "_.reset()" [← cur W self]
theorem newlineRest_run (s : Fold) (b : List (List Val)) : newlineRest foldW (.obj "self") ⟨s, b⟩ = (.ok (), ⟨{ s with cur := [], init := 0, lines := if s.init + s.text.length = 0 then s.lines else if s.init = 0 ∧ s.text.all white = true ∧ s.lines ≠ [] then s.lines.dropLast ++ [s.lines.getLast?.getD [] ++ s.text] else s.lines ++ [s.text] }, b⟩) := by
  have c1 : ∀ u, cur foldW (.obj "self") u = (.ok (.obj "_current_line"), u) := fun _ => rfl
  unfold newlineRest
  rw [bind_ok (c1 _), bind_ok (show foldW.num "len(_)" [.obj "_current_line"] ⟨s, b⟩ = (.ok ((s.init + s.text.length : Nat) : Int), ⟨s, b⟩) from rfl)]
  by_cases h : s.init + s.text.length = 0
  · rw [ite_eq_right (by omega), ite_eq_left h]; rfl
  · rw [ite_eq_left (by omega), ite_eq_right h]
    have e : andB (do asks foldW "_.is_onlyws()" [← cur foldW (.obj "self")]) (do foldW.truth (← foldW.attr "_lines" (.obj "self"))) ⟨s, b⟩ = (.ok ((s.init = 0 && (s.text = [] || s.text.all white)) && !s.lines.isEmpty), ⟨s, b⟩) := by
      unfold andB
      rw [bind_ok (show (do asks foldW "_.is_onlyws()" [← cur foldW (.obj "self")] : LM Fold Bool) ⟨s, b⟩ = (.ok (s.init = 0 && (s.text = [] || s.text.all white)), ⟨s, b⟩) from rfl)]
      cases (decide (s.init = 0) && (decide (s.text = []) || s.text.all white)) <;> rfl
    rw [bind_ok e]
    by_cases g : s.init = 0 ∧ s.text.all white = true ∧ s.lines ≠ []
    · rw [show (s.init = 0 && (s.text = [] || s.text.all white) && !s.lines.isEmpty) = true by obtain ⟨g1, g2, g3⟩ := g; simp [g1, g2, g3], ite_eq_left rfl, ite_eq_left g]
      obtain ⟨-, -, g⟩ := g
      obtain ⟨l, x, hl⟩ := List.eq_nil_or_concat s.lines |>.resolve_left g
      have hl' : s.lines.getLast? = some x := by rw [hl]; simp
      have e : idx foldW (.obj "_lines") (foldW.int (-1)) ⟨s, b⟩ = (.ok (.str x), ⟨s, b⟩) := by
        have : (match s.lines.getLast? with | some p => (Except.ok (Val.str p) : Except Val Val) | none => .error (.exc "IndexError" []), s) = (.ok (.str x), s) := by rw [hl']
        exact congrArg (fun r : Except Val Val × Fold => (r.1, Store.mk r.2 b)) this
      rw [hl']
      rw [bind_ok (show foldW.attr "_lines" (.obj "self") ⟨s, b⟩ = (.ok (.obj "_lines"), ⟨s, b⟩) from rfl), bind_ok e]; rfl
    · rw [show (s.init = 0 && (s.text = [] || s.text.all white) && !s.lines.isEmpty) = false by
        cases hh : (s.init = 0 && (s.text = [] || s.text.all white) && !s.lines.isEmpty) with
        | false => rfl
        | true =>
          simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hh
          obtain ⟨⟨g1, g2⟩, g3⟩ := hh
          refine absurd ⟨g1, ?_, fun e => by rw [e] at g3; cases g3⟩ g
          rcases g2 with g2 | g2
          · rw [g2]; rfl
          · exact g2, ite_eq_right (by decide), ite_eq_right g]
      rfl
/-- The mirrored `newline` computes `Fold.newline`. -/
theorem newline_computes (s : Fold) (b : List (List Val)) : newline foldW (.obj "self") ⟨s, b⟩ = (.ok (), ⟨s.newline, b⟩) := by
  have c1 : ∀ u, cur foldW (.obj "self") u = (.ok (.obj "_current_line"), u) := fun _ => rfl
  show (do
    let e ← foldW.call "_.pop()" [← cur foldW (.obj "self")]
    if (← foldW.test "_ != _" [e, partV ([32], [])]) = true then do_ foldW "_.push(*_)" [← cur foldW (.obj "self"), e]
    newlineRest foldW (.obj "self") : LM Fold Unit) ⟨s, b⟩ = _
  rw [bind_ok (c1 _), bind_ok (show foldW.call "_.pop()" [.obj "_current_line"] ⟨s, b⟩ = (.ok (partV (s.cur.getLast?.getD ([], []))), ⟨{ s with cur := s.cur.dropLast }, b⟩) from rfl),
    bind_ok (show foldW.test "_ != _" [partV (s.cur.getLast?.getD ([], [])), partV ([32], [])] ⟨{ s with cur := s.cur.dropLast }, b⟩ = (.ok (decide (((s.cur.getLast?.getD ([], [])).1, (s.cur.getLast?.getD ([], [])).2) ≠ (([32] : T), ([] : T)))), _) from rfl)]
  by_cases h : s.cur.getLast? = some ([32], [])
  · rw [h, show decide ((((some (([32] : T), ([] : T))).getD ([], [])).1, ((some (([32] : T), ([] : T))).getD ([], [])).2) ≠ (([32] : T), ([] : T))) = false by decide, ite_eq_right (by decide)]
    have := newlineRest_run { s with cur := s.cur.dropLast } b
    unfold Fold.newline; rw [ite_eq_left h]
    exact this
  · have hp : (((s.cur.getLast?.getD ([], [])).1, (s.cur.getLast?.getD ([], [])).2) ≠ (([32] : T), ([] : T))) := by
      cases hc : s.cur.getLast? with
      | none => simp
      | some p => intro e; exact h (by rw [hc]; exact congrArg some e)
    rw [decide_eq_true hp, ite_eq_left rfl]
    have ht : ({ s with cur := s.cur.dropLast ++ [s.cur.getLast?.getD ([], [])] } : Fold).text = s.text := by
      unfold Fold.text; dsimp only
      rcases List.eq_nil_or_concat s.cur with e | ⟨l, x, e⟩
      · rw [e]; rfl
      · rw [e]; simp
    have := newlineRest_run { s with cur := s.cur.dropLast ++ [s.cur.getLast?.getD ([], [])] } b
    rw [ht] at this
    unfold Fold.newline; rw [ite_eq_right h]
    exact this
/-- The law is false for a function that forgets the parts that go to the next line. -/
theorem acLose_law_wrong : ¬KeepsOf @acLose := by
  intro h
  obtain ⟨s', i, e, hd⟩ := h ⟨[], [([], [97])], 0, 2, [32], [32], []⟩ [32] [98] 5 (by decide)
  have e' : (acLose foldW 5 (.obj "self", .str [32], .str [98]) ⟨⟨[], [([], [97])], 0, 2, [32], [32], []⟩, []⟩).2.s.written = [97] := by decide +kernel
  rw [e] at e'; dsimp only at e'; rw [e'] at hd
  exact absurd hd (by decide)

/-! ### A line that is too long though it could be split -/

def appendAll : List (T × T) → LM Fold Unit
  | [] => return ()
  | p :: r => do appendChunk foldW 9 (.obj "self", .str p.1, .str p.2); appendAll r
/-- If each piece of white space and text fits into a line, then every line fits. -/
def LinesFit : Prop := ∀ (maxlen : Int) (splits : List Nat) (l : List (T × T)), splits.length < 9 → (∀ p ∈ l, ((p.1 ++ p.2).length : Int) ≤ maxlen) →
  ∀ x ∈ (appendAll l ⟨⟨[], [], 0, maxlen, splits, [32], []⟩, []⟩).2.s.lines, (x.length : Int) ≤ maxlen
/-- `a; bbbbb ccccc d` with the limit 10 and the split characters `;` and blank: the second line is ` bbbbb ccccc`. -/
theorem linesFit_refuted : ¬LinesFit := by
  intro h
  have := h 10 [59, 32] [([], cs "a;"), (cs " ", cs "bbbbb"), (cs " ", cs "ccccc"), (cs " ", cs "d")] (by decide) (by decide +kernel) (cs " bbbbb ccccc") (by decide +kernel)
  revert this; decide +kernel
end PyLean.CoreLibs.EmailRest
