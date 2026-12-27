import PyLean.CoreLibs.EmailMod.ReadLaw

/-!
The message does not depend on the pieces in which its text is fed. The mirrored bodies of `_parsegen`, `_parse_headers` and `close` run in a world that has the buffer of the parser and, for everything else, any outside at all that does not see the buffer.
`yield NeedMoreData` is the place at which the caller feeds the next piece, or closes the parser after the last one; the generators inside the generator are run in one go, since all that they yield is passed on.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace PyLean.CoreLibs.EmailRest

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.EmailMod
open PyLean.TextLibs.Op (fmt join over oneOf)
open PyLean.CoreLibs.Cli (raise bind_run pure_run raise_run cs)

section
variable {X α β γ : Type}

abbrev PM (X α : Type) := M (X × Reads) Val α
def lineIn : PM X Val := fun s => (.ok s.2.line.1, (s.1, s.2.line.2))
def onBuf (f : Reads → Reads) : PM X Val := fun s => (.ok .none, (s.1, f s.2))
def input : Val := .obj "_input"
/-- The iterator of a generator that has ended -/
def ended : Val := .obj "ended"
def isObj (n : String) : Val → Bool | .obj m => m == n | _ => false
def tooLongV : Val := .exc "out of fuel" []
/-- The steps on the buffer, whose bodies PushLaws.lean and ReadLaw.lean compute; `m v` is what the matcher `v` says of a line. Every other step is one of the outside `E`. -/
def call0 (E : World X Val) (m : Val → T → Bool) (n : String) (a : List Val) : PM X Val :=
  if n = "_.readline()" then lineIn else
  if n = "yield _" then onBuf Reads.more else
  if n = "_.unreadline(_)" then match a with | [_, .str l] => onBuf fun r => { r with lines := l :: r.lines } | _ => pure .none else
  if n = "_.push_eof_matcher(_)" then onBuf fun r => { r with stops := r.stops ++ [m (a.getD 1 .none)] } else
  if n = "_.pop_eof_matcher()" then onBuf fun r => { r with stops := r.stops.dropLast } else
  if n = "iter(_)" ∧ (isObj "_input" (a.headD .none) || isObj "ended" (a.headD .none)) = true then pure (a.headD .none) else
  low (E.call n a)
def worldP (E : World X Val) (call : String → List Val → PM X Val) : World (X × Reads) Val where
  none := .none
  bool := .bool
  int := .int
  str := .str
  tup := .tup
  lst := .lst
  glob := .obj
  clo := .clo
  exc := .exc
  isNone := Val.isNone
  isNone_none := rfl
  same a b := match a, b with | .obj a, .obj b => a == b | _, _ => false
  isExc := E.isExc
  attr n o := if n = "_input" then pure input else low (E.attr n o)
  setattr n o v := low (E.setattr n o v)
  call := call
  num n a := low (E.num n a)
  test n a := low (E.test n a)
  callKw f a k := low (E.callKw f a k)
  truth o := low (E.truth o)
  text o := low (E.text o)
  repr o := low (E.repr o)
  items o := low (E.items o)
  pair o := low (E.pair o)
  triple o := low (E.triple o)
  next o := if isObj "_input" o = true then (fun s => (.ok (match s.2.line.1 with | .str [] => none | v => some v), (s.1, s.2.line.2))) else if isObj "ended" o = true then pure none else low (E.next o)
  out := tooLongV
/-- `_parse_headers` is its mirrored body, and `_parsegen()` of a part is `gen`, run up to its end. -/
def call1 (E : World X Val) (m : Val → T → Bool) (gen : Val → PM X Unit) (n : String) (a : List Val) : PM X Val :=
  if n = "_._parsegen()" then (do gen (a.headD .none); return ended) else
  if n = "_._parse_headers(_)" then (do parseHeaders (worldP E (call0 E m)) (a.headD .none, match a.getD 1 .none with | .lst l => l | _ => []); return .none) else
  call0 E m n a
/-- `_parsegen` for parts that are nested at most `k` deep, with at most `n` passes of each loop -/
def genAt (E : World X Val) (m : Val → T → Bool) (n : Nat) : Nat → Val → PM X Unit
  | 0 => fun _ => raise tooLongV
  | k + 1 => parsegen (worldP E (call1 E m (genAt E m n k))) n
/-- A parser that is fed the pieces, one after the other, and closed -/
def feedParse (E : World X Val) (m : Val → T → Bool) (n k : Nat) (self : Val) (pieces : List T) (x : X) : Except Val Val × X :=
  let r := (do genAt E m n k self; feedClose (worldP E (call0 E m)) self) (x, ⟨[], [], false, [], pieces⟩)
  (r.1, r.2.1)

/-! ### Two runs that have the same text before them -/

def Rel (s t : X × Reads) : Prop := s.1 = t.1 ∧ s.2.rest = t.2.rest ∧ s.2.stops = t.2.stops ∧ s.2.Fine ∧ t.2.Fine
def Ends (r t : Res (X × Reads) Val α) : Prop := r.1 = .error tooLongV ∨ t.1 = .error tooLongV ∨ (r.1 = t.1 ∧ Rel r.2 t.2)
def Sim (m m' : PM X α) : Prop := ∀ s t, Rel s t → Ends (m s) (m' t)

theorem sim_pure (a : α) : Sim (X := X) (pure a) (pure a) := fun s t h => .inr (.inr ⟨rfl, h⟩)
theorem sim_raise (e : Val) : Sim (X := X) (raise e : PM X α) (raise e) := fun s t h => .inr (.inr ⟨rfl, h⟩)
/-- What `m >>= f` does after `m` -/
def goOn (r : Res (X × Reads) Val α) (f : α → PM X β) : Res (X × Reads) Val β := match r with
  | (.ok a, s) => f a s
  | (.error e, s) => (.error e, s)
theorem bind_goOn (m : PM X α) (f : α → PM X β) (s : X × Reads) : (m >>= f) s = goOn (m s) f := by
  rw [bind_run]; unfold goOn; rcases m s with ⟨e | a, u⟩ <;> rfl
theorem ends_bind {r t : Res (X × Reads) Val α} {f f' : α → PM X β} (h : Ends r t) (hf : ∀ a, Sim (f a) (f' a)) : Ends (goOn r f) (goOn t f') := by
  rcases r with ⟨r, s⟩; rcases t with ⟨t, s'⟩
  rcases h with h | h | ⟨h, hr⟩
  · simp only at h; subst h; exact .inl rfl
  · simp only at h; subst h; exact .inr (.inl rfl)
  · simp only at h; subst h
    cases r with
    | ok a => exact hf a _ _ hr
    | error e => exact .inr (.inr ⟨rfl, hr⟩)
theorem sim_bind {m m' : PM X α} {f f' : α → PM X β} (h : Sim m m') (hf : ∀ a, Sim (f a) (f' a)) : Sim (m >>= f) (m' >>= f') := by
  intro s t hr; rw [bind_goOn, bind_goOn]; exact ends_bind (h s t hr) hf
theorem sim_ite {c : Prop} [Decidable c] {a b a' b' : PM X α} (h : Sim a a') (h' : Sim b b') : Sim (if c then a else b) (if c then a' else b') := by split <;> assumption
theorem sim_low (m : M X Val α) : Sim (low m) (low m) := by
  intro s t h; rcases s with ⟨x, r⟩; rcases t with ⟨y, q⟩; obtain ⟨h1, h2⟩ := h; simp only at h1; subst h1
  exact .inr (.inr ⟨rfl, rfl, h2⟩)
theorem sim_buf {f : Reads → Reads} (h : ∀ r q : Reads, r.rest = q.rest → r.stops = q.stops → r.Fine → q.Fine → (f r).rest = (f q).rest ∧ (f r).stops = (f q).stops ∧ (f r).Fine ∧ (f q).Fine) : Sim (X := X) (onBuf f) (onBuf f) := by
  intro s t ⟨h1, h2, h3, h4, h5⟩
  exact .inr (.inr ⟨rfl, h1, h _ _ h2 h3 h4 h5⟩)
theorem sim_while {w w' : World (X × Reads) Val} (hw : w.out = tooLongV) (hw' : w'.out = tooLongV) {f f' : β → PM X (β ⊕ γ)} (h : ∀ b, Sim (f b) (f' b)) : ∀ (n n' : Nat) (b : β), Sim (whileX w f n b) (whileX w' f' n' b)
  | 0, _, _ => fun s t _ => .inl (by unfold whileX; rw [hw]; rfl)
  | _, 0, _ => fun s t _ => .inr (.inl (by unfold whileX; rw [hw']; rfl))
  | n + 1, n' + 1, b => by
    unfold whileX; refine sim_bind (h b) fun x => ?_
    cases x with
    | inl b => exact sim_while hw hw' h n n' b
    | inr c => exact sim_pure c
theorem sim_eachE {f f' : β → α → PM X (β ⊕ γ)} (h : ∀ b x, Sim (f b x) (f' b x)) (fin : β → γ) : ∀ (l : List α) (b : β), Sim (eachE f fin l b) (eachE f' fin l b)
  | [], b => sim_pure _
  | x :: r, b => by
    unfold eachE; refine sim_bind (h b x) fun y => ?_
    cases y with
    | inl b => exact sim_eachE h fin r b
    | inr c => exact sim_pure c

/-- There is no line, and more may come. -/
def Reads.Need (r : Reads) : Prop := r.lines = [] ∧ r.closed = false
instance (r : Reads) : Decidable (Reads.Need r) := by unfold Reads.Need; infer_instance
theorem line_same {r q : Reads} (hr : ¬Reads.Need r) (hq : ¬Reads.Need q) (h : r.rest = q.rest) (hs : r.stops = q.stops) (h1 : r.Fine) (h2 : q.Fine) :
    r.line.1 = q.line.1 ∧ r.line.2.rest = q.line.2.rest ∧ r.line.2.stops = q.line.2.stops ∧ r.line.2.Fine ∧ q.line.2.Fine := by
  rcases r with ⟨l, p, c, st, la⟩; rcases q with ⟨l', p', c', st', la'⟩
  simp only at hs; subst hs
  have atEnd : ∀ (p : T) (c : Bool) (la : List T), ¬Reads.Need ⟨[], p, c, st, la⟩ → Reads.Fine ⟨[], p, c, st, la⟩ → c = true ∧ p = [] ∧ la = [] := by
    intro p c la h hf
    have hc : c = true := by simpa [Reads.Need] using h
    exact ⟨hc, hf hc⟩
  cases l with
  | nil =>
    obtain ⟨rfl, rfl, rfl⟩ := atEnd _ _ _ hr h1
    cases l' with
    | nil => obtain ⟨rfl, rfl, rfl⟩ := atEnd _ _ _ hq h2; exact ⟨rfl, rfl, rfl, h1, h2⟩
    | cons x r => simp [Reads.rest, linesOf] at h
  | cons x r =>
    cases l' with
    | nil => obtain ⟨rfl, rfl, rfl⟩ := atEnd _ _ _ hq h2; simp [Reads.rest, linesOf] at h
    | cons y r' =>
      have h0 := h
      simp only [Reads.rest, List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, h⟩ := h
      unfold Reads.line; dsimp only
      by_cases hb : (st.reverse.any fun f => f x) = true
      · rw [ite_eq_left hb, ite_eq_left hb]; exact ⟨rfl, h0, rfl, h1, h2⟩
      · rw [ite_eq_right hb, ite_eq_right hb]; exact ⟨rfl, h, rfl, h1, h2⟩
/-- A loop that asks for more until there is a line, and then does `K` with it: two of them that have the same text before them do the same, however the text comes. -/
theorem sim_lines {w w' : World (X × Reads) Val} (hw : w.out = tooLongV) (hw' : w'.out = tooLongV) {G G' : β → PM X (β ⊕ γ)} {K K' : β → Val → PM X (β ⊕ γ)}
    (hG : ∀ b s, G b s = if Reads.Need s.2 then (.ok (.inl b), (s.1, s.2.more)) else K b s.2.line.1 (s.1, s.2.line.2))
    (hG' : ∀ b s, G' b s = if Reads.Need s.2 then (.ok (.inl b), (s.1, s.2.more)) else K' b s.2.line.1 (s.1, s.2.line.2)) (hK : ∀ b v, Sim (K b v) (K' b v)) :
    ∀ (N n n' : Nat) (b : β), n + n' ≤ N → Sim (whileX w G n b) (whileX w' G' n' b) := by
  intro N; induction N with
  | zero => intro n n' b hN s t _; obtain rfl : n = 0 := by omega
            exact .inl (by unfold whileX; rw [hw]; rfl)
  | succ N ih =>
    intro n n' b hN
    cases n with
    | zero => exact fun s t _ => .inl (by unfold whileX; rw [hw]; rfl)
    | succ n =>
    cases n' with
    | zero => exact fun s t _ => .inr (.inl (by unfold whileX; rw [hw']; rfl))
    | succ n' =>
      intro s t h
      obtain ⟨h1, h2, h3, h4, h5⟩ := h
      by_cases a : Reads.Need s.2
      · obtain ⟨m1, m2, m3⟩ := more_rest s.2
        have := ih n (n' + 1) b (by omega) (s.1, s.2.more) t ⟨h1, m1.trans h2, m3.trans h3, m2 h4, h5⟩
        have e : whileX w G (n + 1) b s = whileX w G n b (s.1, s.2.more) := by
          conv => lhs; unfold whileX
          rw [bind_run, hG, ite_eq_left a]
        rw [e]; exact this
      · by_cases c : Reads.Need t.2
        · obtain ⟨m1, m2, m3⟩ := more_rest t.2
          have := ih (n + 1) n' b (by omega) s (t.1, t.2.more) ⟨h1, h2.trans m1.symm, h3.trans m3.symm, h4, m2 h5⟩
          have e : whileX w' G' (n' + 1) b t = whileX w' G' n' b (t.1, t.2.more) := by
            conv => lhs; unfold whileX
            rw [bind_run, hG', ite_eq_left c]
          rw [e]; exact this
        · obtain ⟨l1, l2, l3, l4, l5⟩ := line_same a c h2 h3 h4 h5
          have hk := hK b s.2.line.1 (s.1, s.2.line.2) (t.1, t.2.line.2) ⟨h1, l2, l3, l4, l5⟩
          have hs : Ends (G b s) (G' b t) := by rw [hG, hG', ite_eq_right a, ite_eq_right c, ← l1]; exact hk
          have := ends_bind (f := fun x => match x with | .inl b => whileX w G n b | .inr c => pure c) (f' := fun x => match x with | .inl b => whileX w' G' n' b | .inr c => pure c) hs (fun x => by
            cases x with
            | inl b => exact ih n n' b (by omega)
            | inr c => exact sim_pure c)
          unfold whileX; rw [bind_goOn, bind_goOn]; exact this

/-! ### The steps of two such worlds -/

section
variable (E : World X Val) (m : Val → T → Bool)
theorem sim_call0 {n : String} (hn : n ≠ "_.readline()") (a : List Val) : Sim (call0 E m n a) (call0 E m n a) := by
  unfold call0
  rw [ite_eq_right hn]
  refine sim_ite (sim_buf fun r q h1 h2 h3 h4 => ?_) (sim_ite ?_ (sim_ite (sim_buf fun r q h1 h2 h3 h4 => ⟨h1, by simp only [h2], h3, h4⟩) (sim_ite (sim_buf fun r q h1 h2 h3 h4 => ⟨h1, by simp only [h2], h3, h4⟩) (sim_ite (sim_pure _) (sim_low _)))))
  · obtain ⟨a1, a2, a3⟩ := more_rest r; obtain ⟨b1, b2, b3⟩ := more_rest q
    exact ⟨a1.trans (h1.trans b1.symm), a3.trans (h2.trans b3.symm), a2 h3, b2 h4⟩
  · split
    · exact sim_buf fun r q h1 h2 h3 h4 => ⟨by simp only [Reads.rest, List.cons_append] at h1 ⊢; rw [h1], h2, h3, h4⟩
    · exact sim_pure _
/-- The calls of two worlds with the same outside -/
def Calls (c c' : String → List Val → PM X Val) : Prop := (∀ n a, n ≠ "_.readline()" → Sim (c n a) (c' n a)) ∧ (∀ a, c "_.readline()" a = lineIn ∧ c' "_.readline()" a = lineIn) ∧
  (∀ a, c "yield _" a = onBuf Reads.more ∧ c' "yield _" a = onBuf Reads.more) ∧ (c "iter(_)" [input] = pure input ∧ c' "iter(_)" [input] = pure input) ∧ (c "iter(_)" [ended] = pure ended ∧ c' "iter(_)" [ended] = pure ended)
theorem calls0 : Calls (call0 E m) (call0 E m) :=
  ⟨fun n a h => sim_call0 E m h a, fun a => ⟨by simp [call0], by simp [call0]⟩, fun a => ⟨by simp [call0], by simp [call0]⟩, by simp [call0, isObj, input], by simp [call0, isObj, ended]⟩
end
section
variable {E : World X Val} {c c' : String → List Val → PM X Val} (hc : Calls c c')
include hc
local notation "W1" => worldP E c
local notation "W2" => worldP E c'
theorem sim_call {n : String} {a : List Val} (hn : n ≠ "_.readline()" := by decide) : Sim (World.call W1 n a) (World.call W2 n a) := hc.1 n a hn
omit hc in
theorem sim_attr {n : String} {o : Val} : Sim (World.attr W1 n o) (World.attr W2 n o) := by
  show Sim (if n = "_input" then _ else _) (if n = "_input" then _ else _)
  exact sim_ite (sim_pure _) (sim_low _)
omit hc in
theorem sim_set {n : String} {o v : Val} : Sim (World.setattr W1 n o v) (World.setattr W2 n o v) := sim_low _
omit hc in
theorem sim_num {n : String} {a : List Val} : Sim (World.num W1 n a) (World.num W2 n a) := sim_low _
omit hc in
theorem sim_test {n : String} {a : List Val} : Sim (World.test W1 n a) (World.test W2 n a) := sim_low _
omit hc in
theorem sim_truth {o : Val} : Sim (World.truth W1 o) (World.truth W2 o) := sim_low _
omit hc in
theorem sim_text {o : Val} : Sim (World.text W1 o) (World.text W2 o) := sim_low _
omit hc in
theorem ok_input (self : Val) : World.attr (worldP E c) "_input" self = pure input := by simp [worldP]
omit hc in
theorem w_call (n : String) (a : List Val) : World.call (worldP E c) n a = c n a := rfl
omit hc in
theorem w_next (s : X × Reads) : World.next (worldP E c) input s = (.ok (match s.2.line.1 with | .str [] => none | v => some v), (s.1, s.2.line.2)) := rfl
theorem sim_readOn (n n' : Nat) (self : Val) : Sim (readOn W1 n self) (readOn W2 n' self) := by
  unfold readOn
  have pass : ∀ (c : String → List Val → PM X Val), (∀ a, c "_.readline()" a = lineIn) → (∀ a, c "yield _" a = onBuf Reads.more) → ∀ (b : Unit) (s : X × Reads),
      (do let line ← (worldP E c).call "_.readline()" [← (worldP E c).attr "_input" self]
          if (worldP E c).same line (need (worldP E c)) = true then do_ (worldP E c) "yield _" [need (worldP E c)]; return .inl () else return .inr line : PM X (Unit ⊕ Val)) s =
      if Reads.Need s.2 then (.ok (.inl b), (s.1, s.2.more)) else (pure (.inr s.2.line.1) : PM X (Unit ⊕ Val)) (s.1, s.2.line.2) := by
    intro c h1 h2 b s
    rw [ok_input, bind_run, pure_run]; dsimp only
    rw [bind_run, w_call, h1]; unfold lineIn; dsimp only
    rcases s with ⟨x, ⟨l, p, cl, st, la⟩⟩
    cases l with
    | nil =>
      cases cl with
      | true => rw [ite_eq_right (show ¬Reads.Need ⟨[], p, true, st, la⟩ by simp [Reads.Need])]; rfl
      | false =>
        rw [ite_eq_left (show Reads.Need ⟨[], p, false, st, la⟩ from ⟨rfl, rfl⟩), ite_eq_left (by rfl), bind_run]
        unfold do_; rw [bind_run, w_call, h2]; rfl
    | cons y r =>
      rw [ite_eq_right (show ¬Reads.Need ⟨y :: r, p, cl, st, la⟩ by simp [Reads.Need])]
      have hs : (worldP E c).same (Reads.line ⟨y :: r, p, cl, st, la⟩).1 (need (worldP E c)) = false := by unfold Reads.line; dsimp only; split <;> rfl
      rw [hs]; rfl
  exact sim_lines rfl rfl (K := fun _ v => pure (.inr v)) (K' := fun _ v => pure (.inr v)) (pass c (fun a => (hc.2.1 a).1) (fun a => (hc.2.2.1 a).1)) (pass c' (fun a => (hc.2.1 a).2) (fun a => (hc.2.2.1 a).2)) (fun _ _ => sim_pure _) _ n n' () (Nat.le_refl _)
/-- One pass of a loop over the lines, after the line is known -/
def withLine (f : β → Val → PM X (β ⊕ γ)) (fin : β → γ) (b : β) : Val → PM X (β ⊕ γ)
  | .str [] => pure (.inr (fin b))
  | v => f b v
theorem sim_forLines (n n' : Nat) (self : Val) (b : β) {f f' : β → Val → PM X (β ⊕ γ)} (hf : ∀ b l, Sim (f b l) (f' b l)) (fin : β → γ) : Sim (forLines W1 n self b f fin) (forLines W2 n' self b f' fin) := by
  have pass : ∀ (c : String → List Val → PM X Val) (f : β → Val → PM X (β ⊕ γ)), (∀ a, c "yield _" a = onBuf Reads.more) → ∀ (b : β) (s : X × Reads),
      (do match ← (worldP E c).next input with
          | some line => if (worldP E c).same line (need (worldP E c)) = true then do_ (worldP E c) "yield _" [need (worldP E c)]; return .inl b else f b line
          | none => return .inr (fin b) : PM X (β ⊕ γ)) s =
      if Reads.Need s.2 then (.ok (.inl b), (s.1, s.2.more)) else withLine f fin b s.2.line.1 (s.1, s.2.line.2) := by
    intro c f h2 b s
    rw [bind_run, w_next]; dsimp only
    rcases s with ⟨x, ⟨l, p, cl, st, la⟩⟩
    cases l with
    | nil =>
      cases cl with
      | true => rw [ite_eq_right (show ¬Reads.Need ⟨[], p, true, st, la⟩ by simp [Reads.Need])]; rfl
      | false =>
        rw [ite_eq_left (show Reads.Need ⟨[], p, false, st, la⟩ from ⟨rfl, rfl⟩)]
        show (if (worldP E c).same (.obj "NeedMoreData") (need (worldP E c)) = true then _ else _ : PM X (β ⊕ γ)) _ = _
        rw [ite_eq_left (by rfl), bind_run]
        unfold do_; rw [bind_run, w_call, h2]; rfl
    | cons y r =>
      rw [ite_eq_right (show ¬Reads.Need ⟨y :: r, p, cl, st, la⟩ by simp [Reads.Need])]
      unfold Reads.line; dsimp only
      rcases Bool.eq_false_or_eq_true (st.reverse.any fun f => f y) with hb | hb
      · rw [ite_eq_left hb]; rfl
      · rw [ite_eq_right (by rw [hb]; simp)]
        cases y with
        | nil => rfl
        | cons z y => rfl
  have go : ∀ (c : String → List Val → PM X Val) (f : β → Val → PM X (β ⊕ γ)) (n : Nat) (s : X × Reads), c "iter(_)" [input] = pure input →
      forLines (worldP E c) n self b f fin s = whileX (worldP E c) (fun b => do match ← (worldP E c).next input with
          | some line => if (worldP E c).same line (need (worldP E c)) = true then do_ (worldP E c) "yield _" [need (worldP E c)]; return .inl b else f b line
          | none => return .inr (fin b)) n b s := by
    intro c f n s h
    unfold forLines overE
    rw [ok_input, bind_run, pure_run]; dsimp only
    rw [bind_run, w_call, h, pure_run]; dsimp only
    congr 1; funext b; congr 1; funext x; cases x <;> rfl
  intro s t h
  rw [go c f n s hc.2.2.2.1.1, go c' f' n' t hc.2.2.2.1.2]
  refine sim_lines rfl rfl (K := withLine f fin) (K' := withLine f' fin) (pass c f (fun a => (hc.2.2.1 a).1)) (pass c' f' (fun a => (hc.2.2.1 a).2)) (fun b v => ?_) _ n n' b (Nat.le_refl _) s t h
  unfold withLine; split
  · exact sim_pure _
  · exact hf _ _

/-! ### The bodies -/

omit hc in
theorem sim_none {v : Val} {t : Bool} {a b a' b' : PM X α} (h : Sim a a') (h' : Sim b b') : Sim (if World.isNone W1 v = t then a else b) (if World.isNone W2 v = t then a' else b') := sim_ite (c := Val.isNone v = t) h h'
/-- Goes through a body step by step -/
macro "sims" : tactic => `(tactic| repeat' (first
  | exact sim_pure _ | exact sim_raise _ | exact sim_attr | exact sim_set | exact sim_num | exact sim_test | exact sim_truth | exact sim_text | exact sim_call ‹_› | assumption
  | with_reducible refine sim_bind ?_ fun _ => ?_ | with_reducible refine sim_ite ?_ ?_ | with_reducible refine sim_none ?_ ?_))
/-- What `_parsegen()` of a part is in the two worlds: a run up to the end -/
def Parts (c c' : String → List Val → PM X Val) (self : Val) : Prop := ∃ g g' : PM X Unit, Sim g g' ∧ c "_._parsegen()" [self] = (do g; return ended) ∧ c' "_._parsegen()" [self] = (do g'; return ended)
theorem sim_runPart {self : Val} (hp : Parts c c' self) (n n' : Nat) : Sim (runPart W1 n self) (runPart W2 n' self) := by
  obtain ⟨g, g', hg, h1, h2⟩ := hp
  have go : ∀ (c : String → List Val → PM X Val) (g : PM X Unit) (n : Nat), c "_._parsegen()" [self] = (do g; return ended) → c "iter(_)" [ended] = pure ended →
      runPart (worldP E c) n self = (do g; whileX (worldP E c) (fun _ => return .inr ()) n ()) := by
    intro c g n h1 h2; funext s
    unfold runPart overE
    rw [bind_run, w_call, h1, bind_run, bind_run]
    rcases g s with ⟨e | a, u⟩
    · rfl
    · dsimp only; rw [pure_run]; dsimp only; rw [bind_run, w_call, h2, pure_run]; dsimp only
      congr 1
  rw [go c g n h1 hc.2.2.2.2.1, go c' g' n' h2 hc.2.2.2.2.2]
  exact sim_bind hg fun _ => sim_while rfl rfl (fun _ => sim_pure _) n n' ()
theorem sim_noteCur (self : Val) (t : String) (a : List Val) (ht : t ≠ "_.readline()") : Sim (noteCur W1 self t a) (noteCur W2 self t a) := by
  unfold noteCur do_; refine sim_bind (sim_call hc ht) fun _ => ?_; sims
theorem sim_setLines (self : Val) (l : List Val) : Sim (setLines W1 self l) (setLines W2 self l) := by unfold setLines do_ join; sims
theorem sim_boundaryMatch (a b : Val) : Sim (boundaryMatch W1 a b) (boundaryMatch W2 a b) := by unfold boundaryMatch asks; sims
theorem sim_cutEnd (a b : Val) : Sim (cutEnd W1 a b) (cutEnd W2 a b) := by unfold cutEnd; sims
theorem sim_allLines (n n' : Nat) (self : Val) (b : List Val) : Sim (allLines W1 n self b) (allLines W2 n' self b) := sim_forLines hc n n' self b (fun _ _ => sim_pure _) _
theorem sim_headLines (n n' : Nat) (self : Val) : Sim (headLines W1 n self) (headLines W2 n' self) := by
  unfold headLines; refine sim_forLines hc n n' self _ (fun b l => ?_) _
  have := sim_noteCur (E := E) hc self "errors.MissingHeaderBodySeparatorDefect()" [] (by decide)
  unfold asks do_; sims
theorem sim_restRaw (n n' : Nat) (self : Val) : Sim (restRaw W1 n self) (restRaw W2 n' self) := by
  unfold restRaw; refine sim_bind (sim_while rfl rfl (fun b => ?_) n n' _) fun _ => sim_setLines hc _ _
  have := sim_readOn (E := E) hc n n' self
  sims
theorem sim_statusBlocks {self : Val} (hp : Parts c c' self) (n n' : Nat) : Sim (statusBlocks W1 n self) (statusBlocks W2 n' self) := by
  unfold statusBlocks; refine sim_while rfl rfl (fun b => ?_) n n' _
  have h1 := sim_readOn (E := E) hc n n' self
  have h2 := sim_runPart (E := E) hc hp n n'
  unfold do_; sims
theorem sim_endPreamble (self line : Val) (pre : List Val) : Sim (endPreamble W1 self line pre) (endPreamble W2 self line pre) := by
  have := fun a b => sim_cutEnd (E := E) hc a b
  unfold endPreamble do_ join; sims
  all_goals first | exact this _ _ | skip
theorem sim_skipBounds (n n' : Nat) (self sep : Val) : Sim (skipBounds W1 n self sep) (skipBounds W2 n' self sep) := by
  unfold skipBounds; refine sim_while rfl rfl (fun b => ?_) n n' _
  have h1 := sim_readOn (E := E) hc n n' self
  have h4 := fun a b => sim_boundaryMatch (E := E) hc a b
  unfold do_; sims
  all_goals first | exact h4 _ _ | skip
theorem sim_cutLast (self : Val) : Sim (cutLast W1 self) (cutLast W2 self) := by
  have := fun a b => sim_cutEnd (E := E) hc a b
  unfold cutLast; sims
  all_goals first | exact this _ _ | skip
theorem sim_onePart {self : Val} (hp : Parts c c' self) (n n' : Nat) (sep : Val) : Sim (onePart W1 n self sep) (onePart W2 n' self sep) := by
  have h1 := sim_runPart (E := E) hc hp n n'
  have h2 := sim_cutLast (E := E) hc self
  unfold onePart do_; sims
theorem sim_partsLoop {self : Val} (hp : Parts c c' self) (n n' : Nat) (sep : Val) : Sim (partsLoop W1 n self sep) (partsLoop W2 n' self sep) := by
  unfold partsLoop; refine sim_while rfl rfl (fun b => ?_) n n' _
  rcases b with ⟨pre, capt⟩
  have h1 := sim_readOn (E := E) hc n n' self
  have h2 := sim_onePart (E := E) hc hp n n' sep
  have h3 := sim_skipBounds (E := E) hc n n' self sep
  have h4 := fun a b => sim_boundaryMatch (E := E) hc a b
  have h5 := fun a b c => sim_endPreamble (E := E) hc a b c
  unfold asks; sims
  all_goals first | exact h4 _ _ | exact h5 _ _ _ | skip
theorem sim_noStart (n n' : Nat) (self : Val) (pre : List Val) : Sim (noStart W1 n self pre) (noStart W2 n' self pre) := by
  unfold noStart join
  refine sim_bind (sim_noteCur hc _ _ _ (by decide)) fun _ => sim_bind (sim_setLines hc _ _) fun _ => sim_bind (sim_forLines hc n n' self _ (fun _ _ => sim_pure _) _) fun _ => ?_
  sims
theorem sim_epilogue (n n' : Nat) (self sep : Val) : Sim (epilogue W1 n self sep) (epilogue W2 n' self sep) := by
  have h1 := fun b => sim_allLines (E := E) hc n n' self b
  unfold epilogue join; sims
  all_goals first | exact h1 _ | skip
theorem sim_oneOf (x : Val) (l : List String) : Sim (oneOf W1 x l) (oneOf W2 x l) := by
  unfold oneOf
  have : ∀ (l : List String) (b : Unit), Sim (seekX (fun (_ : Unit) t => do if (← (W1).test "_ == _" [x, (W1).s t]) = true then return .inr () else return .inl ()) l b : PM X (Option Unit))
      (seekX (fun (_ : Unit) t => do if (← (W2).test "_ == _" [x, (W2).s t]) = true then return .inr () else return .inl ()) l b) := by
    intro l; induction l with
    | nil => intro b; exact sim_pure _
    | cons t r ih =>
      intro b; unfold seekX; refine sim_bind (sim_bind sim_test fun _ => sim_ite (sim_pure _) (sim_pure _)) fun y => ?_
      cases y with
      | inl b => exact ih b
      | inr c => exact sim_pure _
  exact sim_bind (this l ()) fun _ => sim_pure _
theorem sim_multiBody {self : Val} (hp : Parts c c' self) (n n' : Nat) : Sim (multiBody W1 n self) (multiBody W2 n' self) := by
  have h1 := fun b => sim_allLines (E := E) hc n n' self b
  have h2 := fun b => sim_partsLoop (E := E) hc hp n n' b
  have h3 := fun b => sim_noStart (E := E) hc n n' self b
  have h4 := fun b => sim_epilogue (E := E) hc n n' self b
  have h5 := fun x l => sim_oneOf (E := E) hc x l
  have h6 := fun l => sim_setLines (E := E) hc self l
  unfold multiBody add; dsimp only; sims
  all_goals first | exact h1 _ | exact h2 _ | exact h3 _ | exact h4 _ | exact h5 _ _ | exact h6 _ | exact sim_noteCur hc _ _ _ (by decide) | skip
theorem sim_parsegen {self : Val} (hp : Parts c c' self) (n n' : Nat) : Sim (parsegen W1 n self) (parsegen W2 n' self) := by
  have h1 := sim_headLines (E := E) hc n n' self
  have h2 := sim_restRaw (E := E) hc n n' self
  have h3 := sim_statusBlocks (E := E) hc hp n n'
  have h4 := sim_runPart (E := E) hc hp n n'
  have h5 := sim_multiBody (E := E) hc hp n n'
  have h6 := fun b => sim_allLines (E := E) hc n n' self b
  have h7 := fun l => sim_setLines (E := E) hc self l
  unfold parsegen do_; sims
  all_goals first | exact h6 _ | exact h7 _ | skip
theorem sim_storeHeader (self : Val) (l : List Val) : Sim (storeHeader W1 self l) (storeHeader W2 self l) := by unfold storeHeader do_; sims
theorem sim_headerLine (self : Val) (m : Nat) (name : Val) (value : List Val) (line : Val) (i : Nat) : Sim (headerLine W1 self m name value line i) (headerLine W2 self m name value line i) := by
  have h1 := fun l => sim_storeHeader (E := E) hc self l
  have h2 := fun a b => sim_cutEnd (E := E) hc a b
  unfold headerLine isIn idx asks do_; sims
  all_goals first | exact h1 _ | exact h2 _ _ | exact sim_noteCur hc _ _ _ (by decide) | skip
theorem sim_parseHeaders (a : Val × List Val) : Sim (parseHeaders W1 a) (parseHeaders W2 a) := by
  rcases a with ⟨self, lines⟩
  have h1 := fun l => sim_storeHeader (E := E) hc self l
  unfold parseHeaders
  refine sim_bind (sim_eachE (fun b x => ?_) _ _ _) fun _ => ?_
  · exact sim_headerLine hc _ _ _ _ _ _
  · sims
    all_goals first | exact h1 _ | skip
theorem sim_feedClose (self : Val) : Sim (feedClose W1 self) (feedClose W2 self) := by unfold feedClose andB asks do_; sims
end

/-! ### The law -/

theorem calls1 (E : World X Val) (m : Val → T → Bool) {g g' : Val → PM X Unit} (hg : ∀ v, Sim (g v) (g' v)) : Calls (call1 E m g) (call1 E m g') := by
  refine ⟨fun n a h => ?_, fun a => ⟨by simp [call1, call0], by simp [call1, call0]⟩, fun a => ⟨by simp [call1, call0], by simp [call1, call0]⟩, by simp [call1, call0, isObj, input], by simp [call1, call0, isObj, ended]⟩
  unfold call1
  exact sim_ite (sim_bind (hg _) fun _ => sim_pure _) (sim_ite (sim_bind (sim_parseHeaders (calls0 E m) _) fun _ => sim_pure _) (sim_call0 E m h a))
theorem genAt_sim (E : World X Val) (m : Val → T → Bool) (n n' : Nat) : ∀ (k k' : Nat) (self : Val), Sim (genAt E m n k self) (genAt E m n' k' self)
  | 0, _, _ => fun s t _ => .inl rfl
  | _, 0, _ => fun s t _ => .inr (.inl rfl)
  | k + 1, k' + 1, self => by
    have ih := genAt_sim E m n n' k k'
    unfold genAt
    exact sim_parsegen (calls1 E m ih) ⟨_, _, ih self, by simp [call1], by simp [call1]⟩ n n'
/-- A text may be fed in any pieces. For every outside that does not see the buffer, all matchers of the end, every start and all pieces `ds` and `ds'` of the same text: if both runs end within their numbers of passes and depths, they give the same message or raise the same exception, and leave the outside in the same state. -/
def PiecesGiveTheMessage : Prop := ∀ {X : Type} (E : World X Val) (m : Val → T → Bool) (self : Val) (x : X) (ds ds' : List T) (n n' k k' : Nat), ds.flatten = ds'.flatten →
  (feedParse E m n k self ds x).1 ≠ .error tooLongV → (feedParse E m n' k' self ds' x).1 ≠ .error tooLongV → feedParse E m n k self ds x = feedParse E m n' k' self ds' x
theorem piecesGiveTheMessage_proven : PiecesGiveTheMessage := by
  intro X E m self x ds ds' n n' k k' h h1 h2
  have hr : Rel (x, (⟨[], [], false, [], ds⟩ : Reads)) (x, ⟨[], [], false, [], ds'⟩) := ⟨rfl, by simp only [Reads.rest, List.nil_append]; rw [h], rfl, fun h => by simp at h, fun h => by simp at h⟩
  have := sim_bind (genAt_sim E m n n' k k' self) (fun _ => sim_feedClose (E := E) (calls0 E m) self) _ _ hr
  rcases this with h | h | ⟨h, h', _⟩
  · exact absurd h h1
  · exact absurd h h2
  · exact Prod.ext h h'
end
end PyLean.CoreLibs.EmailRest
