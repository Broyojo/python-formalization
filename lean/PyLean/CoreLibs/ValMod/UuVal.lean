import PyLean.CoreLibs.ValMod.Gw
import PyLean.CoreLibs.EmailMod.MsgOne
import PyLean.TextLibs.BinasciiProps3
import PyLean.TextLibs.Rt.Opt

/-!
`_decode_uu` on actual bytes: Lib/email/message.py:110-138

The state is what is left in the iterator of the lines.
-/

namespace PyLean.CoreLibs.ValMod.Uu

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.EmailMod
open PyLean.CoreLibs.Cli (raise cs bind_run pure_run raise_run)
open PyLean.TextLibs.Binascii (a2bUuBytes b2aUu b2aUuLoop uuDrain uuChar)

abbrev It := List V
/-- `b.splitlines()` -/
def splitB (b : T) : List T := StrSearch.bytesSplitlines b false
/-- `int(b, base=8)` of bytes: other than for a str, a byte from 128 on is no digit, and 1C to 1F are no white space. -/
def oct (b : T) : Option Int := if b.all (fun c => decide (c < 128) && !(decide (28 ≤ c) && decide (c ≤ 31))) = true then TextLibs.Rt.intB 8 b else none
def msgOf : PyExc → T | .named _ m => cs m | _ => []
def a2b (l : T) : Except V T := match a2bUuBytes l with | .ok d => .ok d | .error e => .error (.exc "binascii.Error" [.str (msgOf e)])
def wsB (c : Nat) : Bool := c == 32 || c == 9 || c == 13 || c == 10 || c == 12
def stripB (l : T) : T := ((l.dropWhile wsB).reverse.dropWhile wsB).reverse
def uuC (n : String) (a : List V) : M It V V := match n, a with
  | "_.splitlines()", [.byt b] => pure (.lst ((splitB b).map .byt))
  | "iter(_)", [.lst l] => fun _ => (.ok (.name "it"), l)
  | "iter(_)", [.name x] => pure (.name x)
  | "_.startswith(_)", [.byt l, .byt p] => pure (.bool (p.isPrefixOf l))
  | "_.removeprefix(_)", [.byt l, .byt p] => pure (.byt (if p.isPrefixOf l = true then l.drop p.length else l))
  | "_.partition(_)", [.byt l, .byt [c]] => pure (if c ∈ l then .tup [.byt (l.takeWhile (· != c)), .byt [c], .byt ((l.dropWhile (· != c)).drop 1)] else .tup [.byt l, .byt [], .byt []])
  | "int(_, base=_)", [.byt m, .int 8] => match oct m with | some n => pure (.int n) | none => raise (.exc "ValueError" [])
  | "_.strip(_)", [.byt l, _] => pure (.byt (stripB l))
  | "binascii.a2b_uu(_)", [.byt l] => fun s => ((a2b l).map .byt, s)
  | "_[_]", [.byt (c :: _), .int 0] => pure (.int c)
  | "_[:_]", [.byt l, .int n] => pure (.byt (l.take n.toNat))
  | "_.join(_)", [_, .lst l] => pure (.byt (l.flatMap fun v => match v with | .byt b => b | _ => []))
  | _, _ => unmodelled
def Wuu : World It V := { vW (fun _ _ => none) cmps with
  call := uuC
  isExc := fun c v => isExcV c v || (match v with | .exc d _ => c == "ValueError" && d == "binascii.Error" | _ => false)
  test := fun n a => match n, a with
    | "_ == _", [.byt a, .byt b] => pure (a == b)
    | _, _ => unmodelled
  num := fun n a => match n, a with | "_[_]", [.byt (c :: _), .int 0] => pure c | _, _ => unmodelled
  triple := fun v => match v with | .tup [a, b, c] => pure (a, b, c) | _ => unmodelled
  glob := fun n => if n = "b'begin '" then .byt (cs "begin ") else if n = "b' '" then .byt [32] else if n = "b'end'" then .byt (cs "end") else .byt []
  next := fun _ s => match s with | [] => (.ok none, []) | x :: r => (.ok (some x), r) }
def uuF (b : T) : Except V V := (decodeUu Wuu ((splitB b).length + 1) (.byt b) []).1

/-! ### The laws -/

/-- `begin`, a blank, an octal number as int reads it, and then nothing or a blank and any text -/
def Begin (l : T) : Prop := ∃ m r, l = cs "begin " ++ m ++ r ∧ 32 ∉ m ∧ (oct m).isSome ∧ (r = [] ∨ r.head? = some 32)
/-- What a line of the data stands for: a2b_uu of it; or, if that fails, of its first bytes, as many as its length byte asks for -/
def LineIs (l : T) (r : Except V T) : Prop := (∃ d, a2b l = .ok d ∧ r = .ok d) ∨ ∃ e c l', a2b l = .error e ∧ l = c :: l' ∧ r = a2b (l.take ((((c : Int) - 32) % 64 * 4 + 5) / 3).toNat)
/-- The lines after `begin`: to the line `end`, or to the last one -/
inductive Data : List T → Except V T → Prop
  | last : Data [] (.ok [])
  | done {l r} : l ≠ [] → stripB l = cs "end" → Data (l :: r) (.ok [])
  | short {r} : Data ([] :: r) (.error (.exc "ValueError" [.str (cs "Truncated input")]))
  | more {l r d x} : l ≠ [] → stripB l ≠ cs "end" → LineIs l (.ok d) → Data r x → Data (l :: r) (x.map (d ++ ·))
  | bad {l r e} : l ≠ [] → stripB l ≠ cs "end" → LineIs l (.error e) → Data (l :: r) (.error e)
/-- A line of uuencode for at most 45 bytes, as binascii.b2a_uu writes it, without the line feed -/
def uuEnc (bt : Bool) (d : T) : T := (if (bt && d.isEmpty) = true then 96 else 32 + d.length) :: b2aUuLoop bt (d.length + 3) d 0 0
def Plain (l : T) : Prop := ∀ c ∈ l, c ≠ 10 ∧ c ≠ 13
def UuLaw (f : T → Except V V) : Prop :=
  (∀ b, (∀ l ∈ splitB b, ¬Begin l) → f b = .error (.exc "ValueError" [.str (cs "`begin` line not found")])) ∧
  (∀ b pre l rest, splitB b = pre ++ l :: rest → (∀ x ∈ pre, ¬Begin x) → Begin l → ∃ r, Data rest r ∧ f b = r.map .byt) ∧
  ∀ (nl : T) (pre : List T) (m name : T) (bt : Bool) (ds : List T) (tail : T), nl = [10] ∨ nl = [13, 10] → (∀ l ∈ pre, Plain l ∧ ¬Begin l) → m ≠ [] → (∀ c ∈ m, 48 ≤ c ∧ c ≤ 55) → Plain name →
    (∀ d ∈ ds, d.length ≤ 45 ∧ ∀ c ∈ d, c < 256) → (tail = [] ∨ ∃ t, tail = nl ++ t) →
    f (pre.flatMap (· ++ nl) ++ (cs "begin " ++ m ++ 32 :: name ++ nl) ++ ds.flatMap (fun d => uuEnc bt d ++ nl) ++ cs "end" ++ tail) = .ok (.byt ds.flatten)

/-! ### The loops -/

def goE {β γ : Type} (step : β → V → Except V (β ⊕ γ)) (fin : β → γ) : List V → β → Except V γ × It
  | [], b => (.ok (fin b), [])
  | x :: r, b => match step b x with
    | .ok (.inl b) => goE step fin r b
    | .ok (.inr c) => (.ok c, r)
    | .error e => (.error e, r)
theorem while_go {β γ : Type} (F : β → M It V (β ⊕ γ)) (step : β → V → Except V (β ⊕ γ)) (fin : β → γ) (h0 : ∀ b, F b [] = (.ok (.inr (fin b)), [])) (h1 : ∀ b (t : T) r, F b (.byt t :: r) = (step b (.byt t), r)) :
    ∀ (l : List V) (n : Nat) (b : β), l.length < n → (∀ x ∈ l, ∃ t, x = .byt t) → whileX Wuu F n b l = goE step fin l b
  | [], n + 1, b, _, _ => by rw [whileX, bind_run, h0]; rfl
  | x :: r, n + 1, b, hn, hx => by
    obtain ⟨t, rfl⟩ := hx x (by simp)
    rw [whileX, bind_run, h1, goE]
    cases step b (.byt t) with
    | error e => rfl
    | ok y => cases y with
      | inl b => exact while_go F step fin h0 h1 r n b (by simpa using hn) fun x h => hx x (by simp [h])
      | inr c => rfl
theorem over_go {β γ : Type} (body : β → V → M It V (β ⊕ γ)) (step : β → V → Except V (β ⊕ γ)) (fin : β → γ) (h : ∀ b (x : T) s, body b (.byt x) s = (step b (.byt x), s))
    (l : List V) (n : Nat) (b : β) (hn : l.length < n) (hx : ∀ x ∈ l, ∃ t, x = .byt t) : overE Wuu n (.name "it") b body fin l = goE step fin l b := by
  unfold overE
  rw [bind_run, show Wuu.call "iter(_)" [.name "it"] l = (.ok (.name "it"), l) from rfl]
  dsimp only
  refine while_go _ step fin ?_ ?_ l n b hn hx
  · intro b; rfl
  · intro b t r; exact h b t r
theorem go_rest {β γ : Type} (step : β → V → Except V (β ⊕ γ)) (fin : β → γ) : ∀ (l : List V) (b : β), (goE step fin l b).2.length ≤ l.length ∧ ∀ x ∈ (goE step fin l b).2, x ∈ l
  | [], b => ⟨Nat.le_refl _, fun _ h => h⟩
  | x :: r, b => by
    rw [goE]
    cases step b x with
    | error e => exact ⟨by simp, fun y h => by simp at h ⊢; exact .inr h⟩
    | ok y => cases y with
      | inl b => have := go_rest step fin r b; exact ⟨by simp; omega, fun y h => List.mem_cons_of_mem _ (this.2 y h)⟩
      | inr c => exact ⟨by simp, fun y h => by simp at h ⊢; exact .inr h⟩
def beginB (l : T) : Bool := (cs "begin ").isPrefixOf l && (oct ((l.drop 6).takeWhile (· != 32))).isSome
theorem takeW_self (t : T) (h : 32 ∉ t) : t.takeWhile (· != 32) = t := by
  induction t with
  | nil => rfl
  | cons c t ih =>
    have hc : (c != 32) = true := by simp; rintro rfl; exact h (by simp)
    rw [List.takeWhile_cons, if_pos hc, ih fun h' => h (by simp [h'])]
theorem isBegin_run (l : T) (s : It) : isBegin Wuu (.byt l) s = (.ok (beginB l), s) := by
  unfold isBegin beginB
  rw [bind_run, show asks Wuu "_.startswith(_)" [.byt l, Wuu.glob "b'begin '"] s = (.ok ((cs "begin ").isPrefixOf l), s) from rfl]; dsimp only
  cases hp : (cs "begin ").isPrefixOf l with
  | false => rfl
  | true =>
    rw [if_neg (by simp), bind_run, show Wuu.call "_.removeprefix(_)" [.byt l, Wuu.glob "b'begin '"] s = (.ok (.byt (if (cs "begin ").isPrefixOf l = true then l.drop 6 else l)), s) from rfl, hp]; dsimp only
    rw [if_pos rfl]
    rw [bind_run, show Wuu.call "_.partition(_)" [.byt (l.drop 6), Wuu.glob "b' '"] s = (.ok (if 32 ∈ l.drop 6 then .tup [.byt ((l.drop 6).takeWhile (· != 32)), .byt [32], .byt (((l.drop 6).dropWhile (· != 32)).drop 1)] else .tup [.byt (l.drop 6), .byt [], .byt []]), s) from rfl]; dsimp only
    have key : ∀ (m a b : V) (m' : T), m = .byt m' → ((do
        let (mode, _, _) ← Wuu.triple (.tup [m, a, b])
        Cli.tryX (do do_ Wuu "int(_, base=_)" [mode, Wuu.int 8]; return true) (on Wuu "ValueError" fun _ => return false) : M It V Bool) s) = (.ok (oct m').isSome, s) := by
      rintro m a b m' rfl
      rw [bind_run, show Wuu.triple (.tup [.byt m', a, b]) s = (.ok (.byt m', a, b), s) from rfl]; dsimp only
      unfold Cli.tryX do_
      rw [bind_run, bind_run, show Wuu.call "int(_, base=_)" [.byt m', Wuu.int 8] s = (match oct m' with | some n => pure (.int n) | none => raise (.exc "ValueError" []) : M It V V) s from rfl]
      cases oct m' <;> rfl
    by_cases h : 32 ∈ l.drop 6
    · rw [if_pos h]; exact key _ _ _ _ rfl
    · rw [if_neg h, takeW_self _ h]; exact key _ _ _ _ rfl
theorem beginB_iff (l : T) : beginB l = true ↔ Begin l := by
  unfold beginB Begin
  rw [Bool.and_eq_true, List.isPrefixOf_iff_prefix]
  constructor
  · rintro ⟨⟨r, rfl⟩, h⟩
    rw [show (cs "begin " ++ r).drop 6 = r from rfl] at h
    refine ⟨r.takeWhile (· != 32), r.dropWhile (· != 32), by rw [List.append_assoc, List.takeWhile_append_dropWhile], fun hm => ?_, h, ?_⟩
    · have := List.all_eq_true.1 (List.all_takeWhile (l := r) (p := (· != 32))) 32 hm; simp at this
    · cases hd : r.dropWhile (· != 32) with
      | nil => exact .inl rfl
      | cons c t =>
        right
        have := List.head?_dropWhile_not (p := (· != 32)) (l := r); rw [hd] at this; simp at this; simp [this]
  · rintro ⟨m, r, rfl, h1, h2, h3⟩
    refine ⟨⟨m ++ r, by simp⟩, ?_⟩
    rw [show (cs "begin " ++ m ++ r).drop 6 = m ++ r from rfl]
    have : (m ++ r).takeWhile (· != 32) = m := by
      rw [List.takeWhile_append_of_pos (fun x hx => by simp; rintro rfl; exact h1 hx)]
      rcases h3 with rfl | h3
      · simp
      · cases r with
        | nil => simp
        | cons c r => injection h3 with h3; subst h3; simp
    rw [this]; exact h2
def lineR (l : T) : Except V T := match a2b l with | .ok d => .ok d | .error e => match l with | c :: _ => a2b (l.take ((((c : Int) - 32) % 64 * 4 + 5) / 3).toNat) | [] => .error e
theorem uuLine_run (c : Nat) (l : T) (s : It) : uuLine Wuu (.byt (c :: l)) s = ((lineR (c :: l)).map .byt, s) := by
  unfold uuLine Cli.tryX lineR
  rw [show Wuu.call "binascii.a2b_uu(_)" [.byt (c :: l)] s = ((a2b (c :: l)).map .byt, s) from rfl]
  cases h : a2b (c :: l) with
  | ok d => rfl
  | error e =>
    have he : ∃ t, e = .exc "binascii.Error" [.str t] := by unfold a2b at h; split at h <;> cases h; exact ⟨_, rfl⟩
    obtain ⟨t, rfl⟩ := he
    rfl
theorem lineIs (c : Nat) (l : T) : LineIs (c :: l) (lineR (c :: l)) := by
  unfold LineIs lineR
  cases h : a2b (c :: l) with
  | ok d => exact .inl ⟨d, rfl, rfl⟩
  | error e => exact .inr ⟨e, c, l, rfl, rfl, rfl⟩
def step1 : Unit → V → Except V (Unit ⊕ Bool) := fun _ x => match x with | .byt l => .ok (if beginB l = true then .inr true else .inl ()) | _ => .error .none
def step2 : List V → V → Except V (List V ⊕ List V) := fun a x => match x with
  | .byt l => if l.isEmpty = true then .error (.exc "ValueError" [.str (cs "Truncated input")]) else if stripB l = cs "end" then .ok (.inr a) else (lineR l).map fun d => .inl (a ++ [.byt d])
  | _ => .error .none
theorem go1_none : ∀ ls : List T, (∀ l ∈ ls, beginB l = false) → goE step1 (fun _ => false) (ls.map .byt) () = (.ok false, [])
  | [], _ => rfl
  | l :: ls, h => by
    rw [List.map_cons, goE, show step1 () (.byt l) = .ok (.inl ()) by unfold step1; simp [h l (by simp)]]
    exact go1_none ls fun x hx => h x (by simp [hx])
theorem go1_some (l : T) (rest : List T) (hl : beginB l = true) : ∀ pre : List T, (∀ l ∈ pre, beginB l = false) → goE step1 (fun _ => false) ((pre ++ l :: rest).map .byt) () = (.ok true, rest.map .byt)
  | [], _ => by rw [List.nil_append, List.map_cons, goE, show step1 () (.byt l) = .ok (.inr true) by unfold step1; simp [hl]]
  | x :: pre, h => by
    rw [List.cons_append, List.map_cons, goE, show step1 () (.byt x) = .ok (.inl ()) by unfold step1; simp [h x (by simp)]]
    exact go1_some l rest hl pre fun x hx => h x (by simp [hx])
def J (l : List V) : T := l.flatMap fun v => match v with | .byt b => b | _ => []
/-- Both loops and the end -/
theorem uuF_run (b : T) : uuF b = match goE step1 (fun _ => false) ((splitB b).map .byt) () with
    | (.ok true, r) => (goE step2 id r []).1.map fun l => .byt (J l)
    | (.ok false, _) => .error (.exc "ValueError" [.str (cs "`begin` line not found")])
    | (.error e, _) => .error e := by
  unfold uuF decodeUu
  have a1 : Wuu.call "_.splitlines()" [.byt b] [] = (.ok (.lst ((splitB b).map .byt)), []) := rfl
  have a2 : Wuu.call "iter(_)" [.lst ((splitB b).map .byt)] [] = (.ok (.name "it"), (splitB b).map .byt) := rfl
  rw [bind_run, a1]; dsimp only
  rw [bind_run, a2]; dsimp only
  have hb : ∀ x ∈ (splitB b).map V.byt, ∃ t, x = .byt t := by intro x hx; obtain ⟨t, _, rfl⟩ := List.mem_map.1 hx; exact ⟨t, rfl⟩
  have h1 : overE Wuu ((splitB b).length + 1) (.name "it") () (fun _ line => do if (← isBegin Wuu line) = true then return .inr true else return .inl ()) (fun _ => false) ((splitB b).map .byt) = goE step1 (fun _ => false) ((splitB b).map .byt) () :=
    over_go _ step1 _ (fun _ x s => by rw [bind_run, isBegin_run]; unfold step1; dsimp only; cases beginB x <;> rfl) _ _ _ (by simp) hb
  have h2 : ∀ r : It, r.length < (splitB b).length + 1 → (∀ x ∈ r, ∃ t, x = .byt t) → overE Wuu ((splitB b).length + 1) (.name "it") [] (fun l line => do
      if (← Wuu.truth line) = false then fail Wuu "ValueError" (cs "Truncated input")
      else if (← Wuu.test "_ == _" [← Wuu.call "_.strip(_)" [line, Wuu.glob "b' \\t\\r\\n\\x0c'"], Wuu.glob "b'end'"]) = true then return .inr l
      else return .inl (l ++ [← uuLine Wuu line])) (fun l => l) r = goE step2 id r [] := fun r hr hx =>
    over_go _ step2 _ (fun a x s => by
      rw [bind_run, show Wuu.truth (.byt x) s = (.ok (!x.isEmpty), s) from rfl]; unfold step2; dsimp only
      cases x with
      | nil => rfl
      | cons c x =>
        rw [if_neg (by simp), if_neg (by simp), bind_run, show Wuu.call "_.strip(_)" [.byt (c :: x), Wuu.glob "b' \\t\\r\\n\\x0c'"] s = (.ok (.byt (stripB (c :: x))), s) from rfl]; dsimp only
        rw [bind_run, show Wuu.test "_ == _" [.byt (stripB (c :: x)), Wuu.glob "b'end'"] s = (.ok (stripB (c :: x) == cs "end"), s) from rfl]; dsimp only
        by_cases h : stripB (c :: x) = cs "end"
        · rw [if_pos (by simpa using h), if_pos h]; rfl
        · rw [if_neg (by simpa using h), if_neg h, bind_run, uuLine_run]
          cases lineR (c :: x) <;> rfl) r _ _ hr hx
  have hs := go_rest step1 (fun _ => false) ((splitB b).map .byt) ()
  rw [bind_run, h1]
  rcases hg : goE step1 (fun _ => false) ((splitB b).map .byt) () with ⟨e | y, r⟩
  · rfl
  · cases y with
    | false => rfl
    | true =>
      rw [hg] at hs
      dsimp only
      rw [if_neg (by simp), bind_run, h2 r (by have := hs.1; simp at this; omega) (fun x hx => hb x (hs.2 x hx))]
      rcases goE step2 id r [] with ⟨e | l, r'⟩ <;> rfl

/-! ### The first two laws -/

theorem go2_data : ∀ (rest : List T) (a : List V), ∃ r, Data rest r ∧ (goE step2 id (rest.map .byt) a).1.map J = r.map (J a ++ ·)
  | [], a => ⟨_, .last, by rw [List.map_nil, goE]; simp [Except.map]⟩
  | l :: r, a => by
    rw [List.map_cons, goE]
    cases l with
    | nil => exact ⟨_, .short, rfl⟩
    | cons c l =>
      have hs : step2 a (.byt (c :: l)) = if stripB (c :: l) = cs "end" then .ok (.inr a) else (lineR (c :: l)).map fun d => .inl (a ++ [.byt d]) := by unfold step2; rfl
      rw [hs]
      by_cases h : stripB (c :: l) = cs "end"
      · rw [if_pos h]; exact ⟨_, .done (by simp) h, by simp [Except.map]⟩
      · rw [if_neg h]
        have hl := lineIs c l
        cases hd : lineR (c :: l) with
        | error e => rw [hd] at hl; exact ⟨_, .bad (by simp) h hl, rfl⟩
        | ok d =>
          rw [hd] at hl
          obtain ⟨x, h1, h2⟩ := go2_data r (a ++ [.byt d])
          refine ⟨_, .more (by simp) h hl h1, ?_⟩
          show (goE step2 id (r.map .byt) (a ++ [.byt d])).1.map J = _
          rw [h2]
          cases x <;> simp [Except.map, J]
theorem map_J (r : Except V (List V)) : r.map (fun l => V.byt (J l)) = (r.map J).map .byt := by cases r <;> rfl
theorem law_one (b : T) (h : ∀ l ∈ splitB b, ¬Begin l) : uuF b = .error (.exc "ValueError" [.str (cs "`begin` line not found")]) := by
  rw [uuF_run, go1_none _ fun l hl => by have := h l hl; rw [← beginB_iff] at this; simpa using this]
theorem uuF_at (b : T) (pre : List T) (l : T) (rest : List T) (hs : splitB b = pre ++ l :: rest) (h : ∀ x ∈ pre, ¬Begin x) (hl : Begin l) :
    uuF b = ((goE step2 id (rest.map .byt) []).1.map J).map .byt := by
  rw [uuF_run, hs, go1_some l rest ((beginB_iff l).2 hl) pre fun l hl => by have := h l hl; rw [← beginB_iff] at this; simpa using this]
  exact map_J _
theorem law_two (b : T) (pre : List T) (l : T) (rest : List T) (hs : splitB b = pre ++ l :: rest) (h : ∀ x ∈ pre, ¬Begin x) (hl : Begin l) : ∃ r, Data rest r ∧ uuF b = r.map .byt := by
  obtain ⟨r, h1, h2⟩ := go2_data rest []
  refine ⟨r, h1, ?_⟩
  rw [uuF_at b pre l rest hs h hl, h2]
  cases r <;> rfl

theorem go2_err : ∀ (rest : List T) (a : List V) (e : V), (goE step2 id (rest.map .byt) a).1 = .error e → ∃ c l, e = .exc c l ∧ (c = "ValueError" ∨ c = "binascii.Error")
  | [], a, e, h => by cases h
  | l :: r, a, e, h => by
    rw [List.map_cons, goE] at h
    unfold step2 at h; dsimp only at h
    split at h
    · rename_i h1; split at h1
      · cases h1
      · split at h1
        · cases h1
        · cases hd : lineR l with
          | error e => rw [hd] at h1; cases h1
          | ok d => rw [hd] at h1; injection h1 with h1; injection h1 with h1; subst h1; exact go2_err r _ e h
    · cases h
    · rename_i h1; injection h with h; subst h; split at h1
      · injection h1 with h1; exact ⟨_, _, h1.symm, .inl rfl⟩
      · split at h1
        · cases h1
        · have ha : ∀ (l : T) e, a2b l = .error e → ∃ c l, e = .exc c l ∧ (c = "ValueError" ∨ c = "binascii.Error") := by
            intro l e h; unfold a2b at h; split at h <;> cases h; exact ⟨_, _, rfl, .inr rfl⟩
          have hl : ∀ e, lineR l = .error e → ∃ c l, e = .exc c l ∧ (c = "ValueError" ∨ c = "binascii.Error") := by
            intro e he; unfold lineR at he
            cases hx : a2b l with
            | ok d => rw [hx] at he; cases he
            | error e' =>
              rw [hx] at he
              cases l with
              | nil => injection he with he; subst he; exact ha _ _ hx
              | cons c l => exact ha _ _ he
          cases hd : lineR l with
          | ok d => rw [hd] at h1; cases h1
          | error e' => rw [hd] at h1; injection h1 with h1; subst h1; exact hl _ hd
/-- All its exceptions are ValueErrors: binascii.Error is one. -/
theorem uuF_err (b : T) (e : V) (h : uuF b = .error e) : ∃ c l, e = .exc c l ∧ (c = "ValueError" ∨ c = "binascii.Error") := by
  rw [uuF_run] at h
  have hb : ∀ s : It, (∀ x ∈ s, x ∈ (splitB b).map V.byt) → ∃ r : List T, s = r.map .byt := by
    intro s; induction s with
    | nil => intro _; exact ⟨[], rfl⟩
    | cons x s ih =>
      intro hs
      obtain ⟨r, rfl⟩ := ih fun y hy => hs y (by simp [hy])
      obtain ⟨t, _, rfl⟩ := List.mem_map.1 (hs x (by simp))
      exact ⟨t :: r, rfl⟩
  have h2 := go_rest step1 (fun _ => false) ((splitB b).map .byt) ()
  have h1 : ∀ (ls : List T), (goE step1 (fun _ => false) (ls.map .byt) ()).1 ≠ .error e := by
    intro ls; induction ls with
    | nil => intro h; cases h
    | cons l ls ih => rw [List.map_cons, goE]; unfold step1; dsimp only; cases beginB l with
      | true => intro h; cases h
      | false => exact ih
  have h3 := h1 (splitB b)
  rcases hg : goE step1 (fun _ => false) ((splitB b).map .byt) () with ⟨e' | y, r⟩
  · rw [hg] at h h3; injection h with h; exact absurd (by rw [h]) h3
  · rw [hg] at h h2
    cases y with
    | false => injection h with h; exact ⟨_, _, h.symm, .inl rfl⟩
    | true =>
      obtain ⟨r', rfl⟩ := hb r h2.2
      dsimp only at h
      cases hq : (goE step2 id (r'.map .byt) []).1 with
      | ok l => rw [hq] at h; cases h
      | error e'' => rw [hq] at h; injection h with h; subst h; exact go2_err r' [] _ hq

/-! ### A file of uuencode -/

theorem split_line (l nl r : T) (hl : Plain l) (hn : nl = [10] ∨ nl = [13, 10]) : splitB (l ++ nl ++ r) = l :: splitB r := by
  have hp : ∀ x ∈ l, (!StrSearch.byteLinebreak x) = true := fun x hx => by have := hl x hx; simp [StrSearch.byteLinebreak, this]
  have h1 : StrSearch.lineBreak StrSearch.byteLinebreak false (l ++ nl ++ r) = (l, r) := by
    unfold StrSearch.lineBreak
    rcases hn with rfl | rfl
    · rw [show l ++ [10] ++ r = l ++ (10 :: r) by simp, List.takeWhile_append_of_pos hp, List.dropWhile_append_of_pos hp]
      simp [StrSearch.byteLinebreak]
    · rw [show l ++ [13, 10] ++ r = l ++ (13 :: 10 :: r) by simp, List.takeWhile_append_of_pos hp, List.dropWhile_append_of_pos hp]
      simp [StrSearch.byteLinebreak]
  unfold splitB StrSearch.bytesSplitlines
  rw [StrSearch.splitlines, dif_neg (by rcases hn with rfl | rfl <;> simp), h1]
theorem split_lines (nl : T) (hn : nl = [10] ∨ nl = [13, 10]) (r : T) : ∀ ls : List T, (∀ l ∈ ls, Plain l) → splitB (ls.flatMap (· ++ nl) ++ r) = ls ++ splitB r
  | [], _ => rfl
  | l :: ls, h => by
    rw [List.flatMap_cons, List.append_assoc, split_line l nl _ (h l (by simp)) hn, split_lines nl hn r ls fun x hx => h x (by simp [hx])]; rfl
theorem uuChar_ok (bt : Bool) (v : Nat) (h : v < 64) : 32 ≤ uuChar bt v ∧ uuChar bt v ≤ 96 := by unfold uuChar; split <;> omega
theorem drain_ok (bt : Bool) (left : Nat) : ∀ f bits, ∀ c ∈ (uuDrain bt left f bits).1, 32 ≤ c ∧ c ≤ 96
  | 0, bits, c, h => by simp [uuDrain] at h
  | f + 1, bits, c, h => by
    unfold uuDrain at h
    split at h
    · rcases List.mem_cons.1 h with rfl | h
      · exact uuChar_ok bt _ (Nat.mod_lt _ (by decide))
      · exact drain_ok bt left f _ c h
    · cases h
theorem enc_ok (bt : Bool) : ∀ f d left bits, ∀ c ∈ b2aUuLoop bt f d left bits, 32 ≤ c ∧ c ≤ 96
  | 0, d, left, bits, c, h => by simp [b2aUuLoop] at h
  | f + 1, d, left, bits, c, h => by
    have e : b2aUuLoop bt (f + 1) d left bits = if d.isEmpty ∧ bits = 0 then [] else (uuDrain bt ((left * 256 + d.headD 0) % 2 ^ 32) 3 (bits + 8)).1 ++ b2aUuLoop bt f (d.drop 1) ((left * 256 + d.headD 0) % 2 ^ 32) (uuDrain bt ((left * 256 + d.headD 0) % 2 ^ 32) 3 (bits + 8)).2 := by rw [b2aUuLoop]
    rw [e] at h
    by_cases hq : d.isEmpty ∧ bits = 0
    · rw [if_pos hq] at h; cases h
    · rw [if_neg hq] at h
      rcases List.mem_append.1 h with h | h
      · exact drain_ok bt _ _ _ c h
      · exact enc_ok bt f _ _ _ c h
theorem uuEnc_ok (bt : Bool) (d : T) (hd : d.length ≤ 45) : ∀ c ∈ uuEnc bt d, 32 ≤ c ∧ c ≤ 96 := by
  intro c h
  unfold uuEnc at h
  rcases List.mem_cons.1 h with rfl | h
  · split <;> omega
  · exact enc_ok bt _ _ _ _ c h
theorem uuEnc_back (bt : Bool) (d : T) (hd : d.length ≤ 45) (hb : ∀ c ∈ d, c < 256) : lineR (uuEnc bt d) = .ok d := by
  have h : a2bUuBytes (uuEnc bt d) = .ok d := by
    obtain ⟨r, h1, h2⟩ := TextLibs.Binascii.uu_go bt d.length d (Nat.le_refl _) hb 0 (2 * d.length + 2) [] (by omega) rfl
    rw [List.append_nil] at h1
    unfold uuEnc a2bUuBytes
    have hf : ((if (bt && d.isEmpty) = true then 96 else 32 + d.length) + 256 - 32) % 64 = d.length := by
      split
      · rename_i he
        have : d = [] := by simpa using (Bool.and_eq_true_iff.1 he).2
        subst this; rfl
      · omega
    simp only [hf, h1, h2, ite_true]
  unfold lineR a2b; rw [h]
theorem strip_sub (l : T) : ∀ c ∈ stripB l, c ∈ l := by
  intro c h
  unfold stripB at h
  have h1 := (List.dropWhile_sublist _).subset (List.mem_reverse.1 h)
  exact (List.dropWhile_sublist _).subset (List.mem_reverse.1 h1)
theorem go2_enc (bt : Bool) (r : List T) (hr : (goE step2 id (r.map .byt) = fun a => (.ok a, (goE step2 id (r.map .byt) ([] : List V)).2))) : ∀ (ds : List T) (a : List V), (∀ d ∈ ds, d.length ≤ 45 ∧ ∀ c ∈ d, c < 256) →
    (goE step2 id ((ds.map (uuEnc bt) ++ r).map .byt) a).1 = .ok (a ++ ds.map .byt)
  | [], a, _ => by rw [List.map_nil, List.nil_append, hr]; simp
  | d :: ds, a, h => by
    obtain ⟨h1, h2⟩ := h d (by simp)
    have hs : step2 a (.byt (uuEnc bt d)) = .ok (.inl (a ++ [.byt d])) := by
      unfold step2; dsimp only
      rw [if_neg (by unfold uuEnc; simp), if_neg, uuEnc_back bt d h1 h2]; rfl
      intro he
      have : 101 ∈ stripB (uuEnc bt d) := by rw [he]; decide
      have := uuEnc_ok bt d h1 101 (strip_sub _ _ this)
      omega
    rw [List.map_cons, List.cons_append, List.map_cons, goE, hs]; dsimp only
    rw [go2_enc bt r hr ds _ fun x hx => h x (by simp [hx])]; simp
theorem oct_ok (m : T) (h0 : m ≠ []) (h : ∀ c ∈ m, 48 ≤ c ∧ c ≤ 55) : (oct m).isSome := by
  have hd : ∀ (m : T) (n : Nat) (b : Bool), (∀ c ∈ m, 48 ≤ c ∧ c ≤ 55) → (m ≠ [] ∨ b = true) → (HttpMod.digits 8 b n m).isSome := by
    intro m
    induction m with
    | nil => intro n b _ h; rcases h with h | rfl; exact absurd rfl h; rfl
    | cons c m ih =>
      intro n b h _
      have hc := h c (by simp)
      unfold HttpMod.digits
      rw [if_neg (by omega), if_pos (by unfold HttpMod.digitVal; rw [if_pos (by omega)]; omega)]
      exact ih _ _ (fun x hx => h x (by simp [hx])) (.inr rfl)
  have hw : ∀ m : T, (∀ c ∈ m, 48 ≤ c ∧ c ≤ 55) → m.dropWhile HttpMod.asciiWs = m := by
    intro m h
    cases m with
    | nil => rfl
    | cons c m => rw [List.dropWhile_cons, if_neg]; have := h c (by simp); unfold HttpMod.asciiWs; simp; omega
  have hs : HttpMod.stripBy HttpMod.asciiWs m = m := by
    unfold HttpMod.stripBy
    simp only [hw m h, hw m.reverse fun c hc => h c (List.mem_reverse.1 hc), List.reverse_reverse]
  have hq : HttpMod.signOf m = (false, m) := by
    unfold HttpMod.signOf
    split
    · have := h 43 (by simp); omega
    · have := h 45 (by simp); omega
    · rfl
  have hb : TextLibs.Rt.bare 8 m = m := by
    unfold TextLibs.Rt.bare
    split
    · rename_i x l
      have := h x (by simp)
      rw [if_neg (by omega)]
    · rfl
  unfold oct TextLibs.Rt.intB
  rw [if_pos (by rw [List.all_eq_true]; intro c hc; have := h c hc; simp; omega)]
  have ht : (if m.all (· < 128) = true then m else UnicodeObj.transformDecimalAndSpace m) = m := if_pos (by rw [List.all_eq_true]; intro c hc; have := h c hc; simp; omega)
  simp only [ht, hs, hq, hb]
  rw [if_neg (by omega)]
  have hz := hd m 0 false h (.inl h0)
  cases hy : HttpMod.digits 8 false 0 m with
  | none => rw [hy] at hz; cases hz
  | some n => rfl
theorem uuLaw_proven : UuLaw uuF := by
  refine ⟨law_one, law_two, fun nl pre m name bt ds tail hn hp hm0 hm hname hds ht => ?_⟩
  have hbeg : Begin (cs "begin " ++ m ++ 32 :: name) := ⟨m, 32 :: name, rfl, fun h => by have := hm 32 h; omega, oct_ok m hm0 hm, .inr rfl⟩
  have hbp : Plain (cs "begin " ++ m ++ 32 :: name) := by
    intro c hc
    rcases List.mem_append.1 hc with hc | hc
    · rcases List.mem_append.1 hc with hc | hc
      · have : ∀ c ∈ cs "begin ", c ≠ 10 ∧ c ≠ 13 := by decide
        exact this c hc
      · have := hm c hc; omega
    · rcases List.mem_cons.1 hc with rfl | hc
      · decide
      · exact hname c hc
  have hend : ∃ r, splitB (cs "end" ++ tail) = cs "end" :: r := by
    rcases ht with rfl | ⟨t, rfl⟩
    · exact ⟨[], by decide +kernel⟩
    · exact ⟨_, by rw [← List.append_assoc]; exact split_line _ nl t (show ∀ c ∈ cs "end", c ≠ 10 ∧ c ≠ 13 by decide) hn⟩
  obtain ⟨r, hr⟩ := hend
  have hs : splitB (pre.flatMap (· ++ nl) ++ (cs "begin " ++ m ++ 32 :: name ++ nl) ++ ds.flatMap (fun d => uuEnc bt d ++ nl) ++ cs "end" ++ tail) = pre ++ (cs "begin " ++ m ++ 32 :: name) :: (ds.map (uuEnc bt) ++ cs "end" :: r) := by
    have := split_lines nl hn (cs "end" ++ tail) (pre ++ (cs "begin " ++ m ++ 32 :: name) :: ds.map (uuEnc bt)) (by
      intro l hl
      rcases List.mem_append.1 hl with hl | hl
      · exact (hp l hl).1
      · rcases List.mem_cons.1 hl with rfl | hl
        · exact hbp
        · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hl
          intro c hc; have := uuEnc_ok bt d (hds d hd).1 c hc; omega)
    rw [hr] at this
    simpa [List.flatMap_append, List.flatMap_cons, List.flatMap_map, List.append_assoc] using this
  rw [uuF_at _ pre _ _ hs (fun x hx => (hp x hx).2) hbeg, go2_enc bt (cs "end" :: r) (by funext a; rfl) ds [] hds]
  show Except.ok (V.byt (J ([] ++ ds.map .byt))) = _
  congr 2
  have hj : ∀ ds : List T, J (ds.map .byt) = ds.flatten := by
    intro ds; induction ds with
    | nil => rfl
    | cons d ds ih => rw [List.map_cons, List.flatten_cons, ← ih]; rfl
  exact hj ds

/-! ### Wrong functions -/

def gl (b : T) : List T := (splitB b).drop 1
/-- wants a line `end` -/
def uu_w1 (b : T) : Except V V := if (splitB b).any (fun l => stripB l == cs "end") = true then uuF b else .error (.exc "ValueError" [.str (cs "Truncated input")])
/-- does not ask for the octal number -/
def uu_w2 (b : T) : Except V V := match uuF b with | .ok v => .ok v | .error e => if (splitB b).any (fun l => (cs "begin ").isPrefixOf l) = true then .ok (.byt []) else .error e
/-- knows `end` only without white space -/
def uu_w3 (b : T) : Except V V := if (splitB b).contains (cs "end") = true then uuF b else (goE step2 id ((splitB b).map fun l => .byt (if stripB l = cs "end" then [101] else l)) []).1.map fun l => .byt (J l)
/-- does not try the shorter line -/
def uu_w4 (b : T) : Except V V := if (splitB b).all (fun l => beginB l || stripB l == cs "end" || (match a2b l with | .ok _ => true | .error _ => false)) = true then uuF b else .error (.exc "binascii.Error" [.str (cs "Trailing garbage")])
def gotB (r : Except V V) : Option T := match r with | .ok (.byt t) => some t | _ => none
def beg6 : T := cs "begin 6"
theorem beg6_ok : Begin beg6 := ⟨cs "6", [], by decide, by decide, by decide +kernel, .inl rfl⟩
theorem uu_w1_no : ¬UuLaw uu_w1 := by
  intro h
  obtain ⟨r, h1, h2⟩ := h.2.1 beg6 [] beg6 [] (by decide +kernel) (by simp) beg6_ok
  cases h1
  exact absurd (congrArg gotB h2) (by decide +kernel)
theorem uu_w2_no : ¬UuLaw uu_w2 := by
  intro h
  have h1 := h.1 (cs "begin x") (by
    intro l hl; rw [show splitB (cs "begin x") = [cs "begin x"] by decide +kernel] at hl
    rw [List.mem_singleton.1 hl, ← beginB_iff]; decide +kernel)
  exact absurd (congrArg gotB h1) (by decide +kernel)
theorem uu_w3_no : ¬UuLaw uu_w3 := by
  intro h
  obtain ⟨r, h1, h2⟩ := h.2.1 (beg6 ++ 10 :: cs "end ") [] beg6 [cs "end "] (by decide +kernel) (by simp) beg6_ok
  have h3 : r = .ok [] := by
    cases h1 with
    | done => rfl
    | more _ h _ _ => exact absurd (by decide +kernel) h
    | bad _ h _ => exact absurd (by decide +kernel) h
  subst h3
  exact absurd (congrArg gotB h2) (by decide +kernel)
theorem uu_w4_no : ¬UuLaw uu_w4 := by
  intro h
  obtain ⟨r, h1, h2⟩ := h.2.1 (beg6 ++ 10 :: cs "#86)CX") [] beg6 [cs "#86)CX"] (by decide +kernel) (by simp) beg6_ok
  have bad1 : gotB ((a2b (cs "#86)CX")).map .byt) = none := by decide +kernel
  have good : gotB ((a2b ((cs "#86)CX").take 5)).map .byt) = some (cs "abc") := by decide +kernel
  have h4 : ∀ x, LineIs (cs "#86)CX") x → gotB (x.map .byt) = some (cs "abc") := by
    rintro x (⟨d, hd, rfl⟩ | ⟨e, c, l', _, h5, rfl⟩)
    · rw [hd] at bad1; cases bad1
    · have : c = 35 := by injection h5 with h5 _; exact h5.symm
      subst this; exact good
  have h3 : gotB (r.map .byt) = some (cs "abc") := by
    cases h1 with
    | done _ h => exact absurd h (by decide +kernel)
    | more _ _ h5 h6 =>
      have := h4 _ h5
      cases h6
      simp only [Except.map, gotB, List.append_nil] at this ⊢; exact this
    | bad _ _ h5 => exact absurd (h4 _ h5) (by simp [Except.map, gotB])
  rw [← h2] at h3
  exact absurd h3 (by decide +kernel)
/-- The law of the body itself -/
def UuReal : Prop := UuLaw uuF
theorem uuReal_proven : UuReal := uuLaw_proven
end PyLean.CoreLibs.ValMod.Uu
