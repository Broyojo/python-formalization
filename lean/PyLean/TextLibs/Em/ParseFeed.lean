import PyLean.TextLibs.Em.ParseGen

/-! `FeedParser._parsegen` (Lib/email/feedparser.py:218-470) as a generator: each read that finds no line yields NeedMoreData, and asks again after the next feed. The tree does not depend on the feeds. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace PyLean.TextLibs.Em.Pg

open PyLean PyLean.TextLibs.Em.Hd

/-- An input: `readline()` with the matchers of the stack, `unreadline(line)`, and how many lines there are (for the fuel only) -/
structure Src (σ : Type) where
  next : List Matcher → σ → Str × σ
  back : Str → σ → σ
  size : σ → Nat
/-- The lines that are there (`_lines`), and those that each later feed, and at last `close()`, adds -/
abbrev Feeds := List Str × List (List Str)
/-- `readline()` until it is not NeedMoreData: with no line there, the generator yields, the next feed adds its lines, and `continue` asks again. After the last one the input is closed. -/
def nextF (st : List Matcher) : List (List Str) → List Str → Str × Feeds
  | later, l :: r => if stops st l then ([], (l :: r, later)) else (l, (r, later))
  | f :: more, [] => nextF st more f
  | [], [] => ([], ([], []))
def feeds : Src Feeds := ⟨fun st s => nextF st s.2 s.1, fun l s => (l :: s.1, s.2), fun s => s.1.length + s.2.flatten.length⟩
def whole : Src (List Str) := ⟨readline, List.cons, List.length⟩

section
variable {σ : Type} (S : Src σ)
def headsG (st : List Matcher) : Nat → σ → Option ((List Str × Option Str) × σ)
  | 0, _ => none
  | n + 1, s => let x := S.next st s
    if x.1 = [] then some (([], none), x.2) else if isHead x.1 then (headsG st n x.2).map fun y => ((x.1 :: y.1.1, y.1.2), y.2) else some (([], some x.1), x.2)
def allG (st : List Matcher) : Nat → σ → Option (List Str × σ)
  | 0, _ => none
  | n + 1, s => let x := S.next st s
    if x.1 = [] then some ([], x.2) else (allG st n x.2).map fun y => (x.1 :: y.1, y.2)
def preG (st : List Matcher) (sep : Str) : Nat → σ → Option ((List Str × Option Mark) × σ)
  | 0, _ => none
  | n + 1, s => let x := S.next st s
    if x.1 = [] then some (([], none), x.2) else match markOf sep x.1 with
      | some .delim => some (([], some .delim), S.back x.1 x.2)
      | some (.close e) => some (([], some (.close e)), x.2)
      | none => (preG st sep n x.2).map fun y => ((x.1 :: y.1.1, y.1.2), y.2)
def skipG (st : List Matcher) (sep : Str) : Nat → σ → Option (Unit × σ)
  | 0, _ => none
  | n + 1, s => let x := S.next st s
    if (markOf sep x.1).isSome then skipG st sep n x.2 else some ((), S.back x.1 x.2)
abbrev RecG (σ : Type) := Bool → List Matcher → σ → Option (Msg × σ)
def blocksG (rec : RecG σ) (st : List Matcher) : Nat → σ → Option (List Msg × σ)
  | 0, _ => none
  | n + 1, s => match rec false (.nl :: st) s with
    | none => none
    | some y =>
      let a := S.next st y.2
      let b := S.next st a.2
      if b.1 = [] then some ([y.1], b.2) else (blocksG rec st n (S.back b.1 b.2)).map fun x => (y.1 :: x.1, x.2)
def partsG (rec : RecG σ) (dig : Bool) (st : List Matcher) (sep : Str) : Nat → σ → Option ((List Msg × Option Bool) × σ)
  | 0, _ => none
  | n + 1, s =>
    let x := S.next st s
    if x.1 = [] then some (([], none), x.2) else
    match markOf sep x.1 with
    | some (.close e) => some (([], some e), x.2)
    | none => none
    | some .delim => match skipG S st sep (S.size x.2 + 2) x.2 with
      | none => none
      | some z => match rec dig (.bound sep :: st) z.2 with
        | none => none
        | some y => (partsG rec dig st sep n y.2).map fun w => ((trimLast y.1 :: w.1.1, w.1.2), w.2)
/-- The body after the headers -/
def restG (I : Bool → List Ev → Info) (rec : RecG σ) (dig : Bool) (st : List Matcher) (miss : List Defect) (evs : List Ev) (s : σ) : Option (Msg × σ) :=
  let i := I dig evs
  let mk := fun d t ps p q => Msg.mk evs dig i.kind (miss ++ d) t ps p q
  match i.kind with
  | .delivery => (blocksG S rec st (S.size s + 1) s).map fun x => (mk [] none x.1 none none, x.2)
  | .message => (rec false st s).map fun x => (mk [] none [x.1] none none, x.2)
  | .other => (allG S st (S.size s + 1) s).map fun x => (mk [] (some x.1.flatten) [] none none, x.2)
  | .multi => match i.boundary with
    | none => (allG S st (S.size s + 1) s).map fun x => (mk [.noBoundary] (some x.1.flatten) [] none none, x.2)
    | some b =>
      let sep := 45 :: 45 :: b
      let c := if i.badCte then [Defect.badCte] else []
      match preG S st sep (S.size s + 1) s with
      | none => none
      | some ((ls, some .delim), s) => match partsG S rec i.digest st sep (S.size s + 1) s with
        | none => none
        | some ((ps, none), s) => some (mk (c ++ [.noClose]) none ps (preambleOf ls) none, s)
        | some ((ps, some e), s) => (allG S st (S.size s + 1) s).map fun x => (mk c none ps (preambleOf ls) (some (epilogueOf e x.1)), x.2)
      | some ((ls, _), s) => (allG S st (S.size s + 1) s).map fun x => (mk (c ++ [.noStart]) (some ls.flatten) [] none (some []), x.2)
def stepG (I : Bool → List Ev → Info) (rec : RecG σ) : RecG σ := fun dig st s =>
  match headsG S st (S.size s + 1) s with
  | none => none
  | some ((hs, o), s) =>
    let evs := (parseHeaders false hs).1
    match o with
    | none => restG S I rec dig st [] evs ((pushed evs).foldr S.back s)
    | some l => if isNlLine l then restG S I rec dig st [] evs ((pushed evs).foldr S.back s)
      else restG S I rec dig st [.missingSeparator] evs ((pushed evs).foldr S.back (S.back l s))
def parseG (I : Bool → List Ev → Info) : Nat → RecG σ
  | 0 => fun _ _ _ => none
  | n + 1 => stepG S I (parseG I n)
end
/-- `if self._headersonly:` (:246-257) is before any question about the type, and reads the rest as the last branch does. It returns before another message is made, so only the first message (dig false) comes here. -/
def asked (only : Bool) (I : Bool → List Ev → Info) : Bool → List Ev → Info := if only = true then fun dig _ => ⟨if dig then .message else .other, false, none, false⟩ else I
/-- `feed` with the lines of each, then `close()`: the message; `only` is _headersonly -/
def feedParse (I₀ : Bool → List Ev → Info) (only : Bool) (fs : List (List Str)) : Option Msg := (parseG feeds (asked only I₀) (2 * fs.flatten.length + 1) false [] ([], fs)).map (·.1)

/-- FeedParser for the lines that each feed, and close(), put into the input: the lines in all, none of them empty, have one reading, and it is what f gives, for any feeds. -/
def FeedLaw (f : (Bool → List Ev → Info) → Bool → List (List Str) → Option Msg) : Prop := ∀ I, Default I → ∀ only, ∀ fs : List (List Str), [] ∉ fs.flatten →
  ((∃ m, Is (asked only I) false fs.flatten m) ∧ ∀ m, Is (asked only I) false fs.flatten m → f I only fs = some m) ∧
  (∀ hs B d, Cut fs.flatten hs B d → f I true fs = some (.mk (parseHeaders false hs).1 false .other d (some B.flatten) [] none none))
theorem asked_ok {I} (D : Default I) (only) : Default (asked only I) := by cases only; exact D; exact ⟨rfl, rfl⟩

/-! ### Proof: a map of the states that keeps the three operations keeps the parser. -/
structure Hom {σ τ : Type} (S : Src σ) (T : Src τ) (φ : σ → τ) : Prop where
  next : ∀ st s, T.next st (φ s) = ((S.next st s).1, φ (S.next st s).2)
  back : ∀ l s, T.back l (φ s) = φ (S.back l s)
  size : ∀ s, T.size (φ s) = S.size s
def mp {α σ τ : Type} (φ : σ → τ) (x : Option (α × σ)) : Option (α × τ) := x.map fun y => (y.1, φ y.2)
section
variable {σ τ : Type} {S : Src σ} {T : Src τ} {φ : σ → τ} (H : Hom S T φ)
include H
theorem heads_hom (st) : ∀ n s, headsG T st n (φ s) = mp φ (headsG S st n s)
  | 0, _ => rfl
  | n + 1, s => by
    simp only [headsG, H.next, heads_hom st n]
    split
    · rfl
    · split
      · cases headsG S st n (S.next st s).2 <;> rfl
      · rfl
theorem all_hom (st) : ∀ n s, allG T st n (φ s) = mp φ (allG S st n s)
  | 0, _ => rfl
  | n + 1, s => by
    simp only [allG, H.next, all_hom st n]
    split
    · rfl
    · cases allG S st n (S.next st s).2 <;> rfl
theorem pre_hom (st sep) : ∀ n s, preG T st sep n (φ s) = mp φ (preG S st sep n s)
  | 0, _ => rfl
  | n + 1, s => by
    simp only [preG, H.next, H.back, pre_hom st sep n]
    split
    · rfl
    · split
      · rfl
      · rfl
      · cases preG S st sep n (S.next st s).2 <;> rfl
theorem skip_hom (st sep) : ∀ n s, skipG T st sep n (φ s) = mp φ (skipG S st sep n s)
  | 0, _ => rfl
  | n + 1, s => by
    simp only [skipG, H.next, H.back, skip_hom st sep n]
    split <;> rfl
theorem blocks_hom {r r'} (R : ∀ d st s, r' d st (φ s) = mp φ (r d st s)) (st) : ∀ n s, blocksG T r' st n (φ s) = mp φ (blocksG S r st n s)
  | 0, _ => rfl
  | n + 1, s => by
    simp only [blocksG, R]
    cases r false (.nl :: st) s with
    | none => rfl
    | some y =>
      simp only [mp, Option.map, H.next, H.back]
      split
      · rfl
      · rw [blocks_hom R st n]
        cases blocksG S r st n (S.back (S.next st (S.next st y.2).2).1 (S.next st (S.next st y.2).2).2) <;> rfl
theorem parts_hom {r r'} (R : ∀ d st s, r' d st (φ s) = mp φ (r d st s)) (dig st sep) : ∀ n s, partsG T r' dig st sep n (φ s) = mp φ (partsG S r dig st sep n s)
  | 0, _ => rfl
  | n + 1, s => by
    simp only [partsG, H.next, H.size, skip_hom H]
    split
    · rfl
    · split
      · rfl
      · rfl
      · cases skipG S st sep (S.size (S.next st s).2 + 2) (S.next st s).2 with
        | none => rfl
        | some z =>
          simp only [mp, Option.map, R]
          cases r dig (.bound sep :: st) z.2 with
          | none => rfl
          | some y =>
            simp only [mp, Option.map, parts_hom R dig st sep n]
            cases partsG S r dig st sep n y.2 <;> rfl
theorem rest_hom {I r r'} (R : ∀ d st s, r' d st (φ s) = mp φ (r d st s)) (dig st miss evs s) : restG T I r' dig st miss evs (φ s) = mp φ (restG S I r dig st miss evs s) := by
  unfold restG; dsimp only
  rw [H.size, blocks_hom H R, all_hom H, R]
  cases (I dig evs).kind with
  | delivery => dsimp only; cases blocksG S r st (S.size s + 1) s <;> rfl
  | message => dsimp only; cases r false st s <;> rfl
  | other => dsimp only; cases allG S st (S.size s + 1) s <;> rfl
  | multi =>
    dsimp only
    cases (I dig evs).boundary with
    | none => dsimp only; cases allG S st (S.size s + 1) s <;> rfl
    | some b =>
      dsimp only; rw [pre_hom H]
      rcases preG S st (45 :: 45 :: b) (S.size s + 1) s with _ | ⟨⟨ls, o⟩, s⟩
      · rfl
      · rcases o with _ | _ | e
        · simp only [mp, Option.map, H.size, all_hom H]; cases allG S st (S.size s + 1) s <;> rfl
        · simp only [mp, Option.map, H.size, parts_hom H R]
          rcases partsG S r (I dig evs).digest st (45 :: 45 :: b) (S.size s + 1) s with _ | ⟨⟨ps, _ | e⟩, s⟩
          · rfl
          · rfl
          · simp only [mp, Option.map, H.size, all_hom H]; cases allG S st (S.size s + 1) s <;> rfl
        · simp only [mp, Option.map, H.size, all_hom H]; cases allG S st (S.size s + 1) s <;> rfl
theorem back_hom (s) : ∀ l : List Str, l.foldr T.back (φ s) = φ (l.foldr S.back s)
  | [] => rfl
  | a :: l => by rw [List.foldr_cons, back_hom s l, H.back]; rfl
theorem step_hom {I r r'} (R : ∀ d st s, r' d st (φ s) = mp φ (r d st s)) (dig st s) : stepG T I r' dig st (φ s) = mp φ (stepG S I r dig st s) := by
  unfold stepG
  rw [H.size, heads_hom H]
  rcases headsG S st (S.size s + 1) s with _ | ⟨⟨hs, _ | l⟩, s⟩
  · rfl
  · simp only [mp, Option.map, back_hom H, rest_hom H R]
  · simp only [mp, Option.map, H.back, back_hom H, rest_hom H R]; split <;> rfl
theorem parse_hom (I) : ∀ n dig st s, parseG T I n dig st (φ s) = mp φ (parseG S I n dig st s)
  | 0, _, _, _ => rfl
  | n + 1, dig, st, s => step_hom H (parse_hom I n) dig st s
end
def flat (s : Feeds) : List Str := s.1 ++ s.2.flatten
theorem feeds_hom : Hom feeds whole flat where
  next st s := by
    obtain ⟨now, later⟩ := s
    show readline st (now ++ later.flatten) = ((nextF st later now).1, flat (nextF st later now).2)
    induction later generalizing now with
    | nil => cases now with
      | nil => rfl
      | cons l r => simp only [nextF, readline, List.cons_append]; split <;> rfl
    | cons f more ih => cases now with
      | nil => simpa [nextF] using ih f
      | cons l r => simp only [nextF, readline, List.cons_append]; split <;> rfl
  back l s := rfl
  size s := by simp [whole, feeds, flat]
/-! On the whole list the loops are those of Em/ParseGen.lean. -/
theorem heads_whole (st) : ∀ n s, s.length < n → headsG whole st n s = some (((readHeads st s).1, (readHeads st s).2.1), (readHeads st s).2.2)
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, [], _ => rfl
  | n + 1, l :: r, h => by
    have := heads_whole st n r (Nat.lt_of_succ_lt_succ h)
    simp only [headsG, whole, readline, readHeads] at this ⊢
    repeat' split
    all_goals simp_all
theorem all_whole (st) : ∀ n s, s.length < n → allG whole st n s = some (readAll st s)
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, [], _ => rfl
  | n + 1, l :: r, h => by
    have := all_whole st n r (Nat.lt_of_succ_lt_succ h)
    simp only [allG, whole, readline, readAll] at this ⊢
    repeat' split
    all_goals simp_all
theorem pre_whole (st sep) : ∀ n s, s.length < n → preG whole st sep n s = some (((readPre st sep s).1, (readPre st sep s).2.1), (readPre st sep s).2.2)
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, [], _ => rfl
  | n + 1, l :: r, h => by
    have := pre_whole st sep n r (Nat.lt_of_succ_lt_succ h)
    simp only [preG, whole, readline, readPre] at this ⊢
    by_cases a : stops st l = true
    · simp [a]
    · by_cases b : l = []
      · subst b; simp [a]
      · simp only [a, b, if_false, Bool.false_eq_true]
        rcases markOf sep l with _ | _ | _ <;> simp [this]
theorem skip_whole (st sep) (h0 : markOf sep [] = none) : ∀ n s, s.length < n → skipG whole st sep n s = some ((), skipMarks st sep s)
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, [], _ => by simp [skipG, whole, readline, skipMarks, h0]
  | n + 1, l :: r, h => by
    have := skip_whole st sep h0 n r (Nat.lt_of_succ_lt_succ h)
    simp only [skipG, whole, readline, skipMarks] at this ⊢
    by_cases a : stops st l = true
    · simp [a, h0]
    · simp only [a, if_false, Bool.false_eq_true]
      split <;> simp [this]
theorem blocks_whole (r : Rec) (st) : ∀ n s, blocksG whole r st n s = blocksF r st n s
  | 0, _ => rfl
  | n + 1, s => by
    simp only [blocksG, blocksF]
    cases r false (.nl :: st) s with
    | none => rfl
    | some y => simp only [blocks_whole r st n]; rfl
theorem parts_whole (r : Rec) (dig st sep) (h0 : markOf sep [] = none) : ∀ n s, partsG whole r dig st sep n s = (partsF r dig st sep n s).map fun x => ((x.1, x.2.1), x.2.2)
  | 0, _ => rfl
  | n + 1, s => by
    simp only [partsG, partsF]
    show (if (readline st s).1 = [] then _ else _) = _
    split
    · rfl
    · show (match markOf sep (readline st s).1 with | some (.close e) => _ | none => _ | some .delim => _) = _
      rcases markOf sep (readline st s).1 with _ | _ | _
      · rfl
      · dsimp only
        rw [skip_whole st sep h0 _ _ (by show (readline st s).2.length < (readline st s).2.length + 2; omega)]
        dsimp only
        have e : whole.next st s = readline st s := rfl
        rw [e]
        cases r dig (.bound sep :: st) (skipMarks st sep (readline st s).2) with
        | none => rfl
        | some y => dsimp only; rw [parts_whole r dig st sep h0 n]; cases partsF r dig st sep n y.2 <;> rfl
      · rfl
theorem all_w (st s) : allG whole st (whole.size s + 1) s = some (readAll st s) := all_whole _ _ _ (Nat.lt_succ_self _)
theorem pre_w (st sep s) : preG whole st sep (whole.size s + 1) s = some (((readPre st sep s).1, (readPre st sep s).2.1), (readPre st sep s).2.2) := pre_whole _ _ _ _ (Nat.lt_succ_self _)
theorem heads_w (st s) : headsG whole st (whole.size s + 1) s = some (((readHeads st s).1, (readHeads st s).2.1), (readHeads st s).2.2) := heads_whole _ _ _ (Nat.lt_succ_self _)
theorem rest_whole (I) (r : Rec) (dig st miss evs s) : restG whole I r dig st miss evs s = rest I r dig st miss evs s := by
  unfold restG rest; dsimp only
  rw [blocks_whole, all_w]
  cases (I dig evs).kind with
  | multi =>
    dsimp only
    cases (I dig evs).boundary with
    | none => rfl
    | some b =>
      dsimp only; rw [pre_w]
      rcases readPre st (45 :: 45 :: b) s with ⟨ls, _ | _ | e, s⟩
      · dsimp only; rw [all_w]; rfl
      · dsimp only; rw [parts_whole _ _ _ _ (mark_nil b)]
        show _ = (match partsF r (I dig evs).digest st (45 :: 45 :: b) (whole.size s + 1) s with | none => none | some (ps, none, r) => _ | some (ps, some s, r) => _)
        rcases partsF r (I dig evs).digest st (45 :: 45 :: b) (whole.size s + 1) s with _ | ⟨ps, _ | e, s⟩
        · rfl
        · rfl
        · dsimp only [Option.map]; rw [all_w]
      · dsimp only; rw [all_w]; rfl
  | _ => rfl
theorem cons_foldr (l s : List Str) : l.foldr whole.back s = l ++ s := by induction l with | nil => rfl | cons a l ih => rw [List.foldr_cons, ih]; rfl
theorem step_whole (I) (r : Rec) (dig st s) : stepG whole I r dig st s = step I r dig st s := by
  have e : step I r dig st s = (match readHeads st s with
    | (hs, none, s) => rest I r dig st [] (parseHeaders false hs).1 (pushed (parseHeaders false hs).1 ++ s)
    | (hs, some l, s) => if isNlLine l then rest I r dig st [] (parseHeaders false hs).1 (pushed (parseHeaders false hs).1 ++ s)
      else rest I r dig st [.missingSeparator] (parseHeaders false hs).1 (pushed (parseHeaders false hs).1 ++ l :: s)) := by
    unfold step
    rcases readHeads st s with ⟨hs, _ | l, s⟩
    · rfl
    · by_cases hl : isNlLine l = true
      · simp only [hl, if_true]; rfl
      · simp only [hl, if_false, Bool.false_eq_true]; rfl
  rw [e]; unfold stepG; rw [heads_w]
  rcases readHeads st s with ⟨hs, _ | l, s⟩
  · dsimp only; rw [cons_foldr, rest_whole]
  · dsimp only; rw [cons_foldr, cons_foldr, rest_whole, rest_whole]; rfl
theorem parse_whole (I) : ∀ n, parseG whole I n = parseF I n
  | 0 => rfl
  | n + 1 => by funext dig st s; show stepG whole I (parseG whole I n) dig st s = _; rw [parse_whole I n]; exact step_whole I _ dig st s
/-- The feeds do not matter -/
theorem feedParse_eq (I only fs) : feedParse I only fs = parsegen (asked only I) fs.flatten := by
  have h := parse_hom feeds_hom (asked only I) (2 * fs.flatten.length + 1) false [] ([], fs)
  rw [parse_whole] at h
  unfold feedParse parsegen
  show _ = Option.map _ (parseF (asked only I) _ false [] (flat ([], fs)))
  rw [h]; cases parseG feeds (asked only I) (2 * fs.flatten.length + 1) false [] ([], fs) <;> rfl
theorem feedLaw_proven : FeedLaw feedParse := fun I D only fs h => by
  have q := fun o => parseLaw_proven (asked o I) (asked_ok D o) fs.flatten h
  refine ⟨⟨(q only).1, fun m hm => by rw [feedParse_eq]; exact (q only).2 m hm⟩, fun hs B d c => ?_⟩
  rw [feedParse_eq, (q true).2 _ (.leaf false _ hs B d c rfl), List.append_nil]

/-! ### Wrong functions -/
/-- One type for all: multipart with the boundary a if there are headers, but a header b makes it a text, c a message, d a delivery status -/
def tI (dig : Bool) (evs : List Ev) : Info := match evs with
  | [] => ⟨if dig then .message else .other, false, none, false⟩
  | .raw [98] _ :: _ => ⟨.other, false, none, false⟩
  | .raw [99] _ :: _ => ⟨.message, false, none, false⟩
  | .raw [100] _ :: _ => ⟨.delivery, false, none, false⟩
  | _ => ⟨.multi, false, some [97], false⟩
theorem tI_ok : Default tI := ⟨rfl, rfl⟩
def Msg.beq : Msg → Msg → Bool
  | .mk a b c d e f g h, .mk a' b' c' d' e' f' g' h' => decide (a = a') && b == b' && decide (c = c') && decide (d = d') && e == e' && go f f' && g == g' && h == h'
where go : List Msg → List Msg → Bool | [], [] => true | m :: r, m' :: r' => Msg.beq m m' && go r r' | _, _ => false
/-- f fails the law if it differs from the parser at one place -/
theorem fails {f} (I) (D : Default I) (only) (fs) (h : [] ∉ fs.flatten) (n : f I only fs ≠ feedParse I only fs) : ¬ FeedLaw f := fun H => by
  obtain ⟨m, hm⟩ := (H I D only fs h).1.1
  exact n (((H I D only fs h).1.2 m hm).trans ((feedLaw_proven I D only fs h).1.2 m hm).symm)
def Msg.map (g : Msg → Msg) : Nat → Msg → Msg
  | 0, m => m
  | n + 1, .mk a b c d e f p q => g (.mk a b c d e (f.map (Msg.map g n)) p q)
def tag : Option Msg → Nat | none => 0 | some (.mk _ _ _ d t ps p q) => d.length + 10 * (t.getD []).length + 100 * ps.length + 1000 * (p.map fun x => x.length + 1).getD 0 + 10000 * (q.map fun x => x.length + 1).getD 0 +
    100000 * (match ps with | .mk _ _ _ d t qs _ q :: _ => d.length + 10 * (t.getD []).length + 100 * qs.length + 1000 * (q.map fun x => x.length + 1).getD 0 | [] => 0)
theorem by_tag {f} (I) (D : Default I) (fs) (h : [] ∉ fs.flatten) (n : tag (f I false fs) ≠ tag (feedParse I false fs)) : ¬ FeedLaw f := fails I D false fs h fun e => n (by rw [e])
abbrev c' := PyLean.CoreLibs.Cli.cs
/-- A multipart with a preamble, two parts and an epilogue -/
def ex1 : List (List Str) := [[c' "x: 1\n", c' "\n", c' "pre\n"], [c' "--a\n"], [c' "b: 1\n", c' "\n", c' "one\n", c' "--a\n", c' "\n", c' "two\n"], [], [c' "--a--\n", c' "end\n"]]
/-- The line end before a boundary stays in the part -/
def noTrim (m : Msg) : Msg := match m with | .mk a b .multi d e f p q => .mk a b .multi d e (f.map fun x => match x with | .mk a b .other d (some t) f p q => .mk a b .other d (some (t ++ [10])) f p q | x => x) p q | m => m
theorem pg_wrong1 : ¬ FeedLaw fun I o fs => (feedParse I o fs).map (Msg.map noTrim 9) := by_tag tI tI_ok ex1 (by decide) (by decide +kernel)
/-- No defects -/
theorem pg_wrong2 : ¬ FeedLaw fun I o fs => (feedParse I o fs).map (Msg.map (fun m => match m with | .mk a b c _ e f p q => .mk a b c [] e f p q) 9) :=
  by_tag tI tI_ok [[c' "x: 1\n", c' "\n", c' "--a\n", c' "\n", c' "one"]] (by decide) (by decide +kernel)
/-- Only the lines of the first feed -/
theorem pg_wrong3 : ¬ FeedLaw fun I o fs => feedParse I o (fs.take 1) := by_tag tI tI_ok ex1 (by decide) (by decide +kernel)
/-- The outer boundary does not end an inner part: the matcher of the stack is not asked -/
theorem pg_wrong4 : ¬ FeedLaw fun I o fs => (feedParse I o [fs.flatten.filter fun l => l ≠ c' "--a--\n"]) := by_tag tI tI_ok ex1 (by decide) (by decide +kernel)
/-- Boundary lines in a row make empty parts -/
theorem pg_wrong5 : ¬ FeedLaw fun I o fs => (feedParse I o [fs.flatten.flatMap fun l => if (markOf (c' "--a") l) = some .delim then [l, c' "\n"] else [l]]) :=
  by_tag tI tI_ok [[c' "x: 1\n", c' "\n", c' "--a\n", c' "--a\n", c' "b: 1\n", c' "\n", c' "one\n", c' "--a--"]] (by decide) (by decide +kernel)
/-- The epilogue is None if nothing is behind the closing line, though it ended with a line end -/
theorem pg_wrong6 : ¬ FeedLaw fun I o fs => (feedParse I o fs).map (fun m => match m with | .mk a b c d e f p (some []) => .mk a b c d e f p none | m => m) :=
  by_tag tI tI_ok [[c' "x: 1\n", c' "\n", c' "--a\n", c' "\n", c' "one\n", c' "--a--\n"]] (by decide) (by decide +kernel)
/-- The line that is no header is lost -/
theorem pg_wrong7 : ¬ FeedLaw fun I o fs => (feedParse I o [fs.flatten.dropWhile fun l => !isHead l]) := by_tag tI tI_ok [[c' "text\n", c' "more\n"]] (by decide) (by decide +kernel)
/-- One block of a delivery status only -/
theorem pg_wrong8 : ¬ FeedLaw fun I o fs => (feedParse I o fs).map (fun m => match m with | .mk a b .delivery d e f p q => .mk a b .delivery d e (f.take 1) p q | m => m) :=
  by_tag tI tI_ok [[c' "d: 1\n", c' "\n", c' "b: 1\n"], [c' "\n", c' "b: 2\n"]] (by decide) (by decide +kernel)
/-- _headersonly is not looked at -/
theorem pg_wrong9 : ¬ FeedLaw fun I _ fs => feedParse I false fs := fails tI tI_ok true ex1 (by decide) fun e => absurd (congrArg tag e) (by decide +kernel)
def FeedLawHere : Prop := FeedLaw feedParse
theorem feedLawHere : FeedLawHere := feedLaw_proven
end PyLean.TextLibs.Em.Pg
