import PyLean.TextLibs.Zg.Body
import PyLean.TextLibs.Zg.Text
import PyLean.TextLibs.Gp.Prefix

/-!
`Translator('/').translate(pattern)` for a `str`: the bodies of Body.lean run one in the other, with the four calls of `re` and `str.replace` on
texts. The result is the text of `globT`, and so, for a pattern without `[`, that of the segments (Text.lean).
-/

namespace PyLean.TextLibs.Zg

open PyLean PyLean.JsonMod PyLean.JsonMod.Any PyLean.TextLibs.Gp PyLean.TextLibs.Ck
open PyLean.JsonMod.DecObj (JM Exn Out Then raise lift bind_run pure_run raise_run ite_run)

/-- The translator with `seps = '/'`, and its methods. -/
def tr : V := .glob "translator"
def matchO (m : Option PStr × PStr) : V := .cons (.glob "match") (.cons (match m.1 with | some t => .str t | none => .none) (.str m.2))

/-- The calls that run no method of the translator. -/
def callR (f : V) (l : List V) : JM St V V :=
  match f, l with
  | .glob "re.escape", [.str t] => pure (.str (escT t))
  | .glob "re.split", [.str p, .str t] => if p = cs "[/]+" then pure (.list (.chain ((splitRuns (t.length + 1) t).map .str))) else outside
  | .glob "re.sub", [.str p, .glob "handle_segment", .str t] => if p = cs "[^/]+" then pure (.str (starT t.length t)) else outside
  | .glob "separate", [.str t] => pure (.list (.chain ((findT t.length t).map matchO)))
  | .glob "map", [f, l] => pure (.cons (.glob "map") (.cons f l))
  | .bound (.str t) "replace", [.str a, .str b] => pure (.str (replT a b t.length t))
  | _, _ => ck.call f l

abbrev Methods := String → List V → JM St V V

def callM (ms : Methods) (f : V) (l : List V) : JM St V V :=
  match f with
  | .bound (.glob "translator") m => ms m l
  | _ => callR f l

/-- `''.join(map(f, l))` for an `f` that gives texts. -/
def joinGo (call : V → List V → JM St V V) (f : V) : List V → JM St V PStr
  | [] => pure []
  | m :: ms => do
    match ← call f [m] with
    | .str t => return t ++ (← joinGo call f ms)
    | _ => outside

def getR (o : V) (k : String) : JM St V V :=
  match o with
  | .glob "translator" => if k = "seps" then pure (.str [47]) else pure (.bound tr k)
  | .str t => if k = "replace" then pure (.bound (.str t) k) else ck.getattr o k
  | _ => ck.getattr o k

/-- The world in which `ms` are the methods of the translator. -/
def worldR (ms : Methods) : XWorld St V := { ck with
  call := callM ms
  getattr := getR
  op := fun o l => match o, l with
    | .meth "group", [.cons (.glob "match") (.cons set whole), i] => pure (if i = .int 0 then whole else set)
    | .meth "join", [.str [], .cons (.glob "map") (.cons f (.list l))] => do return .str (← joinGo (callM ms) f l.items)
    | .meth m, a :: args => if a = tr ∨ m = "replace" then do let f ← getR a m; callM ms f args else ckOp o l
    | _, _ => ckOp o l }

/-- Three levels: the methods that call no other one, `translate_core`, and `translate`. -/
def w0 : XWorld St V := worldR fun _ _ => outside
def m1 (n : Nat) : Methods := fun m l => match m, l with
  | "restrict_rglob", [p] => restrictP n w0 (tr, p)
  | "star_not_empty", [p] => starP w0 (tr, p)
  | "replace", [x] => replaceP w0 (tr, x)
  | _, _ => outside
def w1 (n : Nat) : XWorld St V := worldR (m1 n)
def m2 (n : Nat) : Methods := fun m l => match m, l with
  | "translate_core", [p] => coreP (w1 n) (tr, p)
  | "match_dirs", [p] => dirsP w0 (tr, p)
  | "extend", [p] => extendP w0 (tr, p)
  | _, _ => outside
def w2 (n : Nat) : XWorld St V := worldR (m2 n)

theorem replace_run (m : Option PStr × PStr) (hm : ∀ t, m.1 = some t → t ≠ []) (s : St) : replaceP w0 (tr, matchO m) s = (.ok (.str (pieceT m)), s) := by
  obtain ⟨g, w⟩ := m
  cases g with
  | some t =>
    obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil (hm t rfl)
    rfl
  | none => rfl

theorem find_ne : ∀ (n : Nat) (t : PStr), ∀ m ∈ findT n t, ∀ w, m.1 = some w → w ≠ []
  | 0, _, m, h => by simp [findT] at h
  | n + 1, [], m, h => by simp [findT] at h
  | n + 1, c :: u, m, h => by
    intro w hw
    have ih := find_ne n
    have h : m ∈ if c = 91 then match setEnd u with
        | some (a, r) => (some (91 :: (a ++ [93])), 91 :: (a ++ [93])) :: findT n r
        | none => if u.contains 93 then findT n u else [(none, c :: u)]
      else (none, (c :: u).takeWhile (· != 91)) :: findT n ((c :: u).dropWhile (· != 91)) := h
    split at h
    · split at h
      · rcases List.mem_cons.1 h with rfl | h
        · cases hw; simp
        · exact ih _ m h w hw
      · split at h
        · exact ih _ m h w hw
        · simp at h; subst h; cases hw
    · rcases List.mem_cons.1 h with rfl | h
      · cases hw
      · exact ih _ m h w hw

theorem join_run (n : Nat) : ∀ (l : List (Option PStr × PStr)) (s : St), (∀ m ∈ l, ∀ w, m.1 = some w → w ≠ []) →
    joinGo (callM (m1 n)) (.bound tr "replace") (l.map matchO) s = (.ok (l.flatMap pieceT), s)
  | [], s, _ => rfl
  | m :: l, s, h => by
    have h1 : callM (m1 n) (.bound tr "replace") [matchO m] s = (.ok (.str (pieceT m)), s) := replace_run m (h m (by simp)) s
    have h2 := join_run n l s fun m hm => h m (List.mem_cons_of_mem _ hm)
    simp only [List.map_cons, joinGo, bind_run, h1, h2, pure_run, List.flatMap_cons]

theorem stars_at : ∀ t : PStr, hasStars t = true ↔ ∃ i, i < t.length + 1 ∧ [42, 42].isPrefixOf (t.drop i) = true
  | [] => by simp [hasStars]
  | c :: t => by
    have ih := stars_at t
    constructor
    · intro h
      by_cases hc : ∃ u, c = 42 ∧ t = 42 :: u
      · obtain ⟨u, rfl, rfl⟩ := hc
        exact ⟨0, by simp, by simp [List.isPrefixOf]⟩
      · have h2 : hasStars t = true := by
          rw [hasStars] at h
          · exact h
          · intro u h1 h2; exact hc ⟨u, h1, h2⟩
        obtain ⟨i, h3, h4⟩ := ih.1 h2
        exact ⟨i + 1, by simp; omega, by simpa using h4⟩
    · rintro ⟨i, h1, h2⟩
      cases i with
      | zero =>
        cases t with
        | nil => simp [List.isPrefixOf] at h2
        | cons d u => simp [List.isPrefixOf] at h2; obtain ⟨rfl, rfl⟩ := h2; rfl
      | succ i =>
        have h3 : hasStars t = true := ih.2 ⟨i, by simp at h1; omega, by simpa using h2⟩
        by_cases hc : ∃ u, c = 42 ∧ t = 42 :: u
        · obtain ⟨u, rfl, rfl⟩ := hc; rfl
        · rw [hasStars]
          · exact h3
          · intro u h1 h2; exact hc ⟨u, h1, h2⟩

theorem bad_run (k : Nat) : ∀ (l : List PStr) (n : Nat) (s : St), l.length < n → s.its[k]? = some (l.map .str) →
    ∃ s', anyBad w0 (.it k) n s = (.ok (l.any badSeg), s') ∧ s'.log = s.log
  | _, 0, _, h, _ => absurd h (Nat.not_lt_zero _)
  | [], n + 1, s, _, hk => by
    have q : inGen w0 (w0.next (.it k)) s = (.ok none, s) := by
      simp only [inGen, tryX]
      rw [show w0.next (.it k) s = _ from next_it k s, List.getD_eq_getElem?_getD, hk]; rfl
    exact ⟨s, by simp only [anyBad, bind_run, q, pure_run]; rfl, rfl⟩
  | x :: l, n + 1, s, hn, hk => by
    let s1 : St := { s with its := s.its.set k (l.map .str) }
    have q : inGen w0 (w0.next (.it k)) s = (.ok (some (.str x)), s1) := by
      simp only [inGen, tryX]
      rw [show w0.next (.it k) s = _ from next_it k s, List.getD_eq_getElem?_getD, hk]; rfl
    have hc : (List.range (x.length + 1)).any (fun i => [42, 42].isPrefixOf (x.drop i)) = hasStars x := by
      rw [Bool.eq_iff_iff, stars_at, List.any_eq_true]
      simp [List.mem_range]
    have q2 : inGen w0 (inB w0 (w0.str (cs "**")) (.str x)) s1 = (.ok (hasStars x), s1) := by rw [← hc]; rfl
    have q3 : inGen w0 (w0.prim "!=" [.str x, w0.str (cs "**")]) s1 = (.ok (.bool (decide (V.str x ≠ V.str [42, 42]))), s1) := rfl
    have q4 (b : Bool) : w0.truth (.bool b) s1 = (.ok b, s1) := rfl
    have hkl : k < s.its.length := (List.getElem?_eq_some_iff.1 hk).1
    obtain ⟨s', h1, h2⟩ := bad_run k l n s1 (by simpa using hn) (by simp [s1, List.getElem?_set, hkl])
    simp only [anyBad, bind_run, q, q2, List.any_cons]
    cases hs : hasStars x with
    | false => exact ⟨s', by simpa [badSeg, hs] using h1, h2⟩
    | true =>
      simp only [ite_true, bind_run, q3, q4]
      by_cases he : x = [42, 42]
      · exact ⟨s', by simpa [badSeg, he] using h1, h2⟩
      · exact ⟨s1, by simp [badSeg, hs, he, V.str.injEq, pure_run], rfl⟩

theorem runs_len : ∀ (n : Nat) (t : PStr), (splitRuns n t).length ≤ n + 1
  | 0, _ => by simp [splitRuns]
  | n + 1, t => by
    rw [splitRuns]; split
    · simp
    · simp [runs_len n]

theorem restrict_run (t : PStr) (n : Nat) (hn : t.length + 2 < n) (s : St) : ∃ s', restrictP n w0 (tr, .str t) s =
    ((if (splitRuns (t.length + 1) t).any badSeg then .error (.py (.valueError "** must appear alone in a path segment")) else .ok .none), s') ∧ s'.log = s.log := by
  have q1 (s : St) : w0.getattr tr "seps" s = (.ok (.str [47]), s) := rfl
  have q2 (s : St) : g w0 "re.escape" [.str [47]] s = (.ok (.str [47]), s) := rfl
  have q3 (s : St) : w0.format (.str [47]) s = (.ok [47], s) := rfl
  have q4 (s : St) : g w0 "re.split" [w0.str (cs "[" ++ [47] ++ cs "]+"), .str t] s = (.ok (.list (.chain ((splitRuns (t.length + 1) t).map .str))), s) := rfl
  have q5 (l : List V) (s : St) : w0.op .iter [.list (.chain l)] s = (.ok (.it s.its.length), { s with its := s.its ++ [l] }) := by
    show newIter (V.chain l).items s = _
    rw [items_chain]; rfl
  obtain ⟨s', h1, h2⟩ := bad_run s.its.length (splitRuns (t.length + 1) t) n { s with its := s.its ++ [(splitRuns (t.length + 1) t).map .str] }
    (Nat.lt_of_le_of_lt (runs_len _ t) hn) (by simp)
  refine ⟨s', ?_, h2⟩
  simp only [restrictP, bind_run, q1, q2, q3, q4, q5, h1]
  cases (splitRuns (t.length + 1) t).any badSeg <;> rfl

theorem translate_run (t : PStr) (n : Nat) (hn : t.length + 2 < n) (s : St) : ∃ s', translateP (w2 n) (tr, .str t) s =
    ((match globT t with | some r => .ok (.str r) | none => .error (.py (.valueError "** must appear alone in a path segment"))), s') ∧ s'.log = s.log := by
  obtain ⟨s', h1, h2⟩ := restrict_run t n hn s
  refine ⟨s', ?_, h2⟩
  have g1 (s : St) : (w2 n).getattr tr "extend" s = (.ok (.bound tr "extend"), s) := rfl
  have g2 (s : St) : (w2 n).getattr tr "match_dirs" s = (.ok (.bound tr "match_dirs"), s) := rfl
  have g3 (s : St) : (w2 n).getattr tr "translate_core" s = (.ok (.bound tr "translate_core"), s) := rfl
  have c1 (s : St) : (w2 n).call (.bound tr "translate_core") [.str t] s = coreP (w1 n) (tr, .str t) s := rfl
  have c2 (x : PStr) (s : St) : (w2 n).call (.bound tr "match_dirs") [.str x] s = (.ok (.str (x ++ cs "[/]?")), s) := rfl
  have c3 (x : PStr) (s : St) : (w2 n).call (.bound tr "extend") [.str x] s = (.ok (.str (cs "(?s:" ++ x ++ cs ")\\z")), s) := rfl
  have r1 : (w1 n).op (.meth "restrict_rglob") [tr, .str t] s = restrictP n w0 (tr, .str t) s := rfl
  have r2 (s : St) : (w1 n).getattr tr "replace" s = (.ok (.bound tr "replace"), s) := rfl
  have r3 (s : St) : (w1 n).op (.meth "star_not_empty") [tr, .str t] s = (.ok (.str (starT t.length t)), s) := rfl
  have r4 (u : PStr) (s : St) : g (w1 n) "separate" [.str u] s = (.ok (.list (.chain ((findT u.length u).map matchO))), s) := rfl
  have r5 (f l : V) (s : St) : g (w1 n) "map" [f, l] s = (.ok (.cons (.glob "map") (.cons f l)), s) := rfl
  have r6 (l : List (Option PStr × PStr)) (hl : ∀ m ∈ l, ∀ w, m.1 = some w → w ≠ []) (s : St) :
      (w1 n).op (.meth "join") [(w1 n).str [], .cons (.glob "map") (.cons (.bound tr "replace") (.list (.chain (l.map matchO))))] s = (.ok (.str (l.flatMap pieceT)), s) := by
    show (do return V.str (← joinGo (callM (m1 n)) (.bound tr "replace") (V.chain (l.map matchO)).items) : JM St V V) s = _
    rw [items_chain, bind_run, join_run n l s hl]; rfl
  cases hb : (splitRuns (t.length + 1) t).any badSeg with
  | true => simp only [translateP, bind_run, g1, g2, g3, c1, coreP, r1, h1, globT, hb, ite_true]
  | false =>
    simp only [translateP, bind_run, g1, g2, g3, c1, coreP, r1, h1, globT, hb, Bool.false_eq_true, ite_false, r2, r3, r4, r5, r6 _ (find_ne _ _), c2, c3]
    simp [List.append_assoc, cs]

/-- For a `str` pattern without `[`: `Translator('/').translate(pattern)` raises `ValueError("** must appear alone in a path segment")` exactly
if one of the segments `pattern.split('/')` contains `**` and is longer. Else it is the text `(?s:` ... `[/]?)\z` with the segments, joined by `/`,
between: `*` alone is `[^/][^/]*`, `**` alone is `.*`, and in any other segment `*` is `[^/]*`, `?` is `[^/]`, and another character is what
`re.escape` gives for it. No operation of a script runs. (`n` is a bound of the loop over the segments.) -/
def GlobText : Prop :=
  ∀ (t : PStr) (n : Nat) (s : St), 91 ∉ t → t.length + 2 < n → ∃ s', s'.log = s.log ∧ translateP (w2 n) (tr, .str t) s =
    (if ∃ x ∈ segs t, hasStars x = true ∧ x ≠ cs "**" then .error (.py (.valueError "** must appear alone in a path segment"))
      else .ok (.str (cs "(?s:" ++ joinSl ((segs t).map segText) ++ cs "[/]?)\\z")), s')

theorem globText_proven : GlobText := by
  intro t n s h hn
  obtain ⟨s', h1, h2⟩ := translate_run t n hn s
  refine ⟨s', h2, ?_⟩
  rw [h1, glob_text t h]
  have : ((segs t).any badSeg = true) ↔ ∃ x ∈ segs t, hasStars x = true ∧ x ≠ cs "**" := by
    rw [List.any_eq_true]
    simp only [badSeg, Bool.and_eq_true, bne_iff_ne]; rfl
  by_cases hb : (segs t).any badSeg = true
  · rw [if_pos hb, if_pos (this.1 hb)]
  · rw [if_neg hb, if_neg (fun h => hb (this.2 h))]

end PyLean.TextLibs.Zg
