import PyLean.CoreLibs.EmailRest.EwLaws

/-! `decode` of _encoded_words.py gives back what `encode` took. -/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PyLean.CoreLibs.EmailRest

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.EmailMod
open PyLean.CoreLibs.Cli (raise bind_run pure_run raise_run cs)
open PyLean.TextLibs.Em (headCh Oct phraseChar one64)

/-- What the bytes `b` are as text of the charset `c` -/
def asTextFn (dec : T → T → T) (c b : T) : T := if c = cs "ascii" then b else dec c b
/-- For a text and a charset whose codec decodes what it encodes, where the charset is not `unknown-8bit` and has no `?` and no `*`, and a language that has no `?`, or is empty: the encoding given can be left out, None, `q` or `b`; `encode` gives a word, and `decode` of it gives the text, the charset as it is written, the language and no defect. -/
def CodeWordOf (e : ∀ {U O : Type}, World U O → O × Option O × Option O × Option O → M U O O) (d : ∀ {U O : Type}, World U O → O → M U O O) : Prop :=
  ∀ (enc dec : T → T → T) (s c l : T) (x : Option Val) (m : Cache) (n : Nat), GoodMap m → Oct (enc c s) → asTextFn dec c (enc c s) = s → (enc c s).length < n → 63 ∉ c → 42 ∉ c → c ≠ cs "unknown-8bit" → 63 ∉ l →
    (x = none ∨ x = some .none ∨ x = some (.str (cs "q")) ∨ x = some (.str (cs "b"))) →
    ∃ (w : T) (m' : Cache), GoodMap m' ∧ runC (e (ewOut2 n enc dec).W (.str s, some (.str c), x, some (.str l))) m = (.ok (.str w), m') ∧
      runC (d (ewOut2 n enc dec).W (.str w)) m' = (.ok (.tup [.str s, .str c, .str l, .lst []]), m')
def WordLaw : Prop := CodeWordOf encodeWord decodeWord

theorem splitC_app (c : Nat) : ∀ (a r : T), c ∉ a → splitC c (a ++ c :: r) = a :: splitC c r
  | [], r, _ => by simp [splitC]
  | x :: a, r, h => by
    have h1 : x ≠ c := fun e => h (by simp [e])
    simp only [List.cons_append, splitC, h1, ite_false, splitC_app c a r fun y => h (by simp [y])]
theorem splitC_none (c : Nat) : ∀ (a : T), c ∉ a → splitC c a = [a]
  | [], _ => rfl
  | x :: a, h => by
    have h1 : x ≠ c := fun e => h (by simp [e])
    simp only [splitC, h1, ite_false, splitC_none c a fun y => h (by simp [y])]
/-- The language with its mark -/
def star (l : T) : T := if l = [] then l else 42 :: l
theorem partC_star (l : T) : ∀ c : T, 42 ∉ c → ∃ p, partC 42 (c ++ star l) = (c, p, l)
  | [], _ => by unfold star; by_cases hl : l = [] <;> simp [hl, partC]
  | x :: c, h => by
    obtain ⟨p, hp⟩ := partC_star l c fun y => h (by simp [y])
    exact ⟨p, by simp only [List.cons_append, partC, ite_eq_right (show x ≠ 42 from fun e => h (by simp [e])), hp]⟩
/-- The word -/
def wordT (c l k e : T) : T := cs "=?" ++ c ++ l ++ 63 :: k ++ 63 :: e ++ cs "?="
theorem split_word {c l k e : T} (hc : 63 ∉ c) (hl : 63 ∉ l) (hk : 63 ∉ k) (he : 63 ∉ e) : splitC 63 (wordT c l k e) = [cs "=", c ++ l, k, e, cs "="] := by
  have h : wordT c l k e = cs "=" ++ 63 :: ((c ++ l) ++ 63 :: (k ++ 63 :: (e ++ 63 :: cs "="))) := by simp [wordT, cs]
  rw [h, splitC_app _ _ _ (by decide), splitC_app _ _ _ (by simp [hc, hl]), splitC_app _ _ _ hk, splitC_app _ _ _ he, splitC_none _ _ (by decide)]

section
variable (n : Nat) (enc dec : T → T → T)
/-- The code `q` or `b`, and the text that it makes of bytes -/
def coded (q : Bool) (d : T) : T := if q = true then d.flatMap headCh else one64 d
def codeT (q : Bool) : T := if q = true then cs "q" else cs "b"
theorem coded_no {q : Bool} {d : T} (h : Oct d) : 63 ∉ coded q d := by
  intro hx; unfold coded at hx
  have : phraseChar 63 = true := by cases q with
    | true => exact q_chars h 63 hx
    | false => exact b_chars h 63 hx
  exact absurd this (by decide)
theorem encoder_run (q : Bool) {d : T} (h : Oct d) (hn : d.length < n) {m : Cache} (hm : GoodMap m) (i : List (List Val)) : ∃ m', GoodMap m' ∧
    (ewOut2 n enc dec).W.call "_(_)" [.obj (if q = true then "encode_q" else "encode_b"), .str d] ⟨m, i⟩ = (.ok (.str (coded q d)), ⟨m', i⟩) := by
  cases q with
  | true =>
    refine ⟨_, fold_good d m hm, ?_⟩
    rw [call_eq _ (by decide), show (ewOut2 n enc dec).call "_(_)" [.obj (if true = true then "encode_q" else "encode_b"), .str d] m = runC (encodeQ (ewOut1 enc dec).W n (.str d)) m from rfl, encQ_run enc dec d m hm n hn]; rfl
  | false =>
    refine ⟨_, hm, ?_⟩
    rw [call_eq _ (by decide), show (ewOut2 n enc dec).call "_(_)" [.obj (if false = true then "encode_q" else "encode_b"), .str d] m = runC (encodeB (ewOut1 enc dec).W (.str d)) m from rfl, encB_run enc dec h m]; rfl
theorem decoder_run (q : Bool) {d : T} (h : Oct d) (m : Cache) (i : List (List Val)) :
    (ewOut2 n enc dec).W.call "_(_)" [.obj (if q = true then "decode_q" else "decode_b"), .str (coded q d)] ⟨m, i⟩ = (.ok (.tup [.str d, .lst []]), ⟨m, i⟩) := by
  cases q with
  | true => rw [call_eq _ (by decide), show (ewOut2 n enc dec).call "_(_)" [.obj (if true = true then "decode_q" else "decode_b"), .str (coded true d)] m = runC (decodeQ (ewOut1 enc dec).W (.str (d.flatMap headCh))) m from rfl, decQ_run enc dec h m]
  | false => rw [call_eq _ (by decide), show (ewOut2 n enc dec).call "_(_)" [.obj (if false = true then "decode_q" else "decode_b"), .str (coded false d)] m = runC (decodeB (ewOut1 enc dec).W (.str (one64 d))) m from rfl, decB_run enc dec h m]
/-- `decode` of a word -/
theorem decodeWord_run {c l d : T} (q : Bool) (hd : Oct d) (hc : 63 ∉ c) (hc' : 42 ∉ c) (hl : 63 ∉ l) (m : Cache) :
    runC (decodeWord (ewOut2 n enc dec).W (.str (wordT c (star l) (codeT q) (coded q d)))) m = (.ok (.tup [.str (asTextFn dec c d), .str c, .str l, .lst []]), m) := by
  have hs : 63 ∉ star l := by unfold star; split <;> simp_all
  have hk : 63 ∉ codeT q := by cases q <;> decide
  obtain ⟨p, hp⟩ := partC_star l c hc'
  have e1 : five (ewOut2 n enc dec).W (.lst ((splitC 63 (wordT c (star l) (codeT q) (coded q d))).map .str)) ⟨m, []⟩ = (.ok (.str (cs "="), .str (c ++ star l), .str (codeT q), .str (coded q d), .str (cs "=")), ⟨m, []⟩) := by
    rw [split_word hc hs hk (coded_no hd)]; rfl
  have e2 : (ewOut2 n enc dec).W.call "_.partition(_)" [.str (c ++ star l), .str (cs "*")] ⟨m, []⟩ = (.ok (.tup [.str c, .str p, .str l]), ⟨m, []⟩) := by
    show ((Except.ok (let (a, b, c) := partC 42 (c ++ star l); Val.tup [.str a, .str b, .str c]) : Except Val Val), _) = _
    rw [hp]; rfl
  have e3 : (ewOut2 n enc dec).W.call "_.lower()" [.str (codeT q)] ⟨m, []⟩ = (.ok (.str (codeT q)), ⟨m, []⟩) := by cases q <;> rfl
  have e4 : idx (ewOut2 n enc dec).W (.obj "_cte_decoders") (.str (codeT q)) ⟨m, []⟩ = (.ok (.obj (if q = true then "decode_q" else "decode_b")), ⟨m, []⟩) := by cases q <;> rfl
  unfold runC decodeWord
  rw [bind_run, show (ewOut2 n enc dec).W.call "_.split(_)" [.str (wordT c (star l) (codeT q) (coded q d)), (ewOut2 n enc dec).W.s "?"] ⟨m, []⟩ = (.ok (.lst ((splitC 63 (wordT c (star l) (codeT q) (coded q d))).map .str)), ⟨m, []⟩) from rfl]
  dsimp only
  rw [bind_run, e1]; dsimp only
  rw [bind_run, show (ewOut2 n enc dec).W.s "*" = .str (cs "*") from rfl, e2]; dsimp only
  rw [bind_run, show (ewOut2 n enc dec).W.triple (.tup [.str c, .str p, .str l]) ⟨m, []⟩ = (.ok (.str c, .str p, .str l), ⟨m, []⟩) from rfl]; dsimp only
  rw [bind_run, e3]; dsimp only
  rw [bind_run, show (ewOut2 n enc dec).W.call "_.encode(_, _)" [.str (coded q d), (ewOut2 n enc dec).W.s "ascii", (ewOut2 n enc dec).W.s "surrogateescape"] ⟨m, []⟩ = (.ok (.str (coded q d)), ⟨m, []⟩) from rfl]; dsimp only
  rw [bind_run, show (ewOut2 n enc dec).W.glob "_cte_decoders" = .obj "_cte_decoders" from rfl, e4]; dsimp only
  rw [bind_run, decoder_run n enc dec q hd]
  rfl
/-- `encode` with the code that is chosen -/
theorem encodeWord_run {s c l : T} {x : Option Val} (hd : Oct (enc c s)) (hn : (enc c s).length < n) (hu : c ≠ cs "unknown-8bit") {m : Cache} (hm : GoodMap m) (hx : x = none ∨ x = some .none ∨ x = some (.str (cs "q")) ∨ x = some (.str (cs "b"))) :
    ∃ (q : Bool) (m' : Cache), GoodMap m' ∧ runC (encodeWord (ewOut2 n enc dec).W (.str s, some (.str c), x, some (.str l))) m = (.ok (.str (wordT c (star l) (codeT q) (coded q (enc c s)))), m') := by
  let W := (ewOut2 n enc dec).W
  let tail (enc' : Val) : LM Cache Val := do
    let e ← W.call "_(_)" [← idx W (.obj "_cte_encoders") enc', .str (enc c s)]
    let lang ← if (← W.truth (.str l)) = true then add W (.str (cs "*")) (.str l) else pure (.str l)
    W.call "_.format(_, _, _, _)" [.str (cs "=?{}{}?{}?{}?="), .str c, lang, enc', e]
  have ht : ∀ (q : Bool) (m : Cache), GoodMap m → ∃ m', GoodMap m' ∧ tail (.str (codeT q)) ⟨m, []⟩ = (.ok (.str (wordT c (star l) (codeT q) (coded q (enc c s)))), ⟨m', []⟩) := by
    intro q m hm
    obtain ⟨m', h1, h2⟩ := encoder_run n enc dec q hd hn hm []
    refine ⟨m', h1, ?_⟩
    dsimp only [tail, W]
    rw [bind_run, show idx (ewOut2 n enc dec).W (.obj "_cte_encoders") (.str (codeT q)) ⟨m, []⟩ = (.ok (.obj (if q = true then "encode_q" else "encode_b")), ⟨m, []⟩) by cases q <;> rfl]; dsimp only
    rw [bind_run, h2]; dsimp only
    rw [bind_run, show (ewOut2 n enc dec).W.truth (.str l) ⟨m', []⟩ = (.ok (!l.isEmpty), ⟨m', []⟩) from rfl]; dsimp only
    cases l <;> rfl
  have hb : W.test "_ == _" [.str c, .str (cs "unknown-8bit")] ⟨m, []⟩ = (.ok false, ⟨m, []⟩) := by
    show (Except.ok (c == cs "unknown-8bit"), _) = _
    rw [beq_eq_false_iff_ne.2 hu]
  have given : ∀ q : Bool, runC (encodeWord W (.str s, some (.str c), some (.str (codeT q)), some (.str l))) m = runC (tail (.str (codeT q))) m := by
    intro q
    unfold runC encodeWord
    simp only [Option.getD_some]
    rw [bind_run, show W.s "unknown-8bit" = .str (cs "unknown-8bit") from rfl, hb]
    rfl
  have picked : ∀ x : Option Val, x.getD .none = .none → ∃ (q : Bool) (m' : Cache), GoodMap m' ∧ runC (encodeWord W (.str s, some (.str c), x, some (.str l))) m = runC (tail (.str (codeT q))) m' := by
    intro x hx
    have hq := lenQ_run enc dec (enc c s) m hm n hn
    have hB := lenB_run enc dec hd ((enc c s).foldl lookM m)
    refine ⟨decide (((((enc c s).flatMap headCh).length : Int) - (one64 (enc c s)).length) < 5), (enc c s).foldl lookM m, fold_good _ m hm, ?_⟩
    have l1 : lengthBy W "q" (.str (enc c s)) ⟨m, []⟩ = (.ok (.int ((enc c s).flatMap headCh).length), ⟨(enc c s).foldl lookM m, []⟩) := by
      unfold lengthBy; rw [bind_run, show idx W (W.glob "_cte_encode_length") (W.s "q") ⟨m, []⟩ = (.ok (.obj "len_q"), ⟨m, []⟩) from rfl]; dsimp only
      rw [call_eq _ (by decide), show (ewOut2 n enc dec).call "_(_)" [.obj "len_q", .str (enc c s)] m = runC (lenQ (ewOut1 enc dec).W n (.str (enc c s))) m from rfl, hq]
    have l2 : lengthBy W "b" (.str (enc c s)) ⟨(enc c s).foldl lookM m, []⟩ = (.ok (.int (one64 (enc c s)).length), ⟨(enc c s).foldl lookM m, []⟩) := by
      unfold lengthBy; rw [bind_run, show ∀ m, idx W (W.glob "_cte_encode_length") (W.s "b") ⟨m, []⟩ = (.ok (.obj "len_b"), ⟨m, []⟩) from fun _ => rfl]; dsimp only
      rw [call_eq _ (by decide), show ∀ m, (ewOut2 n enc dec).call "_(_)" [.obj "len_b", .str (enc c s)] m = runC (lenB (ewOut1 enc dec).W (.str (enc c s))) m from fun _ => rfl, hB]
    unfold runC encodeWord
    simp only [Option.getD_some]
    rw [show x.getD W.none = .none from hx, bind_run, show W.s "unknown-8bit" = .str (cs "unknown-8bit") from rfl, hb]
    dsimp only
    simp only [Bool.false_eq_true, ite_false]
    rw [bind_run, show W.call "_.encode(_)" [.str s, .str c] ⟨m, []⟩ = (.ok (.str (enc c s)), ⟨m, []⟩) from rfl]; dsimp only
    rw [show W.isNone Val.none = true from rfl]
    simp only [Bool.true_eq_false, ite_false]
    rw [bind_run, l1]; dsimp only
    rw [bind_run, l2]; dsimp only
    rw [bind_run, show ∀ (a b : Int) i, W.call "_ - _" [.int a, .int b] i = (.ok (.int (a - b)), i) from fun _ _ _ => rfl]; dsimp only
    rw [bind_run, show ∀ (a : Int) i, W.test "_ < _" [.int a, W.int 5] i = (.ok (decide (a < 5)), i) from fun _ _ => rfl]; dsimp only
    cases decide (((((enc c s).flatMap headCh).length : Int) - (one64 (enc c s)).length) < 5) <;> rfl
  rcases hx with rfl | rfl | rfl | rfl
  · obtain ⟨q, m1, h1, h2⟩ := picked none rfl
    obtain ⟨m', h3, h4⟩ := ht q m1 h1
    exact ⟨q, m', h3, h2.trans (by unfold runC; rw [h4])⟩
  · obtain ⟨q, m1, h1, h2⟩ := picked (some .none) rfl
    obtain ⟨m', h3, h4⟩ := ht q m1 h1
    exact ⟨q, m', h3, h2.trans (by unfold runC; rw [h4])⟩
  · obtain ⟨m', h3, h4⟩ := ht true m hm
    exact ⟨true, m', h3, (given true).trans (by unfold runC; rw [h4])⟩
  · obtain ⟨m', h3, h4⟩ := ht false m hm
    exact ⟨false, m', h3, (given false).trans (by unfold runC; rw [h4])⟩
end
theorem wordLaw_proven : WordLaw := by
  intro enc dec s c l x m n hm hd hs hn h1 h2 h3 h4 hx
  obtain ⟨q, m', h5, h6⟩ := encodeWord_run n enc dec (l := l) hd hn h3 hm hx
  exact ⟨_, m', h5, h6, by rw [decodeWord_run n enc dec q hd h1 h2 h4, hs]⟩
/-- A `decode` that does not know of languages breaks the law. -/
theorem dwLang_law_wrong : ¬CodeWordOf encodeWord dwLang := by
  intro h
  obtain ⟨w, m', -, h1, h2⟩ := h (fun _ t => t) (fun _ t => t) [65] [97] [120] (some (.str (cs "q"))) [(32, [95])] 5 goodMap_first (by unfold Oct; decide) rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by simp)
  have h3 : runC (encodeWord (ewOut2 5 (fun _ t => t) (fun _ t => t)).W (.str [65], some (.str [97]), some (.str (cs "q")), some (.str [120]))) [(32, [95])] = (.ok (.str (cs "=?a*x?q?A?=")), [(65, [65]), (32, [95])]) := rfl
  have h4 := h3.symm.trans h1
  injection h4 with h4 h5; injection h4 with h4; injection h4 with h4; subst h4; subst h5
  have h6 := congrArg (fun r : Except Val Val × Cache => match r.1 with | .ok (.tup [_, .str c, _, _]) => c | _ => []) h2
  revert h6; decide +kernel
end PyLean.CoreLibs.EmailRest
