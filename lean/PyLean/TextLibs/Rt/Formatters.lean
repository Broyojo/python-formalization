import PyLean.TextLibs.Rt.Config
import PyLean.TextLibs.Rt.Qname
import PyLean.TextLibs.Rt.Frame

/-! `_create_formatters` of Lib/logging/config.py on actual values: the formatters that a configuration file names -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxRecDepth 100000
namespace PyLean.TextLibs.Rt

open PyLean PyLean.TextLibs.Sh PyLean.TextLibs.Op
open PyLean.TextLibs.Zm (splitAt joinWith)
open PyLean.TextLibs.Rt.Fr (strip)
open PyLean.CoreLibs.Cli (raise tryX cs bind_run pure_run raise_run)

/-- A configuration: which sections there are, and the text of an option in a section, if the parser gives one. `ev` what a text is in the module `logging`, `res` the object of a dotted name, `make` what a class gives for three arguments and `defaults`; each may raise. -/
structure CpW where
  has : T → Bool
  opt : T → T → Option T
  ev : T → Except V V
  res : T → Except V V
  make : V → List V → Option V → Except V V
def optV' : Option T → V | some t => .str t | none => .none
def ofE : Except V V → Mv V | .ok v => pure v | .error e => raise e
@[rrun] theorem ofE_ok (v : V) : ofE (.ok v) = pure v := rfl
@[rrun] theorem ofE_err (e : V) : ofE (.error e) = raise e := rfl
def cpT (w : CpW) (n : String) (a : List V) : Option (Mv V) := match n, a with
  | "_[_]", [.name "cp", .str s] => some (if w.has s = true then pure (.clo "section" [.str s]) else raise (.exc "KeyError" [.str s]))
  | "_[_]", [.clo "section" [.str s], .str o] => some (match w.opt s o with | some t => pure (.str t) | none => raise (.exc "KeyError" [.str o]))
  | "_.get(_)", [.clo "section" [.str s], .str o] => some (pure (optV' (w.opt s o)))
  | "_.get(_, _, raw=_, fallback=_)", [.name "cp", .str s, .str o, .bool true, .none] => some (pure (optV' (w.opt s o)))
  | "_.get(_, _, raw=_, fallback=_)", [.name "cp", .str s, .str o, .bool true, .str f] => some (pure (.str ((w.opt s o).getD f)))
  | "_.split(_)", [.str s, .str [c]] => some (pure (.lst ((splitAt c s).map .str)))
  | "_strip_spaces(_)", [.lst l] => some (match strs l with | some l => pure (.lst ((l.map strip).map .str)) | none => unmodelled)
  | "vars(_)", [.name "logging"] => some (pure (.name "vars"))
  | "eval(_, _)", [.str t, .name "vars"] => some (ofE (w.ev t))
  | "_resolve(_)", [.str t] => some (ofE (w.res t))
  | "_(_, _, _)", [c, x, y, z] => some (ofE (w.make c [x, y, z] none))
  | "_(_, _, _, defaults=_)", [c, x, y, z, d] => some (ofE (w.make c [x, y, z] (some d)))
  | "{}", [] => some newDict
  | "_[_] = _", [.obj k, .str t, v] => some (withD k fun l => putV k (.dct (dictP t v l)))
  | _, _ => none
rtable cpT
abbrev Wcp (w : CpW) : World St V := vW (also (cpT w) base) cmps
/-- The class of the formatter: that of the option `class`, or `logging.Formatter` without one or for an empty one -/
inductive ClassIs (w : CpW) (sect : T) : Except V V → Prop
  | own {c : T} : w.opt sect (cs "class") = some c → c ≠ [] → ClassIs w sect (w.res c)
  | std : (∀ c, w.opt sect (cs "class") = some c → c = []) → ClassIs w sect (.ok (.name "logging.Formatter"))
/-- The formatter `form` is made from the section `formatter_<form>`: its class is called with `format`, `datefmt` (None without them) and `style` ('%' without it), and `defaults`, evaluated, if it is there. -/
inductive Makes (w : CpW) (form : T) : Except V V → Prop
  | noSection : w.has (cs "formatter_" ++ form) = false → Makes w form (.error (.exc "KeyError" [.str (cs "formatter_" ++ form)]))
  | noClass {e} : w.has (cs "formatter_" ++ form) = true → ClassIs w (cs "formatter_" ++ form) (.error e) → Makes w form (.error e)
  | plain {c} : w.has (cs "formatter_" ++ form) = true → ClassIs w (cs "formatter_" ++ form) (.ok c) → w.opt (cs "formatter_" ++ form) (cs "defaults") = none →
      Makes w form (w.make c [optV' (w.opt (cs "formatter_" ++ form) (cs "format")), optV' (w.opt (cs "formatter_" ++ form) (cs "datefmt")), .str ((w.opt (cs "formatter_" ++ form) (cs "style")).getD (cs "%"))] none)
  | badDefaults {c d e} : w.has (cs "formatter_" ++ form) = true → ClassIs w (cs "formatter_" ++ form) (.ok c) → w.opt (cs "formatter_" ++ form) (cs "defaults") = some d → w.ev d = .error e → Makes w form (.error e)
  | withDefaults {c d v} : w.has (cs "formatter_" ++ form) = true → ClassIs w (cs "formatter_" ++ form) (.ok c) → w.opt (cs "formatter_" ++ form) (cs "defaults") = some d → w.ev d = .ok v →
      Makes w form (w.make c [optV' (w.opt (cs "formatter_" ++ form) (cs "format")), optV' (w.opt (cs "formatter_" ++ form) (cs "datefmt")), .str ((w.opt (cs "formatter_" ++ form) (cs "style")).getD (cs "%"))] (some v))
/-- `_create_formatters(cp)`: the option `keys` of the section `formatters` (a KeyError without one of them) is empty, and then the result is an empty dict; or it has names with commas between them, whose white space at the ends does not count, and the result is a new dict that has for each of the names, and for nothing else, the formatter that is made from its section. If a formatter cannot be made, the exception of the first such name is raised. -/
def FormattersLaw (f : CpW → Nat → V → Mv V) : Prop := ∀ (w : CpW) (n : Nat) (s : St), (∀ keys, w.opt (cs "formatters") (cs "keys") = some keys → keys.length + 1 < n) →
  let r := f w n (.name "cp") s
  (∀ j < s.top, ∀ a, r.2.heap j a = s.heap j a) ∧ (w.has (cs "formatters") = false → r.1 = .error (.exc "KeyError" [.str (cs "formatters")])) ∧ (w.has (cs "formatters") = true → w.opt (cs "formatters") (cs "keys") = none → r.1 = .error (.exc "KeyError" [.str (cs "keys")])) ∧
  ∀ keys, w.has (cs "formatters") = true → w.opt (cs "formatters") (cs "keys") = some keys →
    let names := if keys = [] then [] else (splitAt 44 keys).map strip
    (∀ mk : T → V, (∀ t ∈ names, Makes w t (.ok (mk t))) → ∃ k d, r.1 = .ok (.obj k) ∧ s.top ≤ k ∧ r.2.heap k "[]" = some (.dct d) ∧ ∀ t, dictF t d = if t ∈ names then some (mk t) else none) ∧
    ∀ a t b e, names = a ++ t :: b → (∀ u ∈ a, ∃ v, Makes w u (.ok v)) → Makes w t (.error e) → r.1 = .error e
def FormattersReal : Prop := FormattersLaw fun w n => Lf.createFormatters (Wcp w) n

theorem class_one {w : CpW} {q : T} {r r'} (h : ClassIs w q r) (h' : ClassIs w q r') : r = r' := by
  cases h <;> cases h'
  · rename_i a _ _ b _; rw [a] at b; cases b; rfl
  · rename_i a n h; exact absurd (h _ a) n
  · rename_i h _ a n; exact absurd (h _ a) n
  · rfl
/-- One name has one outcome. -/
theorem makes_one {w : CpW} {t : T} {r r'} (h : Makes w t r) (h' : Makes w t r') : r = r' := by
  cases h with
  | noSection a => cases h' <;> first | rfl | (rename_i b _; rw [a] at b; cases b) | (rename_i b _ _; rw [a] at b; cases b) | (rename_i b _ _ _; rw [a] at b; cases b)
  | noClass a c => cases h' with
    | noSection b => rw [a] at b; cases b
    | noClass _ c' => exact class_one c c'
    | plain _ c' _ => cases class_one c c'
    | badDefaults _ c' _ _ => cases class_one c c'
    | withDefaults _ c' _ _ => cases class_one c c'
  | plain a c d => cases h' with
    | noSection b => rw [a] at b; cases b
    | noClass _ c' => cases class_one c c'
    | plain _ c' _ => cases class_one c c'; rfl
    | badDefaults _ c' d' _ => rw [d] at d'; cases d'
    | withDefaults _ c' d' _ => rw [d] at d'; cases d'
  | badDefaults a c d e => cases h' with
    | noSection b => rw [a] at b; cases b
    | noClass _ c' => cases class_one c c'
    | plain _ c' d' => rw [d] at d'; cases d'
    | badDefaults _ c' d' e' => rw [d] at d'; cases d'; rw [e] at e'; cases e'; rfl
    | withDefaults _ c' d' e' => rw [d] at d'; cases d'; rw [e] at e'; cases e'
  | withDefaults a c d e => cases h' with
    | noSection b => rw [a] at b; cases b
    | noClass _ c' => cases class_one c c'
    | plain _ c' d' => rw [d] at d'; cases d'
    | badDefaults _ c' d' e' => rw [d] at d'; cases d'; rw [e] at e'; cases e'
    | withDefaults _ c' d' e' => rw [d] at d'; cases d'; rw [e] at e'; cases e'; cases class_one c c'; rfl
theorem dictP_get (t u : T) (v : V) : ∀ d, dictF u (dictP t v d) = if u = t then some v else dictF u d
  | [] => by by_cases c : u = t <;> simp [dictP, dictF, isT, c]
  | (a, b) :: d => by
    unfold dictP
    by_cases h : isT t a = true
    · rw [if_pos h]
      cases a with
      | str x =>
        have : t = x := by simpa [isT] using h
        subst this
        by_cases c : u = t <;> simp [dictF, isT, c]
      | _ => simp [isT] at h
    · rw [if_neg h]
      unfold dictF
      rw [dictP_get t u v d]
      by_cases h2 : isT u a = true
      · rw [if_pos h2, if_pos h2]
        by_cases c : u = t
        · subst c; exact absurd h2 h
        · rw [if_neg c]
      · rw [if_neg h2, if_neg h2]
def tailF (w : CpW) (k : Nat) (t : T) (c fs dfs stl defaults : V) : Mv Unit := do
  let f ← if (Wcp w).isNone defaults = false then do
      let d ← Lf.evalIn (Wcp w) defaults
      (Wcp w).call "_(_, _, _, defaults=_)" [c, fs, dfs, stl, d]
    else (Wcp w).call "_(_, _, _)" [c, fs, dfs, stl]
  do_ (Wcp w) "_[_] = _" [.obj k, .str t, f]
theorem one_eq (w : CpW) (k : Nat) (t : T) : Lf.oneFormatter (Wcp w) (.name "cp") (.obj k) (.str t) = (do
  let sect ← Op.fmt (Wcp w) "formatter_%s" (.str t)
  let fs ← Lf.option (Wcp w) (.name "cp") sect "format" .none
  let dfs ← Lf.option (Wcp w) (.name "cp") sect "datefmt" .none
  let stl ← Lf.option (Wcp w) (.name "cp") sect "style" (.str (cs "%"))
  let defaults ← Lf.option (Wcp w) (.name "cp") sect "defaults" .none
  let cn ← (Wcp w).call "_.get(_)" [← Lf.idx (Wcp w) (.name "cp") sect, .str (cs "class")]
  let c ← if (← (Wcp w).truth cn) = true then (Wcp w).call "_resolve(_)" [cn] else pure (.name "logging.Formatter")
  tailF w k t c fs dfs stl defaults) := rfl
/-- What a step leaves: the dict with the formatter, or an exception -/
def left1 (k : Nat) (t : T) (d : List (V × V)) (s : St) : Except V V → Rv Unit | .ok v => (.ok (), { s with heap := s.heap.set k "[]" (.dct (dictP t v d)) }) | .error e => (.error e, s)
theorem cpTail_run (w : CpW) (k : Nat) (t : T) (c fs dfs stl : V) (o : Option T) (s : St) (d : List (V × V)) (h : s.heap k "[]" = some (.dct d)) :
    tailF w k t c fs dfs stl (optV' o) s = left1 k t d s (match o with | none => w.make c [fs, dfs, stl] none | some x => match w.ev x with | .ok v => w.make c [fs, dfs, stl] (some v) | .error e => .error e) := by
  unfold tailF Lf.evalIn
  cases o with
  | none => cases m : w.make c [fs, dfs, stl] none <;> vrun [optV', m, h, left1]
  | some x =>
    cases ev : w.ev x with
    | error e => vrun [optV', ev, left1]
    | ok v => cases m : w.make c [fs, dfs, stl] (some v) <;> vrun [optV', ev, m, h, left1]
theorem cpHead_run (w : CpW) (k : Nat) (t : T) (s : St) : Lf.oneFormatter (Wcp w) (.name "cp") (.obj k) (.str t) s = if w.has (cs "formatter_" ++ t) = true then
    (match (match w.opt (cs "formatter_" ++ t) (cs "class") with | some (x :: l) => w.res (x :: l) | _ => .ok (.name "logging.Formatter")) with
      | .ok c => tailF w k t c (optV' (w.opt (cs "formatter_" ++ t) (cs "format"))) (optV' (w.opt (cs "formatter_" ++ t) (cs "datefmt"))) (.str ((w.opt (cs "formatter_" ++ t) (cs "style")).getD (cs "%"))) (optV' (w.opt (cs "formatter_" ++ t) (cs "defaults"))) s
      | .error e => (.error e, s)) else (.error (.exc "KeyError" [.str (cs "formatter_" ++ t)]), s) := by
  have pf : pctM (cs "formatter_%s") [.str t] = pure (.str (cs "formatter_" ++ t)) := by
    unfold pctM
    rw [show cs "formatter_%s" = cs "formatter_" ++ cs "%s" from rfl, pct_lit _ _ _ (by decide)]
    simp [cs, pct, strV]
  rw [one_eq]; unfold Lf.option Lf.idx Op.fmt
  cases hs : w.has (cs "formatter_" ++ t) with
  | false => vrun [pf, hs]
  | true =>
    rcases cl : w.opt (cs "formatter_" ++ t) (cs "class") with _ | (_ | ⟨x, l⟩)
    · vrun [pf, hs, cl, optV']
    · vrun [pf, hs, cl, optV', List.isEmpty_nil]
    · cases rs : w.res (x :: l) <;> vrun [pf, hs, cl, rs, optV', List.isEmpty_cons]
/-- One pass: the outcome of the name, and the dict with it -/
theorem cpPass_run (w : CpW) (t : T) (k : Nat) (s : St) (d : List (V × V)) (h : s.heap k "[]" = some (.dct d)) : ∃ r, Makes w t r ∧ Lf.oneFormatter (Wcp w) (.name "cp") (.obj k) (.str t) s = left1 k t d s r := by
  rw [cpHead_run]
  cases hs : w.has (cs "formatter_" ++ t) with
  | false => exact ⟨_, .noSection hs, rfl⟩
  | true =>
    rw [if_pos rfl]
    have C : ClassIs w (cs "formatter_" ++ t) (match w.opt (cs "formatter_" ++ t) (cs "class") with | some (x :: l) => w.res (x :: l) | _ => .ok (.name "logging.Formatter")) := by
      rcases cl : w.opt (cs "formatter_" ++ t) (cs "class") with _ | (_ | ⟨x, l⟩)
      · exact .std (by simp [cl])
      · exact .std (by simp [cl])
      · exact .own cl (by simp)
    generalize (match w.opt (cs "formatter_" ++ t) (cs "class") with | some (x :: l) => w.res (x :: l) | _ => .ok (.name "logging.Formatter")) = rc at C ⊢
    cases rc with
    | error e => exact ⟨_, .noClass hs C, rfl⟩
    | ok c =>
      dsimp only; rw [cpTail_run w k t _ _ _ _ _ s d h]
      cases df : w.opt (cs "formatter_" ++ t) (cs "defaults") with
      | none => exact ⟨_, .plain hs C df, rfl⟩
      | some x => cases ev : w.ev x with
        | error e => exact ⟨_, .badDefaults hs C df ev, by simp only [ev]⟩
        | ok v => exact ⟨_, .withDefaults hs C df ev, by simp only [ev]⟩
/-- The loop over the names -/
theorem names_run (w : CpW) (k i : Nat) : ∀ (names : List T) (n : Nat) (s : St) (d : List (V × V)), names.length < n → s.its i = names.map .str → s.heap k "[]" = some (.dct d) →
    ∃ r s', forX (Wcp w) (fun _ form => Lf.oneFormatter (Wcp w) (.name "cp") (.obj k) form) (.it i) n () s = (r, s') ∧ (∀ j a, j ≠ k → s'.heap j a = s.heap j a) ∧
      (∀ mk : T → V, (∀ t ∈ names, Makes w t (.ok (mk t))) → r = .ok () ∧ ∃ d', s'.heap k "[]" = some (.dct d') ∧ ∀ u, dictF u d' = if u ∈ names then some (mk u) else dictF u d) ∧
      ∀ a t b e, names = a ++ t :: b → (∀ u ∈ a, ∃ v, Makes w u (.ok v)) → Makes w t (.error e) → r = .error e
  | [], n + 1, s, d, _, hi, hd => ⟨_, s, for_nil rfl hi, fun _ _ _ => rfl, fun mk _ => ⟨rfl, d, hd, fun u => by simp⟩, fun a t b e h => by simp at h⟩
  | t :: names, n + 1, s, d, hn, hi, hd => by
    obtain ⟨r, hr, e⟩ := cpPass_run w t k (pop s i (names.map .str)) d hd
    rw [for_cons rfl (l := names.map .str) hi]
    rw [e]
    unfold left1
    cases r with
    | error x =>
      refine ⟨_, _, rfl, fun _ _ _ => rfl, fun mk h => ?_, fun a u b y h h1 h2 => ?_⟩
      · cases makes_one hr (h t (by simp))
      · cases a with
        | nil => cases h; cases makes_one hr h2; rfl
        | cons c a => cases h; obtain ⟨v, hv⟩ := h1 t (by simp); cases makes_one hr hv
    | ok v =>
      dsimp only
      obtain ⟨r', s', e', h1, h2, h3⟩ := names_run w k i names n { (pop s i (names.map .str)) with heap := (pop s i (names.map .str)).heap.set k "[]" (.dct (dictP t v d)) } (dictP t v d) (by simp at hn; omega) (by simp [pop]) (by simp [Heap.set])
      refine ⟨r', s', e', fun j a hj => ?_, fun mk h => ?_, fun a u b y h g1 h2' => ?_⟩
      · rw [h1 j a hj]; simp [Heap.set, hj]
      · obtain ⟨a1, d', a2, a3⟩ := h2 mk fun u hu => h u (by simp [hu])
        refine ⟨a1, d', a2, fun u => ?_⟩
        have hv : v = mk t := by cases makes_one hr (h t (by simp)); rfl
        rw [a3 u, dictP_get, hv]
        by_cases c1 : u ∈ names <;> by_cases c2 : u = t <;> simp [c1, c2]
      · cases a with
        | nil => cases h; cases makes_one hr h2'
        | cons c a => cases h; exact h3 a u b y rfl (fun x hx => g1 x (by simp [hx])) h2'
  | _, 0, _, _, hn, _, _ => absurd hn (by omega)
theorem split_len (c : Nat) : ∀ t : T, (splitAt c t).length ≤ t.length + 1
  | [] => by simp [splitAt]
  | a :: t => by
    have := split_len c t
    unfold splitAt; split
    · simp; omega
    · split <;> simp_all <;> omega
theorem formatters_run (w : CpW) (n : Nat) (s : St) (keys : T) (h1 : w.has (cs "formatters") = true) (h2 : w.opt (cs "formatters") (cs "keys") = some keys) : Lf.createFormatters (Wcp w) n (.name "cp") s =
    if keys = [] then (.ok (.obj s.top), { s with heap := s.heap.set s.top "[]" (.dct []), top := s.top + 1 }) else
      match forX (Wcp w) (fun _ form => Lf.oneFormatter (Wcp w) (.name "cp") (.obj s.top) form) (.it (s.top + 1)) n () (begun { s with heap := s.heap.set s.top "[]" (.dct []), top := s.top + 1 } (((splitAt 44 keys).map strip).map .str)) with
      | (.ok _, s') => (.ok (.obj s.top), s')
      | (.error e, s') => (.error e, s') := by
  unfold Lf.createFormatters Lf.splitKeys Lf.idx
  cases keys with
  | nil => vrun [h1, h2, List.length_nil, Int.natCast_zero]
  | cons x keys =>
    have ne : ((((x :: keys : T)).length : Int) = 0) = False := by simp; omega
    unfold over
    vrun [h1, h2, ne, strs_map, show cs "," = [44] from rfl, openIt_run]
    split <;> split <;> simp_all
theorem formattersReal_proven : FormattersReal := by
  intro w n s fu
  dsimp only
  cases h1 : w.has (cs "formatters") with
  | false => unfold Lf.createFormatters Lf.splitKeys Lf.idx; vrun [h1]
  | true =>
  cases h2 : w.opt (cs "formatters") (cs "keys") with
  | none => unfold Lf.createFormatters Lf.splitKeys Lf.idx; vrun [h1, h2]
  | some keys =>
    rw [formatters_run w n s keys h1 h2]
    have old : ∀ j < s.top, ∀ a, (s.heap.set s.top "[]" (.dct [])) j a = s.heap j a := fun j hj a => by simp [Heap.set, Nat.ne_of_lt hj]
    by_cases hk : keys = []
    · subst hk
      rw [if_pos rfl]
      refine ⟨old, by simp, by simp, fun keys' _ h => ?_⟩
      cases h
      rw [if_pos rfl]
      exact ⟨fun mk _ => ⟨s.top, [], rfl, Nat.le_refl _, by simp [Heap.set], fun t => rfl⟩, fun a t b e h => by simp at h⟩
    · rw [if_neg hk]
      obtain ⟨r, s', e, g1, g2, g3⟩ := names_run w s.top (s.top + 1) ((splitAt 44 keys).map strip) n (begun { s with heap := s.heap.set s.top "[]" (.dct []), top := s.top + 1 } (((splitAt 44 keys).map strip).map .str)) [] (by rw [List.length_map]; exact Nat.lt_of_le_of_lt (split_len 44 keys) (fu keys h2)) (by simp [begun]) (by simp [begun, Heap.set])
      rw [e]
      have fr : ∀ j < s.top, ∀ a, s'.heap j a = s.heap j a := fun j hj a => by rw [g1 j a (Nat.ne_of_lt hj)]; exact old j hj a
      refine ⟨by cases r <;> exact fr, by simp, by simp, fun keys' _ h => ?_⟩
      cases h
      rw [if_neg hk]
      refine ⟨fun mk h => ?_, fun a t b e h a1 a2 => ?_⟩
      · obtain ⟨rfl, d, a1, a2⟩ := g2 mk h
        exact ⟨s.top, d, rfl, Nat.le_refl _, a1, a2⟩
      · rw [g3 a t b e h a1 a2]
end PyLean.TextLibs.Rt
