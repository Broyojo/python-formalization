import PyLean.TextLibs.Lc.Spec

/-! The names of locales in Lib/locale.py, with a statement for each function as in Spec.lean, and what `normalize` does not depend on. -/

namespace PyLean.TextLibs.Lc

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Tb
open PyLean.TextLibs.Wv (lift lift_iff)

section
variable {U V α β : Type} (W : World U V)

/-- What is before the first dot, a dot, and the encoding: `encodings.normalize_encoding` of it, then its alias, for small letters, if there is one, then the name in `locale_encoding_alias` of that in
small letters, or of that without `-` and `_`, if there is one. -/
def ReplSteps (a : T × T) (s : U) (R : Res U T) : Prop := Then (W.normEnc a.2 s) R fun e s => ∀ x y, (∀ z, W.encAlias (W.lower e) = some z → x = z) → (W.encAlias (W.lower e) = none → x = e) →
  (∀ z, W.locEnc (W.lower x) = some z → y = z) → (W.locEnc (W.lower x) = none → ∀ z, W.locEnc (squeeze (W.lower x)) = some z → y = z) →
  (W.locEnc (W.lower x) = none → W.locEnc (squeeze (W.lower x)) = none → y = x) → Ret R (a.1.takeWhile (· ≠ 46) ++ cs "." ++ y) s
theorem replace_only : Only (ReplSteps W) fun a => replaceEncoding W a.1 a.2 := by
  intro ⟨c, e⟩ s R; rw [then_run]; unfold ReplSteps replaceEncoding; st []; nx; rename_i e s
  constructor
  · intro h; refine h ((W.encAlias (W.lower e)).getD e) _ ?_ ?_ ?_ ?_ ?_
    · intro z hz; rw [hz]; rfl
    · intro hz; rw [hz]; rfl
    · intro z hz; rw [hz]
    · intro h1 z hz; rw [h1, hz]; rfl
    · intro h1 h2; rw [h1, h2]; rfl
  · intro h x y h1 h2 h3 h4 h5
    have hx : x = (W.encAlias (W.lower e)).getD e := by cases h' : W.encAlias (W.lower e) with
      | none => exact h2 h'
      | some z => exact h1 z h'
    subst hx
    have hy : y = match W.locEnc (W.lower ((W.encAlias (W.lower e)).getD e)) with
        | some x => x
        | none => (W.locEnc (squeeze (W.lower ((W.encAlias (W.lower e)).getD e)))).getD ((W.encAlias (W.lower e)).getD e) := by
      cases h' : W.locEnc (W.lower ((W.encAlias (W.lower e)).getD e)) with
      | some z => exact h3 z h'
      | none => cases h'' : W.locEnc (squeeze (W.lower ((W.encAlias (W.lower e)).getD e))) with
        | some z => exact h4 h' z h''
        | none => exact h5 h' h''
    rw [hy]; exact h
/-- `@modifier` behind the code. For `euro`: `.ISO8859-15@euro` behind a code without a dot; a code whose encoding is `UTF-8` as it is; `ISO8859-1` becomes `ISO8859-15` first. -/
def AppendSteps (a : T × T) (s : U) (R : Res U T) : Prop := let (code, m) := a
  if m = cs "euro" then
    if 46 ∉ code then Ret R (code ++ cs ".ISO8859-15@euro") s else ∀ l e, code = l ++ 46 :: e → 46 ∉ l →
      if e = cs "UTF-8" then Ret R code s else
      if e = cs "ISO8859-1" then Then (replaceEncoding W code (cs "ISO8859-15") s) R fun c s => Ret R (c ++ cs "@euro") s else Ret R (code ++ cs "@euro") s
  else Ret R (code ++ cs "@" ++ m) s
theorem append_only : Only (AppendSteps W) fun a => appendModifier W a.1 a.2 := by
  intro ⟨code, m⟩ s R; rw [then_run]; unfold AppendSteps appendModifier; dsimp only
  by_cases hm : m = cs "euro"
  · subst hm; simp only [if_true]
    cases h : cut 46 code with
    | none => have := cut_none.1 h; simp only [this, not_false_iff, if_true]; exact (then_pure _ _ _ _).symm
    | some x =>
      obtain ⟨l, e⟩ := x
      have h1 := cut_some.1 h
      have hd : ¬46 ∉ code := by rw [h1.1]; simp
      have eu : cs "@" ++ cs "euro" = cs "@euro" := by decide
      rw [if_neg hd]
      have : ∀ P : T → Prop, (∀ l e, code = l ++ 46 :: e → 46 ∉ l → P e) ↔ P e := fun P => ⟨fun h' => h' l e h1.1 h1.2, fun hp l' e' a b => by
        have := h.symm.trans (cut_some.2 ⟨a, b⟩); cases this; exact hp⟩
      rw [this]; dsimp only
      by_cases h8 : e = cs "UTF-8"
      · simp only [h8, if_true]; exact (then_pure _ _ _ _).symm
      · by_cases h1 : e = cs "ISO8859-1"
        · simp only [if_neg h8, if_pos h1]; st [List.append_assoc, eu]
        · simp only [if_neg h8, if_neg h1]; st [List.append_assoc, eu]
  · simp only [if_neg hm]; exact (then_pure _ _ _ _).symm

/-- The name in small letters, with `.` for `:`, is taken apart: the modifier is behind the first `@`, the encoding between the first and the second dot of the rest. -/
def PartsSpec (f : T → T × T × T) : Prop := ∀ (name lang enc rest m : T) (hasE hasR hasM : Bool), 46 ∉ lang → 46 ∉ enc → 64 ∉ lang → 64 ∉ enc → 64 ∉ rest → (hasE = false → enc = [] ∧ hasR = false) → (hasM = false → m = []) →
  (W.lower name).map (fun c => if c = 58 then 46 else c) = lang ++ (if hasE = true then 46 :: enc else []) ++ (if hasR = true then 46 :: rest else []) ++ (if hasM = true then 64 :: m else []) → f name = (lang, enc, m)
theorem tw_free : ∀ e : T, 46 ∉ e → e.takeWhile (· ≠ 46) = e
  | [], _ => rfl
  | x :: e, h => by
    have hx : x ≠ 46 := fun h' => h (by simp [h'])
    rw [List.takeWhile_cons_of_pos (by simpa using hx), tw_free e fun h' => h (by simp [h'])]
theorem dotted_ok (lang enc rest : T) (hasE hasR : Bool) (h1 : 46 ∉ lang) (h2 : 46 ∉ enc) (h3 : hasE = false → enc = [] ∧ hasR = false) :
    dotted (lang ++ (if hasE = true then 46 :: enc else []) ++ (if hasR = true then 46 :: rest else [])) = (lang, enc) := by
  have tw : ∀ r : T, (enc ++ 46 :: r).takeWhile (· ≠ 46) = enc := fun r => by
    have := (cut_some (b := r)).2 ⟨rfl, h2⟩; unfold cut at this; rw [if_pos (by simp)] at this; exact congrArg Prod.fst (Option.some.inj this)
  cases hasE with
  | false => obtain ⟨rfl, rfl⟩ := h3 rfl; simp only [Bool.false_eq_true, if_false, List.append_nil]; unfold dotted; rw [cut_none.2 h1]
  | true =>
    simp only [if_true, List.append_assoc, List.cons_append]; unfold dotted; rw [cut_some.2 ⟨rfl, h1⟩]; dsimp only
    cases hasR with
    | true => simp only [if_true]; rw [tw]
    | false =>
      simp only [Bool.false_eq_true, if_false, List.append_nil]
      rw [tw_free enc h2]
theorem parts_proven : PartsSpec W (parts W) := by
  intro name lang enc rest m hasE hasR hasM h1 h2 h3 h4 h5 h6 h7 h
  unfold parts; simp only [h]
  have na : 64 ∉ lang ++ (if hasE = true then 46 :: enc else []) ++ (if hasR = true then 46 :: rest else []) := by cases hasE <;> cases hasR <;> simp [h3, h4, h5]
  cases hasM with
  | false =>
    obtain rfl := h7 rfl
    simp only [Bool.false_eq_true, if_false, List.append_nil]; rw [cut_none.2 na]; simp only [Option.getD_none]; rw [dotted_ok lang enc rest hasE hasR h1 h2 h6]
  | true =>
    simp only [if_true]; rw [cut_some.2 ⟨rfl, na⟩]; simp only [Option.getD_some]; rw [dotted_ok lang enc rest hasE hasR h1 h2 h6]

/-- The tables are asked for: `language.encoding@modifier`, where the encoding has no `-` and `_`; with a modifier, the same without it, whose outcome gets the modifier, unless it has another one; with an
encoding, `language@modifier`, whose outcome gets the encoding, before its own modifier; and with both, the language alone, whose outcome gets both, unless it has another modifier. The first hit counts.
Without one, it is the name itself. -/
def NormSteps (name : T) (s : U) (R : Res U T) : Prop := ∀ lang enc m, parts W name = (lang, enc, m) →
  let end4 : Prop := if enc = [] ∨ m = [] then Ret R name s else match W.alias lang with
    | none => Ret R name s
    | some c => match cut 64 c with
      | none => Then (replaceEncoding W c enc s) R fun c s => R = appendModifier W c m s
      | some (l, d) => if W.lower d = m then Then (replaceEncoding W l enc s) R fun l s => Ret R (l ++ cs "@" ++ d) s else Ret R name s
  let end3 : Prop := if enc = [] then Ret R name s else match W.alias (withMod lang m) with
    | none => end4
    | some c => match cut 64 c with
      | none => R = replaceEncoding W c enc s
      | some (l, d) => Then (replaceEncoding W l enc s) R fun l s => Ret R (l ++ cs "@" ++ d) s
  match W.alias (withMod (langEnc lang enc) m) with
  | some c => Ret R c s
  | none => if m = [] then end3 else match W.alias (langEnc lang enc) with
    | none => end3
    | some c => match cut 64 c with
      | none => R = appendModifier W c m s
      | some (_, d) => if W.lower d = m then Ret R c s else end3
theorem tryLang_iff (name lang enc m : T) (s : U) (R : Res U T) : R = tryLang W name lang enc m s ↔ if enc = [] then Ret R name s else match W.alias (withMod lang m) with
    | none => if enc = [] ∨ m = [] then Ret R name s else match W.alias lang with
      | none => Ret R name s
      | some c => match cut 64 c with
        | none => Then (replaceEncoding W c enc s) R fun c s => R = appendModifier W c m s
        | some (l, d) => if W.lower d = m then Then (replaceEncoding W l enc s) R fun l s => Ret R (l ++ cs "@" ++ d) s else Ret R name s
    | some c => match cut 64 c with
      | none => R = replaceEncoding W c enc s
      | some (l, d) => Then (replaceEncoding W l enc s) R fun l s => Ret R (l ++ cs "@" ++ d) s := by
  unfold tryLang
  by_cases he : enc = []
  · rw [if_pos he, if_pos he]; exact Iff.rfl
  · rw [if_neg he, if_neg he]
    cases W.alias (withMod lang m) with
    | some c => dsimp only; cases cut 64 c with
      | none => exact Iff.rfl
      | some x => rw [then_run]; st []
    | none =>
      dsimp only
      by_cases hm : m = []
      · rw [if_pos hm, if_pos (.inr hm)]; exact Iff.rfl
      · rw [if_neg hm, if_neg (not_or.2 ⟨he, hm⟩)]
        cases W.alias lang with
        | none => exact Iff.rfl
        | some c => dsimp only; cases cut 64 c with
          | none => dsimp only; rw [then_run]; rw [then_bind]; nx; exact then_run.symm
          | some x => dsimp only; split
                      · rw [then_run]; st []
                      · exact Iff.rfl
theorem normalize_only : Only (NormSteps W) (normalize W) := by
  intro name s R
  rcases hp : parts W name with ⟨lang, enc, m⟩
  have : NormSteps W name s R ↔ _ := ⟨fun h => h lang enc m hp, fun h lang enc m e => by cases hp.symm.trans e; exact h⟩
  rw [this]; unfold normalize; rw [hp]; dsimp only; rw [← tryLang_iff]
  cases W.alias (withMod (langEnc lang enc) m) with
  | some c => exact Iff.rfl
  | none =>
    dsimp only
    by_cases hm : m = []
    · rw [if_pos hm, if_pos hm]
    · rw [if_neg hm, if_neg hm]
      cases W.alias (langEnc lang enc) with
      | none => exact Iff.rfl
      | some c => dsimp only; cases cut 64 c with
        | none => exact Iff.rfl
        | some x => dsimp only; split <;> exact Iff.rfl
/-- Two names that differ only in capital letters and in `:` for `.` have the same outcome, or each its own name; and a name whose value in the table has itself as value gives that value, as does the value. -/
def NormLaw : Prop := ∀ (U V : Type) (W : World U V), (∀ (a b : T) (s : U), (W.lower a).map (fun c => if c = 58 then 46 else c) = (W.lower b).map (fun c => if c = 58 then 46 else c) →
    normalize W a s = normalize W b s ∨ ∃ s', normalize W a s = (.ok a, s') ∧ normalize W b s = (.ok b, s')) ∧
  ∀ (a c : T) (s : U), let key (x : T) := withMod (langEnc (parts W x).1 (parts W x).2.1) (parts W x).2.2
    W.alias (key a) = some c → W.alias (key c) = some c → normalize W a s = (.ok c, s) ∧ normalize W c s = (.ok c, s)
theorem tryLang_name (a b lang enc m : T) (s : U) : tryLang W a lang enc m s = tryLang W b lang enc m s ∨ ∃ s', tryLang W a lang enc m s = (.ok a, s') ∧ tryLang W b lang enc m s = (.ok b, s') := by
  unfold tryLang
  by_cases he : enc = []
  · simp only [if_pos he]; exact .inr ⟨s, rfl, rfl⟩
  · simp only [if_neg he]
    cases W.alias (withMod lang m) with
    | some c => exact .inl rfl
    | none =>
      dsimp only
      by_cases hm : m = []
      · simp only [if_pos hm]; exact .inr ⟨s, rfl, rfl⟩
      · simp only [if_neg hm]
        cases W.alias lang with
        | none => exact .inr ⟨s, rfl, rfl⟩
        | some c => dsimp only; cases cut 64 c with
          | none => exact .inl rfl
          | some x => dsimp only; by_cases h : W.lower x.2 = m
                      · simp only [if_pos h, true_or]
                      · simp only [if_neg h]; exact .inr ⟨s, rfl, rfl⟩
theorem norm_law : NormLaw := by
  intro U V W
  refine ⟨fun a b s h => ?_, fun a c s h1 h2 => ⟨by unfold normalize; simp only [h1]; rfl, by unfold normalize; simp only [h2]; rfl⟩⟩
  have hp : parts W a = parts W b := by unfold parts; rw [h]
  unfold normalize; rw [hp]; generalize parts W b = p; obtain ⟨lang, enc, m⟩ := p; dsimp only
  cases W.alias (withMod (langEnc lang enc) m) with
  | some c => exact .inl rfl
  | none =>
    dsimp only
    by_cases hm : m = []
    · simp only [if_pos hm]; exact tryLang_name W a b _ _ _ s
    · simp only [if_neg hm]
      cases W.alias (langEnc lang enc) with
      | none => exact tryLang_name W a b _ _ _ s
      | some c => dsimp only; cases cut 64 c with
        | none => exact .inl rfl
        | some x => dsimp only; by_cases h : W.lower x.2 = m
                    · simp only [if_pos h, true_or]
                    · simp only [if_neg h]; exact tryLang_name W a b _ _ _ s

/-- `normalize`; then the modifier is behind the first `@`. Without a dot: `@euro` has the encoding ISO8859-15, `C` gives (None, None), `UTF-8` (None, 'UTF-8'), anything else ValueError with the name as
it was given. With a dot: the language with the modifier, if that is not empty, and the encoding, up to a second dot. -/
def ParseSteps (name : T) (s : U) (R : Res U Pair) : Prop := Then (normalize W name s) R fun code s => ∀ c m, (cut 64 code).getD (code, []) = (c, m) →
  if 46 ∈ c then Ret R (some (withMod (dotted c).1 m), some (dotted c).2) s else if m = cs "euro" then Ret R (some (c ++ cs "@euro"), some (cs "ISO8859-15")) s else
  if c = cs "C" then Ret R (none, none) s else if c = cs "UTF-8" then Ret R (none, some (cs "UTF-8")) s else Err R (.valueError ("unknown locale: " ++ String.ofList (name.map Char.ofNat))) s
theorem parse_only : Only (ParseSteps W) (parse W) := by
  intro name s R; rw [then_run]; unfold ParseSteps parse; rw [then_bind]; nx; rename_i code s
  generalize (cut 64 code).getD (code, []) = x; obtain ⟨c, m⟩ := x
  have : ∀ P : T → T → Prop, (∀ c' m', (c, m) = (c', m') → P c' m') ↔ P c m := fun P => ⟨fun h => h c m rfl, fun h c' m' e => by cases e; exact h⟩
  rw [this]; dsimp only
  by_cases hd : 46 ∈ c
  · rw [if_pos hd, if_neg (fun h => h.2 hd), if_pos hd]; exact (then_pure _ _ _ _).symm
  · rw [if_neg hd]
    by_cases hm : m = cs "euro"
    · rw [if_pos hm, if_pos ⟨hm, hd⟩]; exact (then_pure _ _ _ _).symm
    · have hn : ¬(m = cs "euro" ∧ 46 ∉ c) := fun h => hm h.1
      rw [if_neg hm, if_neg hn, if_neg hd]; st []
/-- A pair, in which None as the language is `C`: without an encoding the language as it is, whatever it is; else both must be texts, and the encoding goes before the first `@`, which goes if nothing is behind
it. A text of two characters is such a pair. Everything else is TypeError. -/
def BuildSpec (f : Loc → Py Item) : Prop := f .none = .error buildErr ∧ f .other = .error buildErr ∧ (∀ l, l.length ≠ 2 → f (.seq l) = .error buildErr) ∧ (∀ t, t.length ≠ 2 → f (.str t) = .error buildErr) ∧
  (∀ a b, f (.str [a, b]) = f (.seq [.str [a], .str [b]])) ∧ (∀ x, f (.seq [.none, x]) = f (.seq [.str (cs "C"), x])) ∧ (∀ x, x ≠ .none → f (.seq [x, .none]) = .ok x) ∧
  (∀ c e, f (.seq [.other c, .str e]) = .error buildErr) ∧ (∀ x c, f (.seq [x, .other c]) = .error buildErr) ∧
  (∀ l e, 64 ∉ l → f (.seq [.str l, .str e]) = .ok (.str (l ++ cs "." ++ e))) ∧ ∀ l m e, 64 ∉ l → f (.seq [.str (l ++ 64 :: m), .str e]) = .ok (.str (l ++ cs "." ++ e ++ if m = [] then [] else cs "@" ++ m))
theorem build_str (l e : T) : build (.seq [.str l, .str e]) = match cut 64 l with
    | some (l, m) => .ok (.str (withMod (l ++ cs "." ++ e) m))
    | none => .ok (.str (l ++ cs "." ++ e)) := by
  simp only [build, if_neg (show ¬(Item.str l = Item.none) by simp)]; cases cut 64 l <;> rfl
theorem build_proven : BuildSpec build := by
  refine ⟨rfl, rfl, fun l h => ?_, fun t h => ?_, fun a b => ?_, fun x => ?_, fun x h => ?_, fun c e => ?_, fun x c => ?_, fun l e h => ?_, fun l m e h => ?_⟩
  · match l, h with
    | [], _ => rfl
    | [_], _ => rfl
    | [_, _], h => exact absurd rfl h
    | _ :: _ :: _ :: _, _ => rfl
  · match t, h with
    | [], _ => rfl
    | [_], _ => rfl
    | [_, _], h => exact absurd rfl h
    | _ :: _ :: _ :: _, _ => rfl
  · by_cases ha : a = 64
    · subst ha; rw [build_str, show cut 64 [64] = some ([], []) from rfl]; rfl
    · rw [build_str, cut_none.2 (by simpa using Ne.symm ha)]; simp only [build, if_neg ha]
  · simp [build]
  · simp [build, h]
  · rfl
  · unfold build; rfl
  · rw [build_str, cut_none.2 h]
  · rw [build_str, cut_some.2 ⟨rfl, h⟩]; simp only [withMod]; by_cases hm : m = [] <;> simp [hm]

/-- The variables are asked for in order until one has a text that is not empty; `C` if none has; of LANGUAGE what is before the first `:` -/
def EnvThen (R : Res U β) (k : T → U → Prop) : List T → U → Prop
  | [], s => k (cs "C") s
  | v :: r, s => Then (W.env v s) R fun x s => if x = none ∨ x = some [] then EnvThen R k r s else ∀ t, x = some t → k (if v = cs "LANGUAGE" then t.takeWhile (· ≠ 58) else t) s
theorem env_iff (R : Res U β) (k : T → U → Prop) : ∀ l s, Then (findEnv W l s) R k ↔ EnvThen W R k l s
  | [], s => then_pure _ _ _ _
  | v :: r, s => by
    unfold findEnv EnvThen; rw [then_bind]; nx; rename_i x s
    match x with
    | none => simp only [true_or, if_true]; exact env_iff R k r s
    | some [] => simp only [or_true, if_true]; exact env_iff R k r s
    | some (c :: t) => rw [if_neg (by simp)]; dsimp only; rw [then_pure]; exact ⟨fun h t e => by cases e; exact h, fun h => h _ rfl⟩
/-- The pair of the system if there is one; if there is none (ImportError, AttributeError), the variables and `_parse_localename` -/
def DefaultSteps (vars : List T) (s : U) (R : Res U Pair) : Prop := (∀ p s', W.sysDefault s = (.ok p, s') → Ret R p s') ∧
  ∀ e s', W.sysDefault s = (.error e, s') → if W.isMissing e = true then EnvThen W R (fun t s => R = parse W t s) vars s' else Err R e s'
theorem default_only : Only (DefaultSteps W) (getdefault_ W) := by
  intro vars s R
  have fin : ∀ s', R = (do parse W (← findEnv W vars) : M U Pair) s' ↔ EnvThen W R (fun t s => R = parse W t s) vars s' := fun s' => by
    rw [then_run, then_bind, ← env_iff]; exact then_congr fun _ _ => then_run.symm
  unfold DefaultSteps getdefault_
  rcases h : W.sysDefault s with ⟨e | p, s1⟩
  · have h1 : (do return some (← W.sysDefault) : M U (Option Pair)) s = (.error e, s1) := by rw [bind_run, h]
    rw [bind_run]; unfold tryX; rw [h1]; dsimp only
    refine ⟨fun h' => ?_, fun h' => ⟨fun p s' e' => (by cases e'), fun e' s' e2 => ?_⟩⟩
    · have := h'.2 e s1 rfl
      by_cases hm : W.isMissing e = true
      · rw [if_pos hm] at this ⊢; exact (fin s1).2 this
      · rw [if_neg hm] at this ⊢; exact this
    · cases e2
      by_cases hm : W.isMissing e = true
      · rw [if_pos hm] at h' ⊢; exact (fin s1).1 h'
      · rw [if_neg hm] at h' ⊢; exact h'
  · have h1 : (do return some (← W.sysDefault) : M U (Option Pair)) s = (.ok (some p), s1) := by rw [bind_run, h]; rfl
    rw [bind_run]; unfold tryX; rw [h1]; dsimp only
    exact ⟨fun h' => h'.1 p s1 rfl, fun h' => ⟨fun p' s' e' => by cases e'; exact h', fun e' s' e2 => by cases e2⟩⟩
/-- `_setlocale(category)`; TypeError for LC_ALL if the text has a `;`; else `_parse_localename` of it -/
def GetlocaleSteps (c : Int) (s : U) (R : Res U Pair) : Prop := Then (W.setl c .none s) R fun t s => if c = W.all ∧ 59 ∈ t then Err R (.typeError "category LC_ALL is not supported") s else R = parse W t s
theorem getlocale_only : Only (GetlocaleSteps W) (getlocale W) := by
  intro c s R; rw [then_run]; unfold GetlocaleSteps getlocale; rw [then_bind]; nx
  split
  · rw [then_bind, then_raise]; exact Iff.rfl
  · exact then_run
/-- None, a text, or an empty sequence -/
def Loc.plain : Loc → Bool
  | .none => true
  | .str _ => true
  | .seq [] => true
  | _ => false
/-- None, a text and an empty sequence go to `_setlocale` as they are; of every other argument `_build_localename` is made, and `normalize` of that; AttributeError if that is no text. -/
def SetlocaleSteps (a : Int × Loc) (s : U) (R : Res U T) : Prop := if a.2.plain = true then R = W.setl a.1 a.2 s else
  Give (build a.2) s R fun x => (∀ t, x = .str t → Then (normalize W t s) R fun t s => R = W.setl a.1 (.str t) s) ∧ ∀ c, x = .other c → Err R (.named "AttributeError" ("'" ++ c ++ "' object has no attribute 'lower'")) s
theorem build_not_none (l : Loc) : build l ≠ .ok .none := by
  have two : ∀ a b, build (.seq [a, b]) ≠ .ok .none := by
    intro a b h
    cases b with
    | none => cases a <;> simp [build] at h
    | str e => cases a with
      | none => rw [build_proven.2.2.2.2.2.1, build_str] at h; split at h <;> simp at h
      | str l => rw [build_str] at h; split at h <;> simp at h
      | other c => cases h
    | other c => cases a <;> cases h
  match l with
  | .none | .other | .seq [] | .seq [_] | .seq (_ :: _ :: _ :: _) | .str [] | .str [_] | .str (_ :: _ :: _ :: _) => intro h; cases h
  | .str [a, b] => rw [build_proven.2.2.2.2.1]; exact two _ _
  | .seq [a, b] => exact two a b
theorem plain_ite (l : Loc) (h : l.plain = true) (A B : Prop) : (if l.plain = true then A else B) ↔ A := by rw [if_pos h]
theorem setlocale_only : Only (SetlocaleSteps W) fun a => setlocale W a.1 a.2 := by
  intro ⟨c, l⟩ s R; rw [then_run]; unfold SetlocaleSteps setlocale; dsimp only
  have main : ∀ l, toName W l = (do match ← lift (build l) with
        | .str t => return .str (← normalize W t)
        | .none => raise .modelFuel
        | .other c => raise (.named "AttributeError" s!"'{c}' object has no attribute 'lower'") : M U Loc) → ((Give (build l) s R fun x => (∀ t, x = .str t → Then (normalize W t s) R fun t s => R = W.setl c (.str t) s) ∧
        ∀ c, x = .other c → Err R (.named "AttributeError" ("'" ++ c ++ "' object has no attribute 'lower'")) s) ↔ Then ((do W.setl c (← toName W l) : M U T) s) R fun a s => R = (.ok a, s)) := by
    intro l h
    rw [h]; st []
    have hn := build_not_none l
    unfold Give
    refine and_congr Iff.rfl (forall_congr' fun x => ⟨fun h hx => ?_, fun h hx => ?_⟩)
    · have := h hx
      cases x with
      | none => exact absurd hx hn
      | str t => dsimp only; st []; exact (then_congr fun _ _ => then_run).1 (this.1 t rfl)
      | other c => dsimp only; rw [then_raise]; exact this.2 c rfl
    · have := h hx
      cases x with
      | none => exact absurd hx hn
      | str t => refine ⟨fun t' e => ?_, fun c e => by cases e⟩; cases e; dsimp only at this; rw [then_bind] at this; refine (then_congr fun _ _ => ?_).1 this; rw [then_pure]; exact then_run.symm
      | other c => refine ⟨fun t' e => (by cases e), fun c' e => ?_⟩; cases e; dsimp only at this; rw [then_raise] at this; exact this
  match l with
  | .none => exact (plain_ite .none rfl _ _).trans then_run
  | .str t => exact (plain_ite (.str t) rfl _ _).trans then_run
  | .seq [] => exact (plain_ite (.seq []) rfl _ _).trans then_run
  | .seq (x :: l) => rw [if_neg (by simp [Loc.plain])]; exact main _ rfl
  | .other => rw [if_neg (by simp [Loc.plain])]; exact main _ rfl
end
end PyLean.TextLibs.Lc
