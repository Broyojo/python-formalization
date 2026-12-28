import PyLean.CoreLibs.ValMod.Robots7
import PyLean.CoreLibs.ValMod.Web2Laws

/-! Statements about urllib.robotparser on actual values, and wrong functions -/

namespace PyLean.CoreLibs.ValMod.Web

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.NetMod
open PyLean.CoreLibs.Cli (raise cs bind_run pure_run raise_run)

/-- The text of a result, and nothing for another -/
def txtO : Except V V → Option T | .ok (.str t) => some t | _ => none

/-! ### The normal form of a path -/

/-- `normalize(t)`: the text is read as bytes (an escape is its byte, any other character its UTF-8 bytes), and every byte is written in one way. -/
def NormLaw (f : V → M1) : Prop := ∀ t s, Esc t → f (.str t) s = (.ok (.str (pctWrite (pctRead [] t))), s)
def Norm2Law (S Q : T) (f : V → M1) : Prop := ∀ t, Esc t → ∃ r, Normal S Q t r ∧ ∀ s, f (.str t) s = (.ok (.str r), s)
def TransLaw (f : Nat → V → M1) : Prop := ∀ p, ∃ e, Expr p e ∧ ∀ n, p.length + 1 ≤ n → Gives (f n (.str p)) (.str e)
/-- The three texts; what is written is read as the same bytes and the same separators, so equal bytes have equal texts and the normal form of a normal form is itself; and `translate_pattern` -/
def RobotNorms : Prop :=
  NormLaw (rpNormalize Wnm) ∧ Norm2Law [] (cs "=&") (rpNormalizeUri Wnu) ∧ Norm2Law (cs "*$") (cs "=&*$") (rpNormalizePattern Wnu) ∧
  (∀ S, S = [] ∨ S = cs "=&" ∨ S = cs "*$" ∨ S = cs "=&*$" → ∀ t, Esc t → pctRead S (pctWrite (pctRead S t)) = pctRead S t) ∧
  TransLaw (rpTranslate Wtr)
theorem units_of {S t : T} (hS : 37 ∉ S) (h : Esc t) : pctUnits (pctRead S t) S := rd_ok S hS _ t (Nat.le_refl _) h
theorem robotNorms_proven : RobotNorms := by
  refine ⟨fun t s h => normalize_v s h, fun t h => uri_v h, fun t h => pattern_v h, ?_, trans_v⟩
  rintro S hS t h
  have : Seps S := by rcases hS with rfl | rfl | rfl | rfl; exacts [seps0, seps1, seps2, seps3]
  have h37 : 37 ∉ S := fun h => (this 37 h).2.2.1 rfl
  exact rd_wr S this _ (units_of h37 h)

def onS (g : T → T) (v : V) : M1 := match v with | .str t => pure (.str (g t)) | _ => unmodelled
theorem norm_no (g : T → T) (t : String) (he : Esc (cs t)) (h : g (cs t) ≠ pctWrite (pctRead [] (cs t))) : ¬NormLaw (onS g) := by
  intro hl
  have := congrArg (fun r => txtO r.1) (hl (cs t) ⟨[], []⟩ he)
  exact h (Option.some.inj this)
theorem esc_ascii (t : T) (h : ∀ c ∈ t, c < 128) : Esc t := fun c hc => ⟨by have := h c hc; unfold UnicodeObj.maxUnicode; omega, fun h2 => by
  have := h c hc; simp only [UnicodeObj.isSurrogate, Bool.and_eq_true, decide_eq_true_eq] at h2; omega⟩
/-- The text as it is; without reading the escapes, so that `%` is quoted; `/` quoted too; an escape that is there stays as it is -/
theorem norm_w1 : ¬NormLaw (onS id) := norm_no _ "/a%2f" (esc_ascii _ (by decide)) (by decide)
theorem norm_w2 : ¬NormLaw (onS fun t => t.flatMap (TextLibs.Url.quoteSpec [47])) := norm_no _ "/%41" (esc_ascii _ (by decide)) (by decide)
theorem norm_w3 : ¬NormLaw (onS fun t => (pctRead [] t).flatMap fun y => match y with | .inl c => [c] | .inr b => TextLibs.Url.quoteSpec [] b) := norm_no _ "/a" (esc_ascii _ (by decide)) (by decide)
def keepEsc : T → T
  | 37 :: a :: b :: r => 37 :: a :: b :: keepEsc r
  | c :: r => TextLibs.Url.quoteSpec [47] c ++ keepEsc r
  | [] => []
theorem norm_w4 : ¬NormLaw (onS keepEsc) := norm_no _ "/%7ea" (esc_ascii _ (by decide)) (by decide)
theorem norm2_no {S Q : T} (g : T → T) (t : String) (r : T) (he : Esc (cs t)) (hr : Normal S Q (cs t) r) (h : g (cs t) ≠ r) : ¬Norm2Law S Q (onS g) := by
  intro hl
  obtain ⟨r', h1, h2⟩ := hl (cs t) he
  have := congrArg (fun r => txtO r.1) (h2 ⟨[], []⟩)
  exact h ((Option.some.inj this).trans (normal_unique h1 hr))
def sm (S : T) (t : T) : T := pctWrite (pctRead S t)
def two (S Q : T) (t : T) : T := if 63 ∈ t then sm S (t.takeWhile (· != 63)) ++ 63 :: sm Q ((t.dropWhile (· != 63)).drop 1) else sm S t
/-- `=` and `&` quoted in the query as in the path; an empty query dropped; `=` and `&` kept in the path too; split at the last `?` -/
theorem uri_w1 : ¬Norm2Law [] (cs "=&") (onS (two [] [])) := norm2_no _ "/a?b=c" (cs "/a?b=c") (esc_ascii _ (by decide)) (.inr ⟨cs "/a", cs "b=c", by decide, by decide, by decide⟩) (by decide)
theorem uri_w2 : ¬Norm2Law [] (cs "=&") (onS fun t => if t.getLast? = some 63 then two [] (cs "=&") t.dropLast else two [] (cs "=&") t) := norm2_no _ "/a?" (cs "/a?") (esc_ascii _ (by decide)) (.inr ⟨cs "/a", [], by decide, by decide, by decide⟩) (by decide)
theorem uri_w3 : ¬Norm2Law [] (cs "=&") (onS (two (cs "=&") (cs "=&"))) := norm2_no _ "/a=b" (cs "/a%3Db") (esc_ascii _ (by decide)) (.inl ⟨by decide, by decide⟩) (by decide)
theorem uri_w4 : ¬Norm2Law [] (cs "=&") (onS fun t => if 63 ∈ t then sm [] ((t.reverse.dropWhile (· != 63)).drop 1).reverse ++ 63 :: sm (cs "=&") (t.reverse.takeWhile (· != 63)).reverse else sm [] t) :=
  norm2_no _ "/a?b?c" (cs "/a?b%3Fc") (esc_ascii _ (by decide)) (.inr ⟨cs "/a", cs "b?c", by decide, by decide, by decide⟩) (by decide)
/-- The star quoted in the path; `$` quoted in the query; the end of a rule lost with an empty query -/
theorem pat_w1 : ¬Norm2Law (cs "*$") (cs "=&*$") (onS (two [] (cs "=&*$"))) := norm2_no _ "/a*" (cs "/a*") (esc_ascii _ (by decide)) (.inl ⟨by decide, by decide⟩) (by decide)
theorem pat_w2 : ¬Norm2Law (cs "*$") (cs "=&*$") (onS (two (cs "*$") (cs "=&"))) := norm2_no _ "/a?b$" (cs "/a?b$") (esc_ascii _ (by decide)) (.inr ⟨cs "/a", cs "b$", by decide, by decide, by decide⟩) (by decide)
theorem pat_w3 : ¬Norm2Law (cs "*$") (cs "=&*$") (onS fun t => if t.getLast? = some 63 then two (cs "*$") (cs "=&*$") t.dropLast else two (cs "*$") (cs "=&*$") t) :=
  norm2_no _ "/a?" (cs "/a?") (esc_ascii _ (by decide)) (.inr ⟨cs "/a", [], by decide, by decide, by decide⟩) (by decide)
theorem expr_unique {p e e' : T} (h : Expr p e) (h' : Expr p e') : e = e' := by
  have no : ∀ {a z : T} {m : List T}, 42 ∈ a ++ (m.flatMap fun x => 42 :: x) ++ 42 :: z := by intro a z m; simp
  rcases h with ⟨h1, rfl⟩ | ⟨a, z, m, h1, h2, h3, rfl, rfl⟩
  · rcases h' with ⟨_, rfl⟩ | ⟨a, z, m, _, _, _, rfl, _⟩
    · rfl
    · exact absurd no h1
  · rcases h' with ⟨h, _⟩ | ⟨a', z', m', h1', h2', h3', h4, rfl⟩
    · exact absurd no h
    · have e1 := star_parts a z m h1 h2 h3
      rw [h4, star_parts a' z' m' h1' h2' h3'] at e1
      obtain ⟨rfl, h5⟩ := Prod.mk.inj e1
      have h6 : m' = m ∧ z' = z := by have := List.append_inj' h5 rfl; exact ⟨this.1, by simpa using this.2⟩
      obtain ⟨rfl, rfl⟩ := h6; rfl
theorem trans_no (g : T → T) (p : String) (e : T) (he : Expr (cs p) e) (h : g (cs p) ≠ e) : ¬TransLaw fun _ => onS g := by
  intro hl
  obtain ⟨e', h1, h2⟩ := hl (cs p)
  obtain ⟨c, h3⟩ := h2 _ (Nat.le_refl _) ⟨[], []⟩
  exact h ((Option.some.inj (congrArg (fun r : Except V V × St => txtO r.1) h3)).trans (expr_unique h1 he))
def pieces (p : T) : List T := (splitStar p).1 :: (splitStar p).2
theorem ex_abc : Expr (cs "a.*b*c") (cs "a\\.(?>.*?b).*c") := .inr ⟨cs "a.", cs "c", [cs "b"], by decide, by decide, by decide, by decide, by decide⟩
/-- `.*` for every star, which is slow; the dot of a path as any character; the last piece found at its first place, so that `$` fails; the first piece anywhere -/
theorem trans_w1 : ¬TransLaw fun _ => onS fun p => TextLibs.Url.joinWith (cs ".*") ((pieces p).map escRe) := trans_no _ "a.*b*c" _ ex_abc (by decide)
theorem trans_w2 : ¬TransLaw fun _ => onS fun p => match pieces p with | a :: l => a ++ (l.dropLast.flatMap fun m => cs "(?>.*?" ++ m ++ cs ")") ++ cs ".*" ++ l.getLastD [] | [] => [] := trans_no _ "a.*b*c" _ ex_abc (by decide)
theorem trans_w3 : ¬TransLaw fun _ => onS fun p => match pieces p with | a :: l => escRe a ++ l.flatMap lazyRe | [] => [] := trans_no _ "a.*b*c" _ ex_abc (by decide)

/-! ### A rule -/

/-- `RuleLine(path, allowance)` on a path as `read` makes it: see `RuleInitLaw` for its three cases. The rule is then one that `can_fetch` is spoken of. -/
def RuleValues : Prop :=
  RuleInitLaw (fun t alw => ruleInit Wri (.name "self", .str t, .bool alw)) ∧ (∀ p t, Fits (squash p) t ↔ Fits p t) ∧ (∀ p x y, squash p ≠ x ++ 42 :: 42 :: y) ∧
  ∀ t b, Esc t →
    (36 ∉ t → ∃ r, NormP (squash t) r ∧ newRule t b = .ok (Rule.v ⟨r, false, b || t.isEmpty⟩)) ∧
    (∀ a w, t = a ++ 36 :: w → 36 ∉ a → (∀ c ∈ w, c = 36 ∨ c = 42) → ∃ r, NormP (squash a) r ∧ newRule t b = .ok (Rule.v ⟨r, true, b⟩)) ∧
    (∀ a w, t = a ++ 36 :: w → 36 ∉ a → (∃ c ∈ w, c ≠ 36 ∧ c ≠ 42) → newRule t b = .error (bad "ValueError" "$ not at the end of path"))
theorem ruleValues_proven : RuleValues := ⟨ruleInit_law, fun p t => squash_fits p t, squash_no, newRule_v⟩
def setRule (r : Rule) : M1 := fun s => (.ok .none, { s with attrs := [("path", .str r.path), ("fullmatch", .bool r.full), ("allowance", .bool r.allow), ("matcher", if 42 ∈ r.path then .name "matcher" else .none)] })
def pathIn (s : St) : List Nat := match look "path" s.attrs, look "allowance" s.attrs with | some (.str t), some (.bool b) => b.toNat :: t | _, _ => []
/-- A rule without `$` with another path or allowance -/
theorem rule_no (g : T → Bool → Rule) (t : String) (b : Bool) (r : T) (he : Esc (cs t)) (h36 : 36 ∉ cs t) (hr : NormP (squash (cs t)) r) (h : (g (cs t) b).allow.toNat :: (g (cs t) b).path ≠ (b || (cs t).isEmpty).toNat :: r) :
    ¬RuleInitLaw fun t b => setRule (g t b) := by
  intro hl
  obtain ⟨r', s', h1, h2, h3, _, h4, _⟩ := (hl (cs t) b ⟨[], []⟩ he).1 h36
  have h5 : s'.attrs = _ := (congrArg (fun r => r.2.attrs) h2).symm
  have h6 : pathIn s' = (b || (cs t).isEmpty).toNat :: r' := by unfold pathIn; rw [h3, h4]
  rw [normal_unique h1 hr] at h6
  apply h; rw [← h6]; unfold pathIn; rw [h5]; rfl
def patW (t : T) : T := two (cs "*$") (cs "=&*$") (squash t)
/-- `Disallow:` with nothing forbids all; two stars stay; the escapes stay as they are written -/
theorem rule_w1 : ¬RuleInitLaw fun t b => setRule ⟨patW t, false, b⟩ := rule_no (fun t b => ⟨patW t, false, b⟩) "" false [] (esc_ascii _ (by decide)) (by decide) (.inl ⟨by decide, by decide⟩) (by decide)
theorem rule_w2 : ¬RuleInitLaw fun t b => setRule ⟨two (cs "*$") (cs "=&*$") t, false, b || t.isEmpty⟩ :=
  rule_no (fun t b => ⟨two (cs "*$") (cs "=&*$") t, false, b || t.isEmpty⟩) "/a**" true (cs "/a*") (esc_ascii _ (by decide)) (by decide) (.inl ⟨by decide, by decide⟩) (by decide)
theorem rule_w3 : ¬RuleInitLaw fun t b => setRule ⟨squash t, false, b || t.isEmpty⟩ := rule_no (fun t b => ⟨squash t, false, b || t.isEmpty⟩) "/%7ea" true (cs "/~a") (esc_ascii _ (by decide)) (by decide) (.inl ⟨by decide, by decide⟩) (by decide)
/-- A `$` that is not at the end is taken as the end -/
theorem rule_w4 : ¬RuleInitLaw fun t b => setRule ⟨patW (t.takeWhile (· != 36)), decide (36 ∈ t), b || t.isEmpty⟩ := by
  intro hl
  obtain ⟨s', h⟩ := (hl (cs "/a$b") true ⟨[], []⟩ (esc_ascii _ (by decide))).2.2 (cs "/a") (cs "b") (by decide) (by decide) ⟨98, by decide, by decide⟩
  cases congrArg Prod.fst h

/-! ### Entries and groups -/

/-- `merge_entries(a, b)` -/
def MergeLaw (f : Ent → Ent → Except V V) : Prop := ∀ a b, f a b = .ok (both a b).v
/-- `e` merged `n` times into `o` -/
def more (e : Ent) : Nat → Ent → Ent | 0, o => o | n + 1, o => more e n (both o e)
theorem put_lookup (e : Ent) (a k : T) (g : Groups) : (putE e g a).lookup k = if lower a = k then some (match g.lookup k with | some o => both o e | none => e) else g.lookup k := by
  induction g with
  | nil => simp only [putE, List.lookup_cons, List.lookup_nil]; by_cases h : lower a = k
           · subst h; simp
           · have : (k == lower a) = false := by simp [Ne.symm h]
             simp [h, this]
  | cons p g ih =>
    obtain ⟨x, o⟩ := p
    unfold putE
    by_cases h : x = lower a
    · subst h; simp only [ite_true, List.lookup_cons]; by_cases h2 : lower a = k
      · subst h2; simp
      · have : (k == lower a) = false := by simp [Ne.symm h2]
        simp [this, h2]
    · rw [ite_eq_right h, List.lookup_cons, List.lookup_cons, ih]
      by_cases h2 : k = x
      · subst h2; simp [Ne.symm h]
      · have : (k == x) = false := by simp [h2]
        simp [this]
theorem more_succ (e : Ent) (n : Nat) (o : Ent) : more e (n + 1) o = more e n (both o e) := rfl
/-- The entry for a name after `_add_entry(e)`: the old one with `e` merged as often as `e` has the name, whatever the case of its letters; `e` itself if there was none -/
theorem puts_lookup (e : Ent) (k : T) (ns : List T) : ∀ g : Groups, (ns.foldl (putE e) g).lookup k = match g.lookup k, (ns.filter (lower · = k)).length with
    | some o, n => some (more e n o) | none, 0 => none | none, n + 1 => some (more e n e) := by
  induction ns with
  | nil => intro g; simp only [List.foldl_nil, List.filter_nil, List.length_nil]; cases g.lookup k <;> rfl
  | cons a ns ih =>
    intro g
    rw [List.foldl_cons, ih, put_lookup, List.filter_cons]
    by_cases h : lower a = k
    · simp only [h, ite_true, decide_true, List.length_cons]
      cases g.lookup k <;> rfl
    · simp only [h, ite_false, decide_false, Bool.false_eq_true]
theorem put_keys (e : Ent) (a : T) (g : Groups) : (putE e g a).map Prod.fst = if lower a ∈ g.map Prod.fst then g.map Prod.fst else g.map Prod.fst ++ [lower a] := by
  induction g with
  | nil => simp [putE]
  | cons p g ih =>
    obtain ⟨x, o⟩ := p
    unfold putE
    by_cases h : x = lower a
    · subst h; simp
    · rw [ite_eq_right h, List.map_cons, ih]
      by_cases h2 : lower a ∈ g.map Prod.fst <;> simp [h2, Ne.symm h]
/-- The old names stay in their order; the new ones follow in the order in which they come first. -/
theorem puts_keys (e : Ent) (ns : List T) : ∀ g : Groups, (ns.foldl (putE e) g).map Prod.fst = g.map Prod.fst ++ ((ns.map lower).filter (· ∉ g.map Prod.fst)).eraseDups := by
  induction ns with
  | nil => intro g; simp
  | cons a ns ih =>
    intro g
    rw [List.foldl_cons, ih, put_keys, List.map_cons, List.filter_cons]
    by_cases h : lower a ∈ g.map Prod.fst
    · simp only [h, ite_true, not_true, decide_false, Bool.false_eq_true, ite_false]
    · simp only [h, ite_false, not_false_eq_true, decide_true, ite_true, List.eraseDups_cons, List.append_assoc, List.singleton_append, List.filter_filter]
      congr 3
      refine List.filter_congr fun x _ => ?_
      simp only [List.mem_append, List.mem_singleton, not_or, bne, Bool.decide_and]
      rw [Bool.and_comm]; congr 1
      by_cases h2 : x = lower a <;> simp [h2]
/-- `_add_entry(e)`: the entries, and the groups by the two theorems above -/
def AddLaw (f : Nat → Ent → MB) : Prop := ∀ (n : Nat) (e : Ent) (es : List V) (g : Groups) (l : List V), e.agents.length < n →
  ∃ g' : Groups, f n e (l, ⟨es, g.map fun p => (.str p.1, p.2.v)⟩) = (.ok .none, ([], ⟨es ++ [e.v], g'.map fun p => (.str p.1, p.2.v)⟩)) ∧
    g'.map Prod.fst = g.map Prod.fst ++ ((e.agents.map lower).filter (· ∉ g.map Prod.fst)).eraseDups ∧
    ∀ k, g'.lookup k = match g.lookup k, (e.agents.filter (lower · = k)).length with
      | some o, n => some (more e n o) | none, 0 => none | none, n + 1 => some (more e n e)
def GroupValues : Prop := MergeLaw (fun a b => mergeV a.v b.v) ∧ AddLaw fun n e => rpAddEntry Wbo n (.name "self", e.v)
theorem groupValues_proven : GroupValues := ⟨mergeV_v, fun n e es g l h => ⟨_, addEntry_v n e es g l h, puts_keys e _ g, fun k => puts_lookup e k _ g⟩⟩
def agentsV : Except V V → List T | .ok (.obj _ ((_, .lst l) :: _)) => l.filterMap (fun v => match v with | .str t => some t | _ => none) | _ => []
def restV : Except V V → List (List Nat) | .ok (.obj _ [_, (_, .lst l), (_, d), (_, q)]) => (l ++ [d, q]).map Sm.code1 | _ => []
theorem merge_no (g : Ent → Ent → Ent) (a b : Ent) (h : agentsV (.ok (g a b).v) ≠ agentsV (.ok (both a b).v) ∨ restV (.ok (g a b).v) ≠ restV (.ok (both a b).v)) : ¬MergeLaw fun a b => .ok (g a b).v := by
  intro hl; have : (Except.ok (g a b).v : Except V V) = .ok (both a b).v := hl a b; rcases h with h | h <;> exact h (by rw [this])
def eA : Ent := ⟨[cs "a", cs "b"], [.int 1], .int 5, .none⟩
def eB : Ent := ⟨[cs "b", cs "c"], [.int 2], .int 7, .none⟩
/-- All agents of both; the rules of the second first; the first delay stays -/
theorem merge_w1 : ¬MergeLaw fun a b => .ok (Ent.v { both a b with agents := a.agents ++ b.agents.filter (· ∉ a.agents) }) := merge_no (fun a b => { both a b with agents := a.agents ++ b.agents.filter (· ∉ a.agents) }) eA eB (.inl (by decide))
theorem merge_w2 : ¬MergeLaw fun a b => .ok (Ent.v { both a b with rules := b.rules ++ a.rules }) := merge_no (fun a b => { both a b with rules := b.rules ++ a.rules }) eA eB (.inr (by decide))
theorem merge_w3 : ¬MergeLaw fun a b => .ok (Ent.v { both a b with delay := if isNoneV a.delay = true then b.delay else a.delay }) := merge_no (fun a b => { both a b with delay := if isNoneV a.delay = true then b.delay else a.delay }) eA eB (.inr (by decide))
/-- `_add_entry` with another name for an agent, or another entry in place of the merged one -/
def addW (nm : T → T) (old : V → V → V) (_ : Nat) (e : Ent) : MB := fun s => (.ok .none, ([], ⟨s.2.entries ++ [e.v],
  e.agents.foldl (fun d a => setV (.str (nm a)) (match getV (.str (nm a)) d with | some o => old o e.v | none => e.v) d) s.2.groups⟩))
def mg (a b : V) : V := match mergeV a b with | .ok v => v | .error e => e
def seen (o : Option V) : List (List Nat) := match o with | some v => [1] :: restV (.ok v) | none => []
theorem add_no (f : Nat → Ent → MB) (e : Ent) (g : Groups) (k : T) (w : List (List Nat)) (hw : seen ((match g.lookup k, (e.agents.filter (lower · = k)).length with
      | some o, n => some (more e n o) | none, 0 => none | none, n + 1 => some (more e n e)).map Ent.v) = w)
    (h : seen (getV (.str k) (f (e.agents.length + 1) e ([], ⟨[], g.map fun p => (.str p.1, p.2.v)⟩)).2.2.groups) ≠ w) : ¬AddLaw f := by
  intro hl
  obtain ⟨g', h1, _, h2⟩ := hl (e.agents.length + 1) e [] g [] (Nat.lt_succ_self _)
  apply h
  rw [h1, getE_v, h2, hw]
def gB : Groups := [(cs "b", eB)]
def eC : Ent := ⟨[cs "B"], [.int 3], .none, .none⟩
/-- The name with its letters as they are; the last entry of a name counts; the first one counts -/
theorem add_w1 : ¬AddLaw (addW id mg) := add_no _ eC gB (cs "b") _ rfl (by decide)
theorem add_w2 : ¬AddLaw (addW lower fun _ e => e) := add_no _ eC gB (cs "b") _ rfl (by decide)
theorem add_w3 : ¬AddLaw (addW lower fun o _ => o) := add_no _ eC gB (cs "b") _ rfl (by decide)

/-! ### parse -/

/-- For the lines of a file that `read` could give and `int()` can read: `Cut` says what the groups of the lines are (every list of lines has them), and `Grp.entry` what is kept of a group. -/
def ParseLaw (f : Nat → List T → MP) : Prop := ∀ (n : Nat) (lines : List T), (∀ t ∈ lines, Sane t) → lines.length < n → ∀ s, ∃ s', f n lines s = (.ok .none, s') ∧ s'.stamped = true ∧
  s'.maps = s.maps ++ (lines.map dirOf).filterMap mapOf ∧ ∀ pre gs, Cut (lines.map dirOf) pre gs → s'.added = s.added ++ gs.map Grp.entry
/-- The grammar of a line, the groups, and `parse`; the entries that are kept have rules as `can_fetch` is spoken of. -/
def ParseValues : Prop :=
  (∀ a b c : T, 58 ∉ a → 35 ∉ a → 35 ∉ b → (c = [] ∨ c.head? = some 35) → dirOf (a ++ 58 :: b ++ c) = dirKV (lower (strip a)) (strip b)) ∧
  (∀ a c : T, 58 ∉ a → 35 ∉ a → (c = [] ∨ c.head? = some 35) → dirOf (a ++ c) = .skip) ∧ (∀ ds, ∃ pre gs, Cut ds pre gs) ∧
  ParseLaw fun n lines => rpParse Wps n (.name "self", .lst (lines.map .str))
theorem parseValues_proven : ParseValues := ⟨dir_line, dir_none, cut_ex, fun n lines h hn s => parse_groups n lines h hn s⟩
/-- A parser that may err: every name starts a group (`row`), an empty line ends one (`blank`), lines are read by `dir`, and the groups go through `last` -/
def groupsW (row blank : Bool) (dir : T → Dir) (lines : List T) : List Grp :=
  (lines.foldl (fun (q : List Grp × Bool) t => match dir t with
    | .agent a => match q.2 && !row, q.1.getLast? with
      | true, some (ns, []) => (q.1.dropLast ++ [(ns ++ [a], [])], true)
      | _, _ => (q.1 ++ [([a], [])], true)
    | .map _ => q
    | .skip => if blank && t.isEmpty then (q.1, false) else q
    | d => match q.2, q.1.getLast? with
      | true, some (ns, ds) => (q.1.dropLast ++ [(ns, ds ++ [d])], true)
      | _, _ => q) ([], false)).1
def parseW (g : List T → List Grp) (_ : Nat) (lines : List T) : MP := fun s => (.ok .none, { s with added := s.added ++ (g lines).map Grp.entry, maps := s.maps ++ (lines.map dirOf).filterMap mapOf, stamped := true })
theorem parse_no (g : List T → List Grp) (lines : List T) (hl : ∀ t ∈ lines, Sane t) (pre : List Dir) (gs : List Grp) (hc : Cut (lines.map dirOf) pre gs) (h : (g lines).map Prod.fst ≠ gs.map Prod.fst) : ¬ParseLaw (parseW g) := by
  intro h0
  obtain ⟨s', h1, _, _, h2⟩ := h0 (lines.length + 1) lines hl (Nat.lt_succ_self _) {}
  have h3 : s'.added = (g lines).map Grp.entry := by rw [show s' = _ from (congrArg Prod.snd h1).symm]; simp [parseW]
  rw [h2 pre gs hc] at h3
  apply h
  have := congrArg (List.map Ent.agents) h3
  simpa [Grp.entry, Function.comp_def] using this.symm
theorem sane_agent {t : T} (h : ∀ c ∈ t, c < 128) {a : T} (hd : dirOf t = .agent a) : Sane t := ⟨esc_ascii _ h, fun v h => by rw [hd] at h; (cases h), fun v a b h => by rw [hd] at h; (cases h)⟩
theorem sane_skip {t : T} (h : ∀ c ∈ t, c < 128) (hd : dirOf t = .skip) : Sane t := ⟨esc_ascii _ h, fun v h => by rw [hd] at h; (cases h), fun v a b h => by rw [hd] at h; (cases h)⟩
/-- Two names, an empty line between them, and a comment: one group -/
def twoNames : List T := [cs "User-agent: a # x", [], cs "User-agent: b"]
theorem two_dirs : twoNames.map dirOf = [.agent (cs "a"), .skip, .agent (cs "b")] := by rfl
theorem two_sane : ∀ t ∈ twoNames, Sane t := by
  intro t ht
  simp only [twoNames, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact sane_agent (a := cs "a") (by decide) rfl
  · exact sane_skip (by simp) rfl
  · exact sane_agent (a := cs "b") (by decide) rfl
theorem two_cut : Cut (twoNames.map dirOf) [] [([cs "a", cs "b"], [])] := by
  rw [two_dirs]; exact ⟨rfl, by simp, by simp, by simp, by simp⟩
def withComment (t : T) : Dir := match halves (strip t) with | [k, v] => dirKV (lower (strip k)) (strip v) | _ => .skip
/-- Every name has a group of its own; an empty line ends a group; the comment is a part of the name; the last group is forgotten -/
theorem parse_w1 : ¬ParseLaw (parseW (groupsW true false dirOf)) := parse_no _ _ two_sane _ _ two_cut (by decide)
theorem parse_w2 : ¬ParseLaw (parseW (groupsW false true dirOf)) := parse_no _ _ two_sane _ _ two_cut (by decide)
theorem parse_w3 : ¬ParseLaw (parseW (groupsW false false withComment)) := parse_no _ _ two_sane _ _ two_cut (by decide)
theorem parse_w4 : ¬ParseLaw (parseW fun l => (groupsW false false dirOf l).dropLast) := parse_no _ _ two_sane _ _ two_cut (by decide)

/-! ### can_fetch -/

/-- The answer for a file, an agent and a URL. `nf` and `ip` are what unicodedata and ipaddress say; they matter only for a URL that urlsplit refuses, and its ValueError goes on. -/
def CanLaw (f : (T → T) → (T → Option Bool) → Nat → File → T → T → M1) : Prop := ∀ nf ip n (p : File) ag u, Good' n p.groups → Esc u →
  (p.noneAt = true → Gives (f nf ip n p ag u) (.bool false)) ∧
  (p.noneAt = false → p.allAt = true → Gives (f nf ip n p ag u) (.bool true)) ∧
  (p.noneAt = false → p.allAt = false → p.time = 0 → Gives (f nf ip n p ag u) (.bool false)) ∧
  (p.noneAt = false → p.allAt = false → p.time ≠ 0 → ∀ e, refused nf ip u = some e → ∀ s, f nf ip n p ag u s = (.error (excOf e), s)) ∧
  (p.noneAt = false → p.allAt = false → p.time ≠ 0 → refused nf ip u = none → ∃ r b, Asked u r ∧ Says' p.groups ag r b ∧ Gives (f nf ip n p ag u) (.bool b))
/-- `can_fetch`; `matchEnd`, by which `Allows` speaks of the longest match, is the length of the longest text at the start of the path that fits the pattern; and what `afterHost` leaves of a URL -/
def CanValues : Prop :=
  CanLaw (fun nf ip n p ag u => rpCanFetch (Wcf nf ip n) (p.v, .str ag, .str u)) ∧ (∀ full p t, Best (Fits p) full t (matchEnd full p t)) ∧
  ∀ u, ∃ sch auth : T, TextLibs.Url.removeUnsafe (TextLibs.Url.lstripC0 u) = sch ++ auth ++ afterHost u ∧ (sch = [] ∨ ∃ s, sch = s ++ [58]) ∧
    ((auth = [] ∧ (afterHost u).take 2 ≠ [47, 47]) ∨ ∃ h, auth = 47 :: 47 :: h ∧ (∀ c ∈ h, TextLibs.Url.notDelim c = true) ∧ ∀ c, (afterHost u).head? = some c → TextLibs.Url.notDelim c = false)
theorem canValues_proven : CanValues := ⟨fun nf ip n p ag u h h' => canFetch_v nf ip n p ag u h h', match_best, afterHost_is⟩
/-- A file with the one group `*` and these rules -/
def star (rs : List Rule) : File := ⟨[([42], ⟨[[42]], rs.map Rule.v, .none, .none⟩)], 7, false, false⟩
def ruleO : V → Option Rule | .obj _ [(_, .str p), (_, .bool f), (_, .bool a), _] => some ⟨p, f, a⟩ | _ => none
def boolO : Except V V → Option Bool | .ok (.bool b) => some b | _ => none
/-- A function that asks the rules of the entry by `g` -/
def canW (dflt : Bool) (norm : T → T) (g : List Rule → T → Bool) (p : File) (ag u : T) : V :=
  .bool (if p.noneAt = true then false else if p.allAt = true then true else if p.time = 0 then dflt else
    let r := norm u
    if r = cs "/robots.txt" then true else match entryFor p.groups ag with | some e => g (e.rules.filterMap ruleO) r | none => true)
def askN (u : T) : T := let r := two [] (cs "=&") (if (afterHost u).take 2 = [47, 47] then 47 :: 47 :: afterHost u else afterHost u); if r = [] then [47] else r
theorem two_normal (S Q t : T) : Normal S Q t (two S Q t) := by
  rcases cut_first 63 t with h | ⟨p, q, rfl, h⟩
  · exact .inl ⟨h, by unfold two sm; rw [ite_eq_right h]⟩
  · have hp : ∀ x ∈ p, (x != 63) = true := fun x hx => by simp only [bne_iff_ne]; rintro rfl; exact h hx
    refine .inr ⟨p, q, rfl, h, ?_⟩
    unfold two sm; rw [ite_eq_left (by simp), List.takeWhile_append_of_pos hp, List.dropWhile_append_of_pos hp]; simp
theorem asked_n {u r : T} (h : Asked u r) : r = askN u := by
  obtain ⟨r0, h1, rfl⟩ := h
  rw [normal_unique h1 (two_normal _ _ _)]; rfl
theorem can_no (d : Bool) (norm : T → T) (g : List Rule → T → Bool) (rs : List Rule) (u : T) (hu : ∀ c ∈ u, c < 128) (hx : TextLibs.Url.splitPure u true = (none, none, u, none, none)) (hn : askN u ≠ cs "/robots.txt") (b : Bool)
    (hb : canW d norm g (star rs) (cs "x") u = .bool b) (h : b ≠ ((rs.map (score (askN u))).foldl pass (-1, true)).2) : ¬CanLaw fun _ _ _ p ag u => pure (canW d norm g p ag u) := by
  intro hl
  have hr : refused id (fun _ => none) u = none := by unfold refused; rw [hx]; rfl
  obtain ⟨r, b', h1, h2, h3⟩ := (hl id (fun _ => none) (rs.length + 9) (star rs) (cs "x") u ⟨by simp [star], by simp only [star, List.mem_singleton]; rintro p rfl; exact ⟨by simp, rs, rfl, by omega⟩⟩ (esc_ascii _ hu)).2.2.2.2 rfl rfl (show (7 : Int) ≠ 0 by decide) hr
  obtain rfl := asked_n h1
  obtain ⟨c, h4⟩ := h3 ⟨[], []⟩
  have h5 : canW d norm g (star rs) (cs "x") u = .bool b' := Except.ok.inj (congrArg Prod.fst h4)
  rw [hb] at h5
  cases h5
  unfold Says' at h2
  rw [ite_eq_right hn, show entryFor (star rs).groups (cs "x") = some ⟨[[42]], rs.map Rule.v, .none, .none⟩ from rfl] at h2
  have h6 := h2 rs rfl
  rw [← allows_is, ← good_allowed (by simpa using good_all (rs.map (score (askN u))) [] (-1, true) (.inl ⟨rfl, by simp⟩))] at h6
  exact h (Bool.eq_iff_iff.2 h6)
def rAll (p : String) : Rule := ⟨cs p, false, true⟩
def rNo (p : String) : Rule := ⟨cs p, false, false⟩
def best (tie : Bool) (rs : List Rule) (t : T) : Bool :=
  (rs.foldl (fun (q : Nat × Bool) r => let s := score t r; if s.1 = 0 then q else if q.1 < s.1 then s else if q.1 = s.1 then (s.1, if tie = true then q.2 || s.2 else q.2 && s.2) else q) (0, true)).2
/-- The first rule that matches decides, as in Python before 3.15 -/
theorem can_w1 : ¬CanLaw fun _ _ _ p ag u => pure (canW false askN (fun rs t => match rs.find? (fun r => (score t r).1 != 0) with | some r => r.allow | none => true) p ag u) :=
  can_no _ _ _ [rNo "/", rAll "/a"] (cs "/ab") (by decide) (by decide) (by decide) false rfl (by decide)
/-- `Disallow` wins among equals -/
theorem can_w2 : ¬CanLaw fun _ _ _ p ag u => pure (canW false askN (best false) p ag u) :=
  can_no _ _ _ [rNo "/*b", rAll "/ab"] (cs "/ab") (by decide) (by decide) (by decide) false rfl (by decide)
/-- The path as it is written, not in normal form -/
theorem can_w3 : ¬CanLaw fun _ _ _ p ag u => pure (canW false (fun u => u) (best true) p ag u) :=
  can_no _ _ _ [rNo "/~a"] (cs "/%7ea") (by decide) (by decide) (by decide) true rfl (by decide)
/-- The length of the pattern in place of that of the match -/
theorem can_w4 : ¬CanLaw fun _ _ _ p ag u => pure (canW false askN (fun rs t => (rs.foldl (fun (q : Nat × Bool) r => if (score t r).1 = 0 then q else if q.1 < r.path.length + 1 then (r.path.length + 1, r.allow) else q) (0, true)).2) p ag u) :=
  can_no _ _ _ [rAll "/*b", rNo "/aaa"] (cs "/aaab") (by decide) (by decide) (by decide) false rfl (by decide)
/-- Everything is allowed before a file was read -/
theorem can_w5 : ¬CanLaw fun _ _ _ p ag u => pure (canW true askN (best true) p ag u) := by
  intro hl
  obtain ⟨c, h⟩ := (hl id (fun _ => none) 9 ⟨[], 0, false, false⟩ [] [] ⟨by simp, by simp⟩ (by intro c hc; simp at hc)).2.2.1 rfl rfl rfl ⟨[], []⟩
  have := Except.ok.inj (congrArg Prod.fst h)
  exact absurd (V.bool.inj this) (by decide)

/-! ### The texts -/

def EntryTextLaw (f : Nat → Plain → MS) : Prop := ∀ p s, ∃ s', f (p.agents.length + 1) p s = (.ok (.str p.text), s')
def FileTextLaw (f : List Plain → Option Plain → M1) : Prop := ∀ es d s, f es d s = (.ok (.str (fileText es d)), s)
/-- `str(entry)`, `str(parser)`, and what `parse` finds in the lines of the latter: the groups of the entries -/
def TextValues : Prop :=
  EntryTextLaw (fun n p => entryStr Wes n p.ent.v) ∧ FileTextLaw (fun es d => rpStr Wfs (fileS es d)) ∧ (∀ l : List Plain, (∀ p ∈ l, p.agents ≠ []) → fileText l none = joinT [10] (fileLines l)) ∧
  ∀ l : List (Plain × Grp), (∀ x ∈ l, ∃ d q rs, Kept x.1 x.2.1 d q rs ∧ x.2.2 = Plain.dirs x.2.1 d q rs) → Cut ((fileLines (l.map Prod.fst)).map dirOf) [] (l.map Prod.snd)
theorem textValues_proven : TextValues := ⟨fun p s => entryStr_v _ p (Nat.lt_succ_self _) s.1 s.2, fileStr_v, file_lines, read_back⟩
theorem text_no (g : Plain → T) (p : Plain) (h : g p ≠ p.text) : ¬EntryTextLaw fun _ p s => (.ok (.str (g p)), s) := by
  intro hl
  obtain ⟨s', h1⟩ := hl p ([], [])
  exact h (V.str.inj (Except.ok.inj (congrArg Prod.fst h1)))
def pl (a : List String) (d : Option Int) (rs : List Rule := []) : Plain := ⟨a.map cs, rs, d, none⟩
/-- A delay of 0 left out, as `if self.delay` would; no `Allow:` for an entry without rules, whose names the next entry would then get; a text also for an entry without a name -/
theorem entryText_w1 : ¬EntryTextLaw fun _ p s => (.ok (.str (Plain.text { p with delay := if p.delay = some 0 then none else p.delay })), s) := text_no (fun p => Plain.text { p with delay := if p.delay = some 0 then none else p.delay }) (pl ["a"] (some 0)) (by decide)
theorem entryText_w2 : ¬EntryTextLaw fun _ p s => (.ok (.str (if p.agents = [] then [] else joinT [10] (if p.rules = [] then p.lines.dropLast else p.lines))), s) :=
  text_no (fun p => if p.agents = [] then [] else joinT [10] (if p.rules = [] then p.lines.dropLast else p.lines)) (pl ["a"] none) (by decide)
theorem entryText_w3 : ¬EntryTextLaw fun _ p s => (.ok (.str (joinT [10] p.lines)), s) := text_no (fun p => joinT [10] p.lines) (pl [] none) (by decide)
theorem file_no (g : List Plain → Option Plain → T) (es : List Plain) (d : Option Plain) (h : g es d ≠ fileText es d) : ¬FileTextLaw fun es d s => (.ok (.str (g es d)), s) := by
  intro hl; exact h (V.str.inj (Except.ok.inj (congrArg Prod.fst (hl es d ⟨[], []⟩))))
/-- One line end between two entries; empty texts not left out; without the default entry -/
theorem fileText_w1 : ¬FileTextLaw fun es d s => (.ok (.str (joinT [10] (((es ++ d.toList).filter (·.agents ≠ [])).map Plain.text))), s) := file_no (fun es d => joinT [10] (((es ++ d.toList).filter (·.agents ≠ [])).map Plain.text)) [pl ["a"] none, pl ["b"] none] none (by decide)
theorem fileText_w2 : ¬FileTextLaw fun es d s => (.ok (.str (joinT [10, 10] ((es ++ d.toList).map Plain.text))), s) := file_no (fun es d => joinT [10, 10] ((es ++ d.toList).map Plain.text)) [pl ["a"] none, pl [] none] none (by decide)
theorem fileText_w3 : ¬FileTextLaw fun es _ s => (.ok (.str (fileText es none)), s) := file_no (fun es _ => fileText es none) [pl ["a"] none] (some (pl ["*"] none)) (by decide)

/-! ### Three findings -/

/-- The groups of a list of entries, by `_add_entry` in turn -/
def groupsOf (es : List Ent) : Groups := es.foldl (fun g e => e.agents.foldl (putE e) g) []
/-- RFC 9309, 2.2.1: crawlers must match the name of a group without regard to case, and the rules of all groups that match must be combined into one group. So an agent whose name, but for the case of its letters, is that of two groups must find an entry that is for it. -/
def CaseCombined : Prop := ∀ (a b : T) (r q : List Rule) (u : T), lower a = lower u → lower b = lower u → 47 ∉ u → u ≠ [42] →
  ∃ e, entryFor (groupsOf [⟨[a], r.map Rule.v, .none, .none⟩, ⟨[b], q.map Rule.v, .none, .none⟩]) u = some e ∧ e.agents ≠ []
theorem caseCombined_refuted : ¬CaseCombined := by
  intro h
  obtain ⟨e, h1, h2⟩ := h (cs "Bot") (cs "bot") [rNo "/a"] [rNo "/b"] (cs "bot") (by decide) (by decide) (by decide) (by decide)
  have : e = both ⟨[cs "Bot"], [(rNo "/a").v], .none, .none⟩ ⟨[cs "bot"], [(rNo "/b").v], .none, .none⟩ := (Option.some.inj h1).symm
  subst this
  exact h2 (by decide)
/-- The rules are matched with the path of the URL (RFC 9309, 2.2.2), also with one that starts with two slashes. -/
def PathAsked : Prop := ∀ u r, (∀ c ∈ u, c < 128) → Asked u r → r = (let t := two [] (cs "=&") (afterHost u); if t = [] then [47] else t)
theorem pathAsked_refuted : ¬PathAsked := by
  intro h
  have := h (cs "http://h//a") (askN (cs "http://h//a")) (by decide) ⟨_, two_normal _ _ _, rfl⟩
  exact absurd this (by decide)
/-- What the check before `int()` is for ("otherwise it will crash", the comment on the delay in `parse`): a value that passes it is a number for `int()`. -/
def DecimalTaken : Prop := ∀ v : T, isDec (strip v) = true → HttpMod.intOfStr v ≠ none
theorem decimalTaken_refuted : ¬DecimalTaken := by
  intro h
  have h53 : ∀ c ∈ List.replicate 4301 53, c = 53 := fun c hc => (List.mem_replicate.1 hc).2
  refine h (List.replicate 4301 53) ?_ ?_
  · rw [strip_id _ (fun c hc => by rw [h53 c hc]; decide)]
    have h1 : List.replicate 4301 53 = 53 :: 53 :: List.replicate 4299 53 := by rw [List.replicate_succ, List.replicate_succ]
    rw [h1] at h53 ⊢
    show (53 :: 53 :: List.replicate 4299 53).all UnicodeObj.isDecimalDigit = true
    rw [List.all_eq_true]; intro c hc; rw [h53 c hc]; decide
  · have ha : (List.replicate 4301 53).all (· < 128) = true := by rw [List.all_eq_true]; intro c hc; rw [h53 c hc]; rfl
    have hs : HttpMod.stripBy HttpMod.asciiWs (List.replicate 4301 53) = List.replicate 4301 53 := by
      unfold HttpMod.stripBy
      have e : ∀ n, (List.replicate (n + 1) 53).dropWhile HttpMod.asciiWs = List.replicate (n + 1) 53 := fun n => by rw [List.replicate_succ, List.dropWhile_cons]; rfl
      rw [e 4300, List.reverse_replicate, e 4300, List.reverse_replicate]
    unfold HttpMod.intOfStr HttpMod.intOf
    rw [ite_eq_left ha, hs]
    have e1 : HttpMod.signOf (List.replicate 4301 53) = (false, List.replicate 4301 53) := by rw [List.replicate_succ]; rfl
    have e2 : HttpMod.noPrefix 10 (List.replicate 4301 53) = List.replicate 4301 53 := by rw [List.replicate_succ]; rfl
    have e3 : ((List.replicate 4301 53).filter (· ≠ 95)).length = 4301 := by rw [List.filter_eq_self.2 (fun c hc => by rw [h53 c hc]; rfl), List.length_replicate]
    dsimp only
    rw [e1]; dsimp only
    rw [e2, e3]; rfl
end PyLean.CoreLibs.ValMod.Web
