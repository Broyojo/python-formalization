import PyLean.CoreLibs.ValMod.Robots5
import PyLean.CoreLibs.NetMod.AllowLaw

/-! `_add_entry`, `Entry.allowance` and `can_fetch` on actual values, Lib/urllib/robotparser.py:84-91, 175-200, 312-327 -/

namespace PyLean.CoreLibs.ValMod.Web

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.NetMod
open PyLean.CoreLibs.EmailMod (overE)
open PyLean.CoreLibs.Cli (raise cs bind_run pure_run raise_run)

/-- A loop in a world whose state is the items that are left and something else -/
theorem over_pair {G β : Type} (W : World (List V × G) V) (it : V) (hi : ∀ xs s, W.call "iter(_)" [.lst xs] s = (.ok it, (xs, s.2)))
    (hn : ∀ s, W.next it s = match s.1 with | x :: r => (.ok (some x), (r, s.2)) | [] => (.ok none, s)) (body : β → V → M (List V × G) V (β ⊕ β)) (step : β × G → V → β × G) :
    ∀ (J : G → Prop) (xs : List V) (n : Nat) (b : β) (s : List V × G), J s.2 → (∀ b g l, ∀ x ∈ xs, J g → J (step (b, g) x).2 ∧ body b x (l, g) = (.ok (.inl (step (b, g) x).1), (l, (step (b, g) x).2))) → xs.length < n →
      overE W n (.lst xs) b body (fun st => st) s = (.ok (xs.foldl step (b, s.2)).1, ([], (xs.foldl step (b, s.2)).2)) := by
  intro J xs n b s hj hb hl
  have key : ∀ (f : β → M (List V × G) V (β ⊕ β)), (∀ b s0 x s', W.next it s0 = (.ok (some x), s') → f b s0 = body b x s') → (∀ b s0 s', W.next it s0 = (.ok none, s') → f b s0 = (.ok (.inr b), s')) →
      ∀ (n : Nat) (xs : List V) (b : β) (g : G), J g → (∀ b g l, ∀ x ∈ xs, J g → J (step (b, g) x).2 ∧ body b x (l, g) = (.ok (.inl (step (b, g) x).1), (l, (step (b, g) x).2))) → xs.length < n →
      whileX W f n b (xs, g) = (.ok (xs.foldl step (b, g)).1, ([], (xs.foldl step (b, g)).2)) := by
    intro f f1 f2 n
    induction n with
    | zero => intro xs b g _ _ h; omega
    | succ n ih =>
      intro xs b g hj hb hl
      unfold whileX
      rw [bind_run]
      cases xs with
      | nil => rw [f2 b _ _ (hn _)]; rfl
      | cons x r =>
        rw [f1 b _ x _ (hn _), (hb b g r x (by simp) hj).2]
        exact ih r _ _ (hb b g r x (by simp) hj).1 (fun b g l x hx => hb b g l x (by simp [hx])) (by simp at hl; omega)
  unfold overE
  rw [bind_run, hi]
  dsimp only
  refine key _ (fun b s0 x s' h => ?_) (fun b s0 s' h => ?_) n xs b s.2 hj hb hl
  · rw [bind_run, h]
  · rw [bind_run, h]; rfl

/-! ### _add_entry -/

/-- What the parser has: the entries, and the dict from a name in lower case to an entry -/
structure Book where
  entries : List V
  groups : List (V × V)
abbrev MB := M (List V × Book) V V
/-- `merge_entries(a, b)`: the body runs on a new object, whose attributes are the entry. -/
def mergeV (a b : V) : Except V V := match rpMerge Wme (a, b) ⟨[], []⟩ with
  | (.ok _, s) => match look "useragents" s.attrs, look "rulelines" s.attrs, look "delay" s.attrs, look "req_rate" s.attrs with
    | some u, some r, some d, some q => .ok (.obj "Entry" [("useragents", u), ("rulelines", r), ("delay", d), ("req_rate", q)])
    | _, _, _, _ => .error (.exc "unmodelled" [])
  | (.error e, _) => .error e
theorem mergeV_v (a b : Ent) : mergeV a.v b.v = .ok (both a b).v := by
  obtain ⟨s', h1, ⟨h2, h3, h4, h5⟩, _⟩ := merge_ents ⟨[], []⟩ a b
  unfold mergeV; rw [h1]; dsimp only; rw [h2, h3, h4, h5]; rfl
def boT (n : String) (a : List V) : Option MB := match n, a with
  | "iter(_)", [.lst l] => some fun s => (.ok (.name "agents"), (l, s.2))
  | "_.append(_)", [.name "entries", v] => some fun s => (.ok .none, (s.1, { s.2 with entries := s.2.entries ++ [v] }))
  | "_.lower()", [.str t] => some fun s => (.ok (.str (lower t)), s)
  | "_[_]", [.name "groups", k] => some fun s => match getV k s.2.groups with | some v => (.ok v, s) | none => unmodelled s
  | "_[_] = _", [.name "groups", k, v] => some fun s => (.ok .none, (s.1, { s.2 with groups := setV k v s.2.groups }))
  | "merge_entries(_, _)", [a, b] => some fun s => (mergeV a b, s)
  | _, _ => none
def boA (n : String) (v : V) : MB := match n, v with
  | "entries", .name "self" => fun s => (.ok (.name "entries"), s)
  | "groups", .name "self" => fun s => (.ok (.name "groups"), s)
  | n, v => attrV n v
def Wbo : World (List V × Book) V := { vW boT cmps with
  attr := boA
  test := fun n a => match n, a with | "_ in _", [k, .name "groups"] => fun s => (.ok (getV k s.2.groups).isSome, s) | _, _ => unmodelled
  next := fun _ s => match s.1 with | x :: r => (.ok (some x), (r, s.2)) | [] => (.ok none, s) }
/-- The dict with the entry `e` for the name `a`: joined to the one that is there -/
def putE (e : Ent) (g : Groups) (a : T) : Groups := match g with
  | [] => [(lower a, e)]
  | (k, o) :: g => if k = lower a then (k, both o e) :: g else (k, o) :: putE e g a
theorem putE_v (e : Ent) (a : T) (g : Groups) : (g.lookup (lower a) = none → setV (.str (lower a)) e.v (g.map fun p => (.str p.1, p.2.v)) = (putE e g a).map fun p => (.str p.1, p.2.v)) ∧
    ∀ o, g.lookup (lower a) = some o → setV (.str (lower a)) (both o e).v (g.map fun p => (.str p.1, p.2.v)) = (putE e g a).map fun p => (.str p.1, p.2.v) := by
  induction g with
  | nil => exact ⟨fun _ => rfl, fun o h => by simp at h⟩
  | cons p g ih =>
    obtain ⟨k, o'⟩ := p
    simp only [List.lookup_cons, List.map_cons, setV, putE]
    by_cases h : k = lower a
    · subst h; simp
    · have h2 : (lower a == k) = false := by simp [Ne.symm h]
      simp only [h2, ite_eq_right h]
      exact ⟨fun h3 => by rw [ih.1 h3]; rfl, fun o h3 => by rw [ih.2 o h3]; rfl⟩
def addStep (e : Ent) (p : Unit × Book) (x : V) : Unit × Book := match x with
  | .str a => ((), { p.2 with groups := match getV (.str (lower a)) p.2.groups with | some o => (match mergeV o e.v with | .ok v => setV (.str (lower a)) v p.2.groups | .error _ => p.2.groups) | none => setV (.str (lower a)) e.v p.2.groups })
  | _ => p
theorem addEntry_v (n : Nat) (e : Ent) (es : List V) (g : Groups) (l : List V) (hn : e.agents.length < n) :
    rpAddEntry Wbo n (.name "self", e.v) (l, ⟨es, g.map fun p => (.str p.1, p.2.v)⟩) = (.ok .none, ([], ⟨es ++ [e.v], (e.agents.foldl (putE e) g).map fun p => (.str p.1, p.2.v)⟩)) := by
  have hs : ∀ (ns : List T) (g : Groups), (ns.map V.str).foldl (addStep e) ((), ⟨es ++ [e.v], g.map fun p => (.str p.1, p.2.v)⟩) = ((), ⟨es ++ [e.v], (ns.foldl (putE e) g).map fun p => (.str p.1, p.2.v)⟩) := by
    intro ns
    induction ns with
    | nil => intro g; rfl
    | cons a ns ih =>
      intro g
      rw [List.map_cons, List.foldl_cons, List.foldl_cons, ← ih]
      congr 1
      unfold addStep
      simp only [getE_v]
      cases h : g.lookup (lower a) with
      | none => simp only [Option.map_none, (putE_v e a g).1 h]
      | some o => simp only [Option.map_some, mergeV_v, (putE_v e a g).2 o h]
  unfold rpAddEntry
  have h0 : Wbo.attr "entries" (.name "self") = (pure (.name "entries") : MB) := rfl
  have h1 : Wbo.attr "useragents" e.v = (pure (.lst (e.agents.map .str)) : MB) := rfl
  have h2 : ∀ v s, Wbo.call "_.append(_)" [.name "entries", v] s = (.ok .none, (s.1, { s.2 with entries := s.2.entries ++ [v] })) := fun _ _ => rfl
  have h3 : ∀ x s, Wbo.call "_.lower()" [.str x] s = (.ok (.str (lower x)), s) := fun _ _ => rfl
  dsimp only
  simp only [bind_run, do_, h0, h1, pure_run, h2, joined]
  have H := fun body hb => over_pair Wbo (.name "agents") (fun _ _ => rfl) (fun s => rfl) body (addStep e) (fun b => ∃ g : Groups, b.groups = g.map fun p => (.str p.1, p.2.v)) (e.agents.map .str) n () (l, ⟨es ++ [e.v], g.map fun p => (.str p.1, p.2.v)⟩) ⟨g, rfl⟩ hb (by simpa using hn)
  rw [hs] at H
  rw [H _ ?_]
  · rfl
  · rintro b ⟨es, _⟩ l x hx ⟨g, rfl⟩
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    simp only [bind_run, h3]
    have h4 : ∀ s, Wbo.attr "groups" (.name "self") s = (.ok (.name "groups"), s) := fun _ => rfl
    have h5 : ∀ k s, Wbo.test "_ in _" [k, .name "groups"] s = (.ok (getV k s.2.groups).isSome, s) := fun _ _ => rfl
    have h6 : ∀ k v s, Wbo.call "_[_] = _" [.name "groups", k, v] s = (.ok .none, (s.1, { s.2 with groups := setV k v s.2.groups })) := fun _ _ _ => rfl
    have h7 : ∀ k s, Wbo.call "_[_]" [.name "groups", k] s = (match getV k s.2.groups with | some v => (.ok v, s) | none => unmodelled s) := fun _ _ => rfl
    have h8 : ∀ a b s, Wbo.call "merge_entries(_, _)" [a, b] s = (mergeV a b, s) := fun _ _ _ => rfl
    unfold addStep
    simp only [h4, h5, getE_v]
    cases h9 : g.lookup (lower a) with
    | none => exact ⟨⟨putE e g a, by simp only [Option.map_none, (putE_v e a g).1 h9]⟩, by simp only [Option.map_none, Option.isSome_none, Bool.not_false, ite_true, bind_run, do_, h4, h6, pure_run]⟩
    | some o => exact ⟨⟨putE e g a, by simp only [Option.map_some, mergeV_v, (putE_v e a g).2 o h9]⟩, by simp only [Option.map_some, Option.isSome_some, Bool.not_true, Bool.false_eq_true, ite_false, bind_run, do_, h4, h6, h7, h8, getE_v, h9, mergeV_v, pure_run]⟩

/-! ### Entry.allowance -/

open PyLean.CoreLibs.NetMod (pass Good good_all good_allowed Allowed)
def alT (n : String) (a : List V) : Option M1 := match n, a with | "_.applies_to(_)", [r, f] => some (ruleAppliesTo Wru (r, f)) | _, _ => none
table alT
abbrev Wal : World St V := vX (also alT txt) cmps
/-- What a rule says of a path: 1 more than the length of the longest match, 0 for none; and its allowance -/
def score (t : T) (r : Rule) : Nat × Bool := (match matchEnd r.full r.path t with | some k => k + 1 | none => 0, r.allow)
def scoreV (t : T) : V → Nat × Bool
  | .obj _ [(_, .str p), (_, .bool f), (_, .bool a), _] => (match matchEnd f p t with | some k => k + 1 | none => 0, a)
  | _ => (0, true)
theorem score_v (t : T) (r : Rule) : scoreV t r.v = score t r := rfl
/-- The longest match decides, and `Allow` among equals; what no rule matches is allowed. -/
def Allows (rs : List Rule) (t : T) : Prop := (∀ r ∈ rs, matchEnd r.full r.path t = none) ∨
  ∃ r ∈ rs, ∃ k, matchEnd r.full r.path t = some k ∧ r.allow = true ∧ ∀ q ∈ rs, ∀ j, matchEnd q.full q.path t = some j → j ≤ k
theorem allows_is (rs : List Rule) (t : T) : Allowed (rs.map (score t)) ↔ Allows rs t := by
  have h0 : ∀ r : Rule, (score t r).1 = 0 ↔ matchEnd r.full r.path t = none := fun r => by unfold score; cases matchEnd r.full r.path t <;> simp
  have h1 : ∀ (r : Rule) k, matchEnd r.full r.path t = some k → (score t r).1 = k + 1 := fun r k h => by unfold score; rw [h]
  unfold Allowed Allows
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, h0]
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨_, ⟨r, hr, rfl⟩, h2, h3, h4⟩
    cases h5 : matchEnd r.full r.path t with
    | none => exact absurd ((h0 r).2 h5) h2
    | some k => exact ⟨r, hr, k, h5, h3, fun q hq j hj => by have := h4 q hq; rw [h1 q j hj, h1 r k h5] at this; omega⟩
  · rintro ⟨r, hr, k, h2, h3, h4⟩
    refine ⟨_, ⟨r, hr, rfl⟩, by rw [h1 r k h2]; omega, h3, fun q hq => ?_⟩
    cases h5 : matchEnd q.full q.path t with
    | none => rw [(h0 q).2 h5]; omega
    | some j => rw [h1 q j h5, h1 r k h2]; have := h4 q hq j h5; omega
def alStep (t : T) (b : V × V) (Q : Cells) (x : V) : ((V × V) ⊕ (V × V)) × Cells := match b with
  | (.int i, .bool a) => (.inl (.int (pass (i, a) (scoreV t x)).1, .bool (pass (i, a) (scoreV t x)).2), Q)
  | b => (.inl b, Q)
theorem run_al (t : T) (P : Cells) (rs : List Rule) : ∀ i a, runP (alStep t) (fun st => st) (rs.map Rule.v) (.int i, .bool a) P = ((.int ((rs.map (score t)).foldl pass (i, a)).1, .bool ((rs.map (score t)).foldl pass (i, a)).2), P) := by
  induction rs with
  | nil => intro i a; rfl
  | cons r rs ih => intro i a; rw [List.map_cons, runP]; simp only [alStep]; rw [ih]; rfl
theorem allowance_v (n : Nat) (e : Ent) (rs : List Rule) (h : e.rules = rs.map Rule.v) (hn : rs.length < n) (t : T) : ∃ b, (b = true ↔ Allows rs t) ∧ Gives (entryAllowance Wal n (e.v, .str t)) (.bool b) := by
  refine ⟨((rs.map (score t)).foldl pass (-1, true)).2, ?_, fun ⟨A, P⟩ => ?_⟩
  · rw [← allows_is]
    have := good_all (rs.map (score t)) [] (-1, true) (.inl ⟨rfl, by simp⟩)
    exact good_allowed (by simpa using this)
  · unfold entryAllowance Ent.v
    rw [h]
    run2 []
    have H := fun body hb => over_inv (l := also alT txt) (t := cmps) (g := []) (e := {}) n (.lst (rs.map Rule.v)) (rs.map Rule.v) A P rfl (by simpa using hn) (.int (-1), .bool true) body (fun st => st) (alStep t)
      (fun items b _ => (∃ i a, b = (.int i, .bool a)) ∧ ∀ x ∈ items, ∃ r : Rule, x = r.v) ⟨⟨_, _, rfl⟩, fun x hx => by obtain ⟨r, _, rfl⟩ := List.mem_map.1 hx; exact ⟨r, rfl⟩⟩ hb
    rw [run_al] at H
    generalize hR : overE (vX (also alT txt) cmps) n _ _ _ _ _ = R
    have key : ∃ c, R = (.ok (V.int ((rs.map (score t)).foldl pass (-1, true)).1, V.bool ((rs.map (score t)).foldl pass (-1, true)).2), ⟨A, P ++ c⟩) := by
      rw [← hR]
      refine H _ ?_
      · rintro b x r Q ⟨⟨i, a, rfl⟩, hx⟩ hQ
        obtain ⟨r0, rfl⟩ := hx x (by simp)
        refine ⟨hQ, fun b' hb => ⟨?_, fun y hy => hx y (by simp [hy])⟩, fun r c => ⟨c, ?_⟩⟩
        · cases hb; exact ⟨_, _, rfl⟩
        · dsimp only
          have e1 : ∀ s, ruleAppliesTo Wru (r0.v, .str t) s = (.ok (.int (score t r0).1), s) := fun s => by
            rw [applies_v]; unfold score endV; cases matchEnd r0.full r0.path t <;> rfl
          have e2 : ∀ s : St, attrI "allowance" r0.v s = (.ok (.bool (score t r0).2), s) := fun _ => rfl
          unfold alStep
          rw [score_v]
          dsimp only
          generalize score t r0 = q at *
          generalize r0.v = w at *
          obtain ⟨m, al⟩ := q
          dsimp only at e1 e2
          unfold pass
          by_cases h0 : m = 0
          · subst h0; run2 [e1]; rfl
          · have h0' : ((m : Int) != 0) = true := by simp [h0]
            by_cases h1 : (m : Int) > i
            · run2 [e1, e2, h0', h0, h1]; rfl
            · by_cases h2 : (m : Int) = i
              · subst h2; cases a <;> run2 [e1, e2, h0', h0, h1] <;> try simp
              · have h2' : ((m : Int) == i) = false := by simp [h2]
                run2 [e1, e2, h0', h0, h1, h2, h2']; try simp
    obtain ⟨c, rfl⟩ := key
    exact ⟨c, rfl⟩

/-! ### can_fetch -/

section
open PyLean.TextLibs.Url (splitPure netlocChk part opt)
/-- All of a URL that follows its scheme and its authority: the path, the query and the fragment with their signs -/
def afterHost (u : T) : T := (splitPure u true).2.2.1 ++ opt 63 (splitPure u true).2.2.2.1 ++ opt 35 (splitPure u true).2.2.2.2
/-- A URL is, but for blanks before it and tabs and line ends in it, a scheme or none, an authority or none, and `afterHost`. -/
theorem afterHost_is (u : T) : ∃ sch auth : T, TextLibs.Url.removeUnsafe (TextLibs.Url.lstripC0 u) = sch ++ auth ++ afterHost u ∧ (sch = [] ∨ ∃ s, sch = s ++ [58]) ∧
    ((auth = [] ∧ (afterHost u).take 2 ≠ [47, 47]) ∨ ∃ h, auth = 47 :: 47 :: h ∧ (∀ c ∈ h, TextLibs.Url.notDelim c = true) ∧ ∀ c, (afterHost u).head? = some c → TextLibs.Url.notDelim c = false) := by
  unfold afterHost splitPure
  generalize TextLibs.Url.removeUnsafe (TextLibs.Url.lstripC0 u) = w
  have e1 : ∃ s : T, w = s ++ (TextLibs.Url.schemeOf w).2 ∧ (s = [] ∨ ∃ t, s = t ++ [58]) := by
    unfold TextLibs.Url.schemeOf
    split
    · rename_i i hi
      split
      · refine ⟨w.take (i + 1), by simp, .inr ⟨w.take i, ?_⟩⟩
        obtain ⟨h1, h2, _⟩ := List.findIdx?_eq_some_iff_getElem.1 hi
        rw [List.take_succ_eq_append_getElem h1]; simp only [beq_iff_eq] at h2; rw [h2]
      · exact ⟨[], rfl, .inl rfl⟩
    · exact ⟨[], rfl, .inl rfl⟩
  obtain ⟨s, h1, h2⟩ := e1
  generalize TextLibs.Url.schemeOf w = q at *
  obtain ⟨a, r⟩ := q
  dsimp only at h1 ⊢
  simp only [TextLibs.Url.restOf, TextLibs.Url.fragStage, TextLibs.Url.queryStage, Bool.true_and, TextLibs.Url.part_if, TextLibs.Url.fq_rebuild]
  unfold TextLibs.Url.netPure
  by_cases h : r.take 2 = [47, 47]
  · rw [ite_eq_left h]
    refine ⟨s, 47 :: 47 :: (r.drop 2).takeWhile TextLibs.Url.notDelim, ?_, h2, .inr ⟨_, rfl, fun c hc => List.all_eq_true.1 List.all_takeWhile c hc, fun c hc => ?_⟩⟩
    · rw [h1]
      conv => lhs; rw [← List.take_append_drop 2 r, h]
      simp
    · have := List.head?_dropWhile_not TextLibs.Url.notDelim (r.drop 2)
      dsimp only at hc
      rw [hc] at this; simpa using this
  · rw [ite_eq_right h]
    exact ⟨s, [], by simpa using h1, h2, .inl ⟨rfl, h⟩⟩
/-- What is looked up in the rules: `afterHost` in normal form, or a slash for nothing. `urlunsplit` writes two slashes more before a path that starts with two. -/
def Asked (u r : T) : Prop := ∃ r0, Normal [] (cs "=&") (if (afterHost u).take 2 = [47, 47] then 47 :: 47 :: afterHost u else afterHost u) r0 ∧ r = if r0 = [] then [47] else r0
theorem esc_after {u : T} (h : Esc u) : Esc (afterHost u) := by
  obtain ⟨a, b, h1, _⟩ := afterHost_is u
  refine esc_sub h fun c hc => ?_
  have h2 : c ∈ TextLibs.Url.removeUnsafe (TextLibs.Url.lstripC0 u) := by rw [h1]; simp [hc]
  unfold TextLibs.Url.removeUnsafe TextLibs.Url.lstripC0 at h2
  exact (List.dropWhile_suffix _).subset (List.mem_filter.1 (List.mem_filter.1 (List.mem_filter.1 h2).1).1).1
variable (nf : T → T) (ip : T → Option Bool)
theorem opt_two (p : T) (q f : Option T) : (p ++ opt 63 q ++ opt 35 f).take 2 = [47, 47] ↔ p.take 2 = [47, 47] := by
  match p with
  | a :: b :: p => simp
  | [a] => cases q <;> cases f <;> simp [opt]
  | [] => cases q <;> cases f <;> simp [opt]
def ofT : V → Option T | .str t => some t | _ => none
def cfT (n : Nat) (m : String) (a : List V) : Option M1 := match m, a with
  | "urllib.parse._urlsplit(_, _)", [.str u, .str d] => some (match TextLibs.Url.urlsplitCore nf ip (.s u) (some (.s d)) true with
    | .ok (s, h, p, q, f) => pure (.tup [optT s, optT h, .str p, optT q, optT f]) | .error e => raise (excOf e))
  | "urllib.parse._urlunsplit(_, _, *_)", [.none, .none, .tup [.str p, q, f]] => some (match TextLibs.Url.urlunsplitCore none none (some (.s p)) (TextLibs.Url.lift (ofT q)) (TextLibs.Url.lift (ofT f)) with
    | .ok (some (.s t)) => pure (.str t) | _ => unmodelled)
  | "normalize_uri(_)", [t] => some (rpNormalizeUri Wnu t)
  | "_._find_entry(_)", [.obj _ [(_, g), (_, c), _, _], u] => some (rpFindEntry (Wfi n) n (.obj "RobotFileParser" [("groups", g), ("last_checked", c)], u))
  | "_.allowance(_)", [e, t] => some (entryAllowance Wal n (e, t))
  | _, _ => none
table cfT
abbrev Wcf (n : Nat) : World St V := vX (also (cfT nf ip n) txt) cmps
/-- A `RobotFileParser`: its groups, the time of the last reading, and the answers for a refusal of robots.txt and for none -/
structure File where
  groups : Groups
  time : Int
  noneAt : Bool
  allAt : Bool
def File.v (f : File) : V := .obj "RobotFileParser" [("groups", groupsV f.groups), ("last_checked", .int f.time), ("disallow_all", .bool f.noneAt), ("allow_all", .bool f.allAt)]
/-- The entries have rules as `RuleLine` makes them, and `n` is more than all the lists are long. -/
def Good' (n : Nat) (g : Groups) : Prop := g.length < n ∧ ∀ p ∈ g, p.2.agents.length < n ∧ ∃ rs : List Rule, p.2.rules = rs.map Rule.v ∧ rs.length < n
/-- The answer, if `r` is asked -/
def Says' (g : Groups) (ag r : T) (b : Bool) : Prop :=
  if r = cs "/robots.txt" then b = true else match entryFor g ag with
    | none => b = true
    | some e => ∀ rs : List Rule, e.rules = rs.map Rule.v → (b = true ↔ Allows rs r)
theorem lookup_mem {g : Groups} {k : T} {e : Ent} (h : g.lookup k = some e) : ∃ k, (k, e) ∈ g := by
  induction g with
  | nil => simp at h
  | cons p g ih =>
    obtain ⟨a, b⟩ := p
    rw [List.lookup_cons] at h
    split at h
    · cases h; exact ⟨a, by simp⟩
    · obtain ⟨k, hk⟩ := ih h; exact ⟨k, by simp [hk]⟩
theorem entry_mem {g : Groups} {u : T} {e : Ent} (h : entryFor g u = some e) : ∃ k, (k, e) ∈ g := by
  unfold entryFor at h
  cases h1 : g.lookup (lower u) with
  | some x => rw [h1] at h; cases h; exact lookup_mem h1
  | none =>
    rw [h1] at h
    cases h2 : (g.map Prod.snd).find? (named · (some u)) with
    | some x =>
      rw [h2] at h; cases h
      obtain ⟨⟨k, e⟩, h3, rfl⟩ := List.mem_map.1 (List.mem_of_find?_eq_some h2)
      exact ⟨k, h3⟩
    | none => rw [h2] at h; exact lookup_mem h
theorem rule_inj : ∀ {a b : List Rule}, a.map Rule.v = b.map Rule.v → a = b
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | x :: a, y :: b, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    rw [rule_inj h.2]
    obtain ⟨p, f, w⟩ := x; obtain ⟨p', f', w'⟩ := y
    have := h.1
    simp only [Rule.v, V.obj.injEq, List.cons.injEq, Prod.mk.injEq, V.str.injEq, V.bool.injEq, true_and] at this
    obtain ⟨rfl, rfl, rfl, _⟩ := this; rfl
theorem unsplit_after (u : T) : TextLibs.Url.unsplitPure none none (splitPure u true).2.2.1 (splitPure u true).2.2.2.1 (splitPure u true).2.2.2.2 = if (afterHost u).take 2 = [47, 47] then 47 :: 47 :: afterHost u else afterHost u := by
  unfold afterHost
  generalize (splitPure u true).2.2 = x
  obtain ⟨p, q, f⟩ := x
  dsimp only
  simp only [opt_two]
  unfold TextLibs.Url.unsplitPure
  by_cases h : p.take 2 = [47, 47] <;> cases q <;> cases f <;> simp [h, opt]
theorem canFetch_v (n : Nat) (f : File) (ag u : T) (hg : Good' n f.groups) (hu : Esc u) :
    (f.noneAt = true → Gives (rpCanFetch (Wcf nf ip n) (f.v, .str ag, .str u)) (.bool false)) ∧
    (f.noneAt = false → f.allAt = true → Gives (rpCanFetch (Wcf nf ip n) (f.v, .str ag, .str u)) (.bool true)) ∧
    (f.noneAt = false → f.allAt = false → f.time = 0 → Gives (rpCanFetch (Wcf nf ip n) (f.v, .str ag, .str u)) (.bool false)) ∧
    (f.noneAt = false → f.allAt = false → f.time ≠ 0 → ∀ e, refused nf ip u = some e → ∀ s, rpCanFetch (Wcf nf ip n) (f.v, .str ag, .str u) s = (.error (excOf e), s)) ∧
    (f.noneAt = false → f.allAt = false → f.time ≠ 0 → refused nf ip u = none → ∃ r b, Asked u r ∧ Says' f.groups ag r b ∧ Gives (rpCanFetch (Wcf nf ip n) (f.v, .str ag, .str u)) (.bool b)) := by
  obtain ⟨g, time, d, a⟩ := f
  dsimp only at hg ⊢
  refine ⟨fun h => ?_, fun h h' => ?_, fun h h' h2 => ?_, fun h h' h2 e he s => ?_, fun h h' h2 he => ?_⟩
  · subst h; intro s; exact ⟨[], by unfold rpCanFetch File.v; run2 []; simp⟩
  · subst h h'; intro s; exact ⟨[], by unfold rpCanFetch File.v; run2 []; simp⟩
  · subst h h' h2; intro s; exact ⟨[], by unfold rpCanFetch File.v; run2 []; simp⟩
  · subst h h'
    have ht : (time != 0) = true := by simp [h2]
    have h3 := TextLibs.Url.urlsplitCore_eq nf ip u (some []) true
    unfold refused at he
    unfold rpCanFetch File.v
    cases h4 : netlocChk nf ip (splitPure u true).2.1 with
    | ok _ => rw [h4] at he; cases he
    | error e' =>
      rw [h4] at he h3; cases he
      simp only [Option.map_some, Except.map] at h3
      run2 [ht, h3, show cs "" = [] from rfl]
  · subst h h'
    have ht : (time != 0) = true := by simp [h2]
    have h3 := TextLibs.Url.urlsplitCore_eq nf ip u (some []) true
    unfold refused at he
    cases h4 : netlocChk nf ip (splitPure u true).2.1 with
    | error e' => rw [h4] at he; cases he
    | ok _ =>
      rw [h4] at h3
      simp only [Option.map_some, Except.map] at h3
      obtain ⟨r0, hr, hn⟩ := uri_v (t := if (afterHost u).take 2 = [47, 47] then 47 :: 47 :: afterHost u else afterHost u) (by
        split
        · intro c hc; simp only [List.mem_cons] at hc; rcases hc with rfl | rfl | hc
          · decide
          · decide
          · exact esc_after hu c hc
        · exact esc_after hu)
      have h5 : TextLibs.Url.urlunsplitCore none none _ _ _ = _ := TextLibs.Url.urlunsplitCore_lift none none (splitPure u true).2.2.1 (splitPure u true).2.2.2.1 (splitPure u true).2.2.2.2
      have hd : bound 5 2 = 2 := by decide
      rw [unsplit_after] at h5
      have hT : ∀ o : Option T, ofT (optT o) = o := fun o => by cases o <;> rfl
      obtain ⟨hg1, hg2⟩ := hg
      by_cases h6 : (if r0 = [] then [47] else r0) = cs "/robots.txt"
      · refine ⟨_, true, ⟨r0, hr, rfl⟩, by unfold Says'; rw [ite_eq_left h6], fun s => ⟨[], ?_⟩⟩
        unfold rpCanFetch File.v
        by_cases h7 : r0 = []
        · subst h7; exact absurd h6 (by decide)
        · rw [ite_eq_right h7] at h6; subst h6
          run2 [ht, h3, show cs "" = [] from rfl, hd, List.drop_succ_cons, List.drop_zero, hT, h5, hn, show (cs "/robots.txt").isEmpty = false by decide, beq_self_eq_true, Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_true, ite_false]
          simp
      · have h8 : ∀ s : St, ∀ X, X = rpCanFetch (Wcf nf ip n) ((⟨g, time, false, false⟩ : File).v, .str ag, .str u) s → X = (do
            let entry ← rpFindEntry (Wfi n) n (fileV time g, .str ag)
            if isNoneV entry = true then pure (.bool true) else entryAllowance Wal n (entry, .str (if r0 = [] then [47] else r0)) : M1) s := by
          rintro s _ rfl
          unfold rpCanFetch File.v
          have h9 : ((if r0 = [] then [47] else r0) == cs "/robots.txt") = false := by simp [h6]
          by_cases h7 : r0 = []
          · subst h7
            run2 [ht, h3, show cs "" = [] from rfl, hd, List.drop_succ_cons, List.drop_zero, hT, h5, hn, h9]
            run2 [show cs "/" = [47] from rfl, h9, List.isEmpty_nil, Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_true, ite_false]
            rfl
          · have h10 : r0.isEmpty = false := by simp [h7]
            rw [ite_eq_right h7] at h9 ⊢
            run2 [ht, h3, show cs "" = [] from rfl, hd, List.drop_succ_cons, List.drop_zero, hT, h5, hn, h9, h10, Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_true, ite_false]
            rfl
        cases h11 : entryFor g ag with
        | none =>
          refine ⟨_, true, ⟨r0, hr, rfl⟩, by unfold Says'; rw [ite_eq_right h6, h11], fun s => ?_⟩
          obtain ⟨c, hc⟩ := find_v n time g ag hg1 (fun p hp => (hg2 p hp).1) s
          refine ⟨c, ?_⟩
          rw [h8 s _ rfl, bind_run, hc, h11]; rfl
        | some e =>
          obtain ⟨k, hk⟩ := entry_mem h11
          obtain ⟨_, rs, h12, h13⟩ := hg2 _ hk
          obtain ⟨b, hb, h14⟩ := allowance_v n e rs h12 h13 (if r0 = [] then [47] else r0)
          refine ⟨_, b, ⟨r0, hr, rfl⟩, ?_, fun s => ?_⟩
          · unfold Says'; rw [ite_eq_right h6, h11]; intro rs' h15; rw [rule_inj (h15.symm.trans h12)]; exact hb
          · obtain ⟨c, hc⟩ := find_v n time g ag hg1 (fun p hp => (hg2 p hp).1) s
            obtain ⟨c', hc'⟩ := h14 { s with cells := s.cells ++ c }
            refine ⟨c ++ c', ?_⟩
            rw [h8 s _ rfl, bind_run, hc, h11]
            exact hc'.trans (by simp)
end
end PyLean.CoreLibs.ValMod.Web
